-- 型付け
--
-- 文脈を、型の並び `Δ` と使用 `u` の二つに分ける。
-- `Δ` はスコープにある変数すべての型で、純粋な意味の環境の形を決める。
-- `u` は、そのうち項が所有する変数を示す。
-- 線形性は `u` の分け方 `Split` で表す。
-- 項が二つの部分項を持つとき、所有する変数を二つに分けて一つずつ渡す。
-- `Copy` の型の変数だけは、両方に渡すことも、どちらにも渡さないこともできる。
module SankhataTheory.Typing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit)
open import SankhataTheory.Syntax

-- 使用。`Δ` の各変数について、項がそれを所有するなら `true` である。
Usage : Type
Usage = List Bool

private variable
  Δ : List Ty
  u u₁ u₂ : Usage
  a b σ τ : Ty
  e e₁ e₂ : Tm
  c c₁ c₂ : Cmd
  i : ℕ
  n : Word64
  op : BinOp
  o : Bool

-- 所有する変数 `u` を、`u₁` と `u₂` に分ける。
-- `own` を含む型の変数は、ちょうど一方に渡る。
data Split : List Ty → Usage → Usage → Usage → Type where
  nil : Split [] [] [] []
  left : Split Δ u u₁ u₂ → Split (τ ∷ Δ) (true ∷ u) (true ∷ u₁) (false ∷ u₂)
  right : Split Δ u u₁ u₂ → Split (τ ∷ Δ) (true ∷ u) (false ∷ u₁) (true ∷ u₂)
  both : Copy τ → Split Δ u u₁ u₂ → Split (τ ∷ Δ) (true ∷ u) (true ∷ u₁) (true ∷ u₂)
  skip : Split Δ u u₁ u₂ → Split (τ ∷ Δ) (false ∷ u) (false ∷ u₁) (false ∷ u₂)

-- 所有する変数がどれも `Copy` の型である。このときに限り、残りを暗黙に捨ててよい。
data Discard : List Ty → Usage → Type where
  nil : Discard [] []
  skip : Discard Δ u → Discard (τ ∷ Δ) (false ∷ u)
  copy : Copy τ → Discard Δ u → Discard (τ ∷ Δ) (true ∷ u)

-- 型 `σ` の変数を使わずに通り過ぎてよい。所有していないか、`Copy` の型である。
Droppable : Bool → Ty → Type
Droppable false _ = Unit
Droppable true σ = Copy σ

-- 添字 `i` の変数を型 `τ` で使う。
-- その変数を所有していて、ほかに所有する変数はどれも捨ててよい。
data Var : List Ty → Usage → ℕ → Ty → Type where
  here : Discard Δ u → Var (τ ∷ Δ) (true ∷ u) 0 τ
  there : Droppable o σ → Var Δ u i τ → Var (σ ∷ Δ) (o ∷ u) (suc i) τ

-- 型付けの導出。`HasType Δ u e τ` は、型の並び `Δ` のもとで、項 `e` が `u` の変数を消費して
-- 型 `τ` を持つことを表す。`docs/scaffold.md` の `Γ ⊢ e : τ` の `Γ` は、`Δ` と `u` の組に当たる。
-- 純粋な意味は、この導出の上の再帰で定義する。
data HasType : List Ty → Usage → Tm → Ty → Type

-- 借りた場所を使う手続きの型付け。`HasCmd Δ u a c τ` は、型 `a` の値がある場所を借りた手続き `c` が、
-- `u` の変数を消費して型 `τ` の値を返し、場所に型 `a` の値を残すことを表す。
data HasCmd : List Ty → Usage → Ty → Cmd → Ty → Type

data HasType where
  var : Var Δ u i τ → HasType Δ u (var i) τ
  lit : Discard Δ u → HasType Δ u (lit n) u64
  binop : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ u64 → HasType Δ u₂ e₂ u64 →
    HasType Δ u (binop op e₁ e₂) u64
  pair : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ a → HasType Δ u₂ e₂ b →
    HasType Δ u (pair e₁ e₂) (prod a b)
  letPair : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ (prod a b) →
    HasType (b ∷ a ∷ Δ) (true ∷ true ∷ u₂) e₂ τ → HasType Δ u (letPair e₁ e₂) τ
  inl : HasType Δ u e a → HasType Δ u (inl e) (sum a b)
  inr : HasType Δ u e b → HasType Δ u (inr e) (sum a b)
  case : Split Δ u u₁ u₂ → HasType Δ u₁ e (sum a b) →
    HasType (a ∷ Δ) (true ∷ u₂) e₁ τ → HasType (b ∷ Δ) (true ∷ u₂) e₂ τ →
    HasType Δ u (case e e₁ e₂) τ
  letIn : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ σ → HasType (σ ∷ Δ) (true ∷ u₂) e₂ τ →
    HasType Δ u (letIn e₁ e₂) τ
  alloc : HasType Δ u e τ → HasType Δ u (alloc e) (own τ)
  free : HasType Δ u e (own τ) → HasType Δ u (free e) τ
  -- 新しい中身の型 `τ` は、古い中身の型 `σ` と違ってよい。
  replace : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ (own σ) → HasType Δ u₂ e₂ τ →
    HasType Δ u (replace e₁ e₂) (prod (own τ) σ)
  borrow : Split Δ u u₁ u₂ → HasType Δ u₁ e (own a) → HasCmd Δ u₂ a c τ →
    HasType Δ u (borrow e c) (prod (own a) τ)

data HasCmd where
  exchange : HasType Δ u e a → HasCmd Δ u a (exchange e) a
  ret : HasType Δ u e τ → HasCmd Δ u a (ret e) τ
  seq : Split Δ u u₁ u₂ → HasCmd Δ u₁ a c₁ σ → HasCmd (σ ∷ Δ) (true ∷ u₂) a c₂ τ →
    HasCmd Δ u a (seq c₁ c₂) τ
  onFst : HasCmd Δ u a c τ → HasCmd Δ u (prod a b) (onFst c) τ
  onSnd : HasCmd Δ u b c τ → HasCmd Δ u (prod a b) (onSnd c) τ
  onOwn : HasCmd Δ u a c τ → HasCmd Δ u (own a) (onOwn c) τ
  onSum : HasCmd Δ u a c₁ τ → HasCmd Δ u b c₂ τ → HasCmd Δ u (sum a b) (onSum c₁ c₂) τ

Discard-length : Discard Δ u → length u ≡ length Δ
Discard-length nil = refl
Discard-length (skip d) = cong suc (Discard-length d)
Discard-length (copy _ d) = cong suc (Discard-length d)

Split-length : Split Δ u u₁ u₂ → length u ≡ length Δ
Split-length nil = refl
Split-length (left s) = cong suc (Split-length s)
Split-length (right s) = cong suc (Split-length s)
Split-length (both _ s) = cong suc (Split-length s)
Split-length (skip s) = cong suc (Split-length s)

Var-length : Var Δ u i τ → length u ≡ length Δ
Var-length (here d) = cong suc (Discard-length d)
Var-length (there _ x) = cong suc (Var-length x)

-- 型の付く項では、使用 `u` と型の並び `Δ` の長さが等しい。
HasType-length : HasType Δ u e τ → length u ≡ length Δ
HasType-length (var x) = Var-length x
HasType-length (lit d) = Discard-length d
HasType-length (binop s _ _) = Split-length s
HasType-length (pair s _ _) = Split-length s
HasType-length (letPair s _ _) = Split-length s
HasType-length (inl d) = HasType-length d
HasType-length (inr d) = HasType-length d
HasType-length (case s _ _ _) = Split-length s
HasType-length (letIn s _ _) = Split-length s
HasType-length (alloc d) = HasType-length d
HasType-length (free d) = HasType-length d
HasType-length (replace s _ _) = Split-length s
HasType-length (borrow s _ _) = Split-length s
