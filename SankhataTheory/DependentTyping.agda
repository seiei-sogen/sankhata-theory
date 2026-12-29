-- 依存する対を持つ型付け
--
-- 足場の言語の項 `Tm`、手続き `Cmd`、機械は変えずに、型付けだけを、型が純粋な値に依存するものに替える。
-- 型は、意味としての型 `Sem` (純粋な値の型と表現関係の組) である。
-- 文脈 `Ctx` は、前の変数の純粋な値に依存する型の並びである。
-- 文脈には、機械の環境に現れない変数 (`_▹ᵍ_`) も置ける。型が依存してよいが、プログラムは使えない。
-- 型も、この変数も、機械には現れない。項は型の注釈を持たないので、はじめから消えている。
--
-- 型付け `HasTypeD Γ u e P` は、項 `e` が、文脈 `Γ` のうち `u` の変数を消費し、
-- 結果が、型 `P γ .ty` の純粋な値 `P γ .val` を表すことをいう。
-- 型と純粋な値は、組 `Typed` にして、型付けの添字に書く。純粋な意味を、導出の上の再帰にはしない。
-- 手続きの型付け `HasCmdD Γ u P c P' Q` は、場所の型と中身を、借りたときの `P` と、返したときの `P'` に分けて書く。
-- 借りたときの型と、返したときの型は、違ってよい。
--
-- 型付けは、足場の機械について健全である。割り当て器は何でもよい (`adequate`、`adequateCmd`)。
-- 型の付いた項を、環境の表現の断片から動かすと、エラーなく停止し、
-- 結果が、型付けに書いた型の純粋な値を表す。確保の回数は、導出と純粋な値の環境で決まる `allocsD` である。
-- 型の付いた手続きも、場所と環境の表現の断片から動かすと、エラーなく停止し、
-- 場所と結果が、型付けに書いた、返したときの場所の型の値と、結果の型の値を表す。
--
-- 定理が言うのは、結果が、書いた型の表現を満たすことまでである。
-- 領域が残らないことや、純粋な値が一つに決まることは、その型の表現がそう言うときにだけ出る。
-- 到達しない枝の項には、動かせばエラーになるものにも、型が付くことがある。
--
-- 名前が `Typed` で終わる定理は、この型付けの導出を作る。
-- 名前が `-typed` で終わる定理は、足場の型付けの導出を作る。
module SankhataTheory.DependentTyping where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (just)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-comm)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (u64; inl; inr; own)
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; swap-at)

private variable
  X Y : Type
  h : Heap Val

-- 意味としての型の、和と領域

-- 機械の和。
data Sum (P : X → Val → HProp Val) (Q : Y → Val → HProp Val) : X ⊎ Y → Val → HProp Val where
  inl : ∀ {x w} → P x w h → Sum P Q (inl x) (inl w) h
  inr : ∀ {y w} → Q y w h → Sum P Q (inr y) (inr w) h

infixr 3 _⊕_

-- 和の型。
_⊕_ : Sem → Sem → Sem
(A ⊕ B) .Pure = A .Pure ⊎ B .Pure
(A ⊕ B) .Rep = Sum (A .Rep) (B .Rep)

-- 領域を一つ所有し、その中身が `P` を満たす。
data Owned (P : Val → HProp Val) : Val → HProp Val where
  own : ∀ {p w} → (p ↦ w ∗ P w) h → Owned P (addr p) h

-- ヒープ上の領域を一意に所有する型。純粋な値は、中身の純粋な値である。
Own : Sem → Sem
Own A .Pure = A .Pure
Own A .Rep x = Owned (A .Rep x)

-- 足場の和と領域の型の意味は、意味としての和 `_⊕_` と領域 `Own` と、同じ機械の値と断片で表される。
-- 対については、`Dependent` の `▸-prod` が同じことを言う。

sum→⊕ : ∀ {a b} {v : ⟦ sum a b ⟧} {w} → ⌜ sum a b ⌝ .Rep v w ⊢ (⌜ a ⌝ ⊕ ⌜ b ⌝) .Rep v w
sum→⊕ (inl r) = inl r
sum→⊕ (inr r) = inr r

⊕→sum : ∀ {a b} {v : ⟦ sum a b ⟧} {w} → (⌜ a ⌝ ⊕ ⌜ b ⌝) .Rep v w ⊢ ⌜ sum a b ⌝ .Rep v w
⊕→sum (inl r) = inl r
⊕→sum (inr r) = inr r

own→Own : ∀ {a} {x : ⟦ a ⟧} {w} → ⌜ own a ⌝ .Rep x w ⊢ Own ⌜ a ⌝ .Rep x w
own→Own (own r) = own r

Own→own : ∀ {a} {x : ⟦ a ⟧} {w} → Own ⌜ a ⌝ .Rep x w ⊢ ⌜ own a ⌝ .Rep x w
Own→own (own r) = own r

-- 複製も破棄も暗黙にできる型。どの値の表現も、ヒープを所有しない。
CopyS : Sem → Type
CopyS A = ∀ {x w} → A .Rep x w ⊢ emp

-- 型と、その型の純粋な値の組。
record Typed : Type₁ where
  constructor _∋_
  field
    ty : Sem
    val : ty .Pure

open Typed public

infix 2 _∋_

-- 機械の値が、型 `P .ty` の値 `P .val` を表す。
rep : Typed → Val → HProp Val
rep P = P .ty .Rep (P .val)

-- 文脈

data Ctx : Type₁

-- 文脈の、純粋な値の環境の型。
⟪_⟫ : Ctx → Type

infixl 5 _▹_ _▹ᵍ_

-- 文脈。あとの変数の型は、前の変数の純粋な値に依存してよい。
data Ctx where
  ◇ : Ctx
  -- プログラムの変数。機械の環境に、値を一つ持つ。
  _▹_ : (Γ : Ctx) → (⟪ Γ ⟫ → Sem) → Ctx
  -- 証明の層だけにある変数。機械の環境には現れない。
  _▹ᵍ_ : (Γ : Ctx) → (⟪ Γ ⟫ → Type) → Ctx

⟪ ◇ ⟫ = Unit
⟪ Γ ▹ S ⟫ = Σ[ γ ∈ ⟪ Γ ⟫ ] S γ .Pure
⟪ Γ ▹ᵍ G ⟫ = Σ[ γ ∈ ⟪ Γ ⟫ ] G γ

private variable
  Γ : Ctx
  u u₁ u₂ : Usage
  o : Bool
  i : ℕ
  n : Word64
  op : BinOp
  e e₁ e₂ : Tm
  c c₁ c₂ : Cmd

-- 所有する変数 `u` を、`u₁` と `u₂` に分ける。使用の並びは、プログラムの変数だけに対応する。
data SplitD : (Γ : Ctx) → Usage → Usage → Usage → Type₁ where
  nil : SplitD ◇ [] [] []
  left : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (true ∷ u₁) (false ∷ u₂)
  right : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (false ∷ u₁) (true ∷ u₂)
  both : {S : ⟪ Γ ⟫ → Sem} → (∀ γ → CopyS (S γ)) → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (true ∷ u₁) (true ∷ u₂)
  skip : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (false ∷ u) (false ∷ u₁) (false ∷ u₂)
  ghost : {G : ⟪ Γ ⟫ → Type} → SplitD Γ u u₁ u₂ → SplitD (Γ ▹ᵍ G) u u₁ u₂

-- 所有する変数が、どれも `CopyS` の型である。
data DiscardD : (Γ : Ctx) → Usage → Type₁ where
  nil : DiscardD ◇ []
  skip : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u → DiscardD (Γ ▹ S) (false ∷ u)
  copy : {S : ⟪ Γ ⟫ → Sem} → (∀ γ → CopyS (S γ)) → DiscardD Γ u → DiscardD (Γ ▹ S) (true ∷ u)
  ghost : {G : ⟪ Γ ⟫ → Type} → DiscardD Γ u → DiscardD (Γ ▹ᵍ G) u

-- 型 `S` の変数を使わずに通り過ぎてよい。所有していないか、`CopyS` の型である。
DroppableD : (Γ : Ctx) → Bool → (⟪ Γ ⟫ → Sem) → Type
DroppableD Γ false _ = Unit
DroppableD Γ true S = ∀ γ → CopyS (S γ)

-- 添字 `i` の変数を使う。型と純粋な値は `P` で、純粋な値は、環境からの射影である。
-- 添字は、プログラムの変数だけを数える。
data VarD : (Γ : Ctx) → Usage → ℕ → (⟪ Γ ⟫ → Typed) → Type₁ where
  here : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u →
    VarD (Γ ▹ S) (true ∷ u) 0 (λ γ → S (γ .fst) ∋ γ .snd)
  there : {S : ⟪ Γ ⟫ → Sem} {P : ⟪ Γ ⟫ → Typed} → DroppableD Γ o S → VarD Γ u i P →
    VarD (Γ ▹ S) (o ∷ u) (suc i) (λ γ → P (γ .fst))
  ghost : {G : ⟪ Γ ⟫ → Type} {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P →
    VarD (Γ ▹ᵍ G) u i (λ γ → P (γ .fst))

-- 和の値で分ける。枝は、値が `inl x` か `inr y` に等しいことの証明を受け取る。
split : ∀ {ℓ} {Z : Type ℓ} (v : X ⊎ Y) → ((x : X) → v ≡ inl x → Z) → ((y : Y) → v ≡ inr y → Z) → Z
split (inl x) k₁ _ = k₁ x refl
split (inr y) _ k₂ = k₂ y refl

-- `inl` の値と `inr` の値は、等しくない。動かない枝の文脈に入る等式は、これで退ける。
inl≢inr : {x : X} {y : Y} → _≡_ {A = X ⊎ Y} (inl x) (inr y) → ⊥
inl≢inr q = subst isInl q tt
  where
  isInl : X ⊎ Y → Type
  isInl (inl _) = Unit
  isInl (inr _) = ⊥

-- 型付け

-- 型付けの導出。`HasTypeD Γ u e P` は、項 `e` が、`u` の変数を消費し、
-- 結果が、型 `P γ .ty` の純粋な値 `P γ .val` を表すことをいう。
data HasTypeD (Γ : Ctx) (u : Usage) : Tm → (⟪ Γ ⟫ → Typed) → Type₁

-- 借りた場所を使う手続きの型付け。
-- `HasCmdD Γ u P c P' Q` は、型 `P γ .ty` の値 `P γ .val` がある場所を借りた手続き `c` が、`u` の変数を消費して、
-- 場所に型 `P' γ .ty` の値 `P' γ .val` を残し、型 `Q γ .ty` の値 `Q γ .val` を返すことを表す。
-- 借りたときの場所の型と、返したときの場所の型は、違ってよい。
data HasCmdD (Γ : Ctx) (u : Usage) :
  (⟪ Γ ⟫ → Typed) → Cmd → (⟪ Γ ⟫ → Typed) → (⟪ Γ ⟫ → Typed) → Type₁

data HasTypeD Γ u where
  var : {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P → HasTypeD Γ u (var i) P
  lit : DiscardD Γ u → HasTypeD Γ u (lit n) (λ _ → ⌜ u64 ⌝ ∋ n)
  binop : {f₁ f₂ : ⟪ Γ ⟫ → Word64} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → ⌜ u64 ⌝ ∋ f₁ γ) → HasTypeD Γ u₂ e₂ (λ γ → ⌜ u64 ⌝ ∋ f₂ γ) →
    HasTypeD Γ u (binop op e₁ e₂) (λ γ → ⌜ u64 ⌝ ∋ eval op (f₁ γ) (f₂ γ))
  -- 第二成分の型は、第一成分の純粋な値で決まる。
  pair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {f₂ : (γ : ⟪ Γ ⟫) → B γ (f₁ γ) .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → A γ ∋ f₁ γ) → HasTypeD Γ u₂ e₂ (λ γ → B γ (f₁ γ) ∋ f₂ γ) →
    HasTypeD Γ u (pair e₁ e₂) (λ γ → (A γ ▸ B γ) ∋ (f₁ γ , f₂ γ))
  -- 本体の文脈では、第二成分の変数の型が、第一成分の変数の純粋な値に依存する。
  letPair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure}
    {Q : ⟪ Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd)) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → (A γ ▸ B γ) ∋ f γ) →
    HasTypeD (Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd))) (true ∷ true ∷ u₂) e₂ Q →
    HasTypeD Γ u (letPair e₁ e₂) (λ γ → Q ((γ , f γ .fst) , f γ .snd))
  inl : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} → HasTypeD Γ u e (λ γ → A γ ∋ f γ) →
    HasTypeD Γ u (inl e) (λ γ → (A γ ⊕ B γ) ∋ inl (f γ))
  inr : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → B γ .Pure} → HasTypeD Γ u e (λ γ → B γ ∋ f γ) →
    HasTypeD Γ u (inr e) (λ γ → (A γ ⊕ B γ) ∋ inr (f γ))
  -- 枝の文脈には、和の純粋な値が `inl x` か `inr y` に等しいことが、証明の層の変数として入る。
  -- 二つの枝の型は、違ってよい。結果の型と純粋な値は、和の純粋な値で分けて決まる。
  case : {A B : ⟪ Γ ⟫ → Sem} {s : (γ : ⟪ Γ ⟫) → (A γ ⊕ B γ) .Pure}
    {Q₁ : ⟪ Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd)) ⟫ → Typed}
    {Q₂ : ⟪ Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd)) ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e (λ γ → (A γ ⊕ B γ) ∋ s γ) →
    HasTypeD (Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd))) (true ∷ u₂) e₁ Q₁ →
    HasTypeD (Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd))) (true ∷ u₂) e₂ Q₂ →
    HasTypeD Γ u (case e e₁ e₂)
      (λ γ → split (s γ) (λ x p → Q₁ ((γ , x) , p)) (λ y p → Q₂ ((γ , y) , p)))
  letIn : {P : ⟪ Γ ⟫ → Typed} {Q : ⟪ Γ ▹ (λ γ → P γ .ty) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ P → HasTypeD (Γ ▹ (λ γ → P γ .ty)) (true ∷ u₂) e₂ Q →
    HasTypeD Γ u (letIn e₁ e₂) (λ γ → Q (γ , P γ .val))
  alloc : {P : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P →
    HasTypeD Γ u (alloc e) (λ γ → Own (P γ .ty) ∋ P γ .val)
  free : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} →
    HasTypeD Γ u e (λ γ → Own (A γ) ∋ f γ) → HasTypeD Γ u (free e) (λ γ → A γ ∋ f γ)
  -- 新しい中身の型は、古い中身の型と違ってよい。
  replace : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} {Q : ⟪ Γ ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e₁ (λ γ → Own (A γ) ∋ f γ) → HasTypeD Γ u₂ e₂ Q →
    HasTypeD Γ u (replace e₁ e₂) (λ γ → (Own (Q γ .ty) ▸ λ _ → A γ) ∋ (Q γ .val , f γ))
  -- 手続きに貸す場所の中身は、`e` の純粋な値である。
  -- 返ってきた領域の中身の型は、手続きが返したときの場所の型である。
  borrow : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e (λ γ → Own (A γ) ∋ f γ) →
    HasCmdD Γ u₂ (λ γ → A γ ∋ f γ) c P' Q →
    HasTypeD Γ u (borrow e c) (λ γ → (Own (P' γ .ty) ▸ λ _ → Q γ .ty) ∋ (P' γ .val , Q γ .val))
  -- 読み替え。同じ機械の値と断片が、型 `P' γ .ty` の値 `P' γ .val` も表すなら、型と値を `P'` に替えてよい。
  -- 条件は、型付けに書いた純粋な値 `P γ .val` についてだけ要る。それを表す機械の値と断片は、すべて考える。
  sub : {P P' : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P → (∀ γ {w} → rep (P γ) w ⊢ rep (P' γ) w) →
    HasTypeD Γ u e P'

data HasCmdD Γ u where
  -- 場所の中身を、`e` の値と取り替える。新しい中身の型は、古い中身の型と違ってよい。
  exchange : {P Q : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e Q → HasCmdD Γ u P (exchange e) Q P
  ret : {P Q : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e Q → HasCmdD Γ u P (ret e) P Q
  -- `c₂` は、`c₁` が返したときの場所を借りる。`c₁` の結果は、`c₂` の文脈の変数になる。
  seq : {P P₁ S : ⟪ Γ ⟫ → Typed} {P₂ Q : ⟪ Γ ▹ (λ γ → S γ .ty) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasCmdD Γ u₁ P c₁ P₁ S →
    HasCmdD (Γ ▹ (λ γ → S γ .ty)) (true ∷ u₂) (λ γ → P₁ (γ .fst)) c₂ P₂ Q →
    HasCmdD Γ u P (seq c₁ c₂) (λ γ → P₂ (γ , S γ .val)) (λ γ → Q (γ , S γ .val))
  -- 添字を貸す。返したときの対は、依存しない対である。
  -- 第二成分は、もとの添字 `v γ .fst` で決まる型の値のままである。
  onFst : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P' Q →
    HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onFst c)
      (λ γ → (P' γ .ty ▸ λ _ → B γ (v γ .fst)) ∋ (P' γ .val , v γ .snd)) Q
  -- 第二成分を貸す。その型は、第一成分の純粋な値 `v γ .fst` で決まる。
  onSnd : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → B γ (v γ .fst) ∋ v γ .snd) c P' Q →
    HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onSnd c)
      (λ γ → (A γ ▸ λ _ → P' γ .ty) ∋ (v γ .fst , P' γ .val)) Q
  onOwn : {A : ⟪ Γ ⟫ → Sem} {x : (γ : ⟪ Γ ⟫) → A γ .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → A γ ∋ x γ) c P' Q →
    HasCmdD Γ u (λ γ → Own (A γ) ∋ x γ) (onOwn c) (λ γ → Own (P' γ .ty) ∋ P' γ .val) Q
  -- 枝の文脈には、和の中身と、場所の値がその `inl` か `inr` に等しいことの証明が、
  -- 証明の層の変数として入る。動かなかった側の型は、もとのままである。
  onSum : {A B : ⟪ Γ ⟫ → Sem} {s : (γ : ⟪ Γ ⟫) → (A γ ⊕ B γ) .Pure}
    {P₁ Q₁ : ⟪ Γ ▹ᵍ (λ γ → Σ[ x ∈ A γ .Pure ] s γ ≡ inl x) ⟫ → Typed}
    {P₂ Q₂ : ⟪ Γ ▹ᵍ (λ γ → Σ[ y ∈ B γ .Pure ] s γ ≡ inr y) ⟫ → Typed} →
    HasCmdD (Γ ▹ᵍ (λ γ → Σ[ x ∈ A γ .Pure ] s γ ≡ inl x)) u
      (λ γ → A (γ .fst) ∋ γ .snd .fst) c₁ P₁ Q₁ →
    HasCmdD (Γ ▹ᵍ (λ γ → Σ[ y ∈ B γ .Pure ] s γ ≡ inr y)) u
      (λ γ → B (γ .fst) ∋ γ .snd .fst) c₂ P₂ Q₂ →
    HasCmdD Γ u (λ γ → (A γ ⊕ B γ) ∋ s γ) (onSum c₁ c₂)
      (λ γ → split (s γ)
        (λ x p → (P₁ (γ , x , p) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , p) .val))
        (λ y p → (A γ ⊕ P₂ (γ , y , p) .ty) ∋ inr (P₂ (γ , y , p) .val)))
      (λ γ → split (s γ) (λ x p → Q₁ (γ , x , p)) (λ y p → Q₂ (γ , y , p)))
  -- 返したときの場所と、結果の読み替え。条件は、`sub` と同じく、型付けに書いた純粋な値についてだけ要る。
  post : {P P' P″ Q Q' : ⟪ Γ ⟫ → Typed} → HasCmdD Γ u P c P' Q →
    (∀ γ {w} → rep (P' γ) w ⊢ rep (P″ γ) w) → (∀ γ {w} → rep (Q γ) w ⊢ rep (Q' γ) w) →
    HasCmdD Γ u P c P″ Q'
  -- 借りたときの場所の読み替え。条件は、型付けに書いた純粋な値についてだけ要る。
  pre : {P₀ P P' Q : ⟪ Γ ⟫ → Typed} → (∀ γ {w} → rep (P₀ γ) w ⊢ rep (P γ) w) →
    HasCmdD Γ u P c P' Q → HasCmdD Γ u P₀ c P' Q

-- 確保の回数。導出と、純粋な値の環境だけで決まる。
allocsD : {P : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P → ⟪ Γ ⟫ → ℕ

allocsCmdD : {P P' Q : ⟪ Γ ⟫ → Typed} → HasCmdD Γ u P c P' Q → ⟪ Γ ⟫ → ℕ

allocsD (var _) _ = 0
allocsD (lit _) _ = 0
allocsD (binop _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (pair _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (letPair {f = f} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ ((γ , f γ .fst) , f γ .snd)
allocsD (inl d) γ = allocsD d γ
allocsD (inr d) γ = allocsD d γ
allocsD (case {s = s} _ d d₁ d₂) γ =
  allocsD d γ + split (s γ) (λ x p → allocsD d₁ ((γ , x) , p)) (λ y p → allocsD d₂ ((γ , y) , p))
allocsD (letIn {P = P} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ (γ , P γ .val)
allocsD (alloc d) γ = suc (allocsD d γ)
allocsD (free d) γ = allocsD d γ
allocsD (replace _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (borrow _ d c) γ = allocsD d γ + allocsCmdD c γ
allocsD (sub d _) γ = allocsD d γ

allocsCmdD (exchange d) γ = allocsD d γ
allocsCmdD (ret d) γ = allocsD d γ
allocsCmdD (seq {S = S} _ c₁ c₂) γ = allocsCmdD c₁ γ + allocsCmdD c₂ (γ , S γ .val)
allocsCmdD (onFst c) γ = allocsCmdD c γ
allocsCmdD (onSnd c) γ = allocsCmdD c γ
allocsCmdD (onOwn c) γ = allocsCmdD c γ
allocsCmdD (onSum {s = s} c₁ c₂) γ =
  split (s γ) (λ x p → allocsCmdD c₁ (γ , x , p)) (λ y p → allocsCmdD c₂ (γ , y , p))
allocsCmdD (post c _ _) γ = allocsCmdD c γ
allocsCmdD (pre _ c) γ = allocsCmdD c γ

-- 環境の表現関係。断片を所有するのは、プログラムの変数のうち、`u` が `true` のものだけである。
-- 証明の層だけにある変数は、機械の環境 `ρ` にも、使用 `u` にも現れない。
REnvD : (Γ : Ctx) → Usage → ⟪ Γ ⟫ → List Val → HProp Val
REnvD ◇ [] _ [] = emp
REnvD (Γ ▹ S) (true ∷ u) (γ , x) (w ∷ ρ) = S γ .Rep x w ∗ REnvD Γ u γ ρ
REnvD (Γ ▹ S) (false ∷ u) (γ , _) (_ ∷ ρ) = REnvD Γ u γ ρ
REnvD (Γ ▹ᵍ G) u (γ , _) ρ = REnvD Γ u γ ρ
REnvD _ _ _ _ = λ _ → ⊥

private variable
  p : Addr
  A A' B : Sem

-- `split` についての場合分け。`split v` を使って書いた主張は、二つの枝で示せばよい。
-- `Goal` は、自然数を作る `split v` と、型と値の組を作る `split v` を、この順に受け取る。
split-elim : ∀ {ℓ} (v : X ⊎ Y)
  (Goal : (((x : X) → v ≡ inl x → ℕ) → ((y : Y) → v ≡ inr y → ℕ) → ℕ) →
    (((x : X) → v ≡ inl x → Typed) → ((y : Y) → v ≡ inr y → Typed) → Typed) → Type ℓ) →
  ((x : X) (q : v ≡ inl x) → Goal (λ F _ → F x q) (λ F _ → F x q)) →
  ((y : Y) (q : v ≡ inr y) → Goal (λ _ G → G y q) (λ _ G → G y q)) →
  Goal (split v) (split v)
split-elim (inl x) Goal g₁ _ = g₁ x refl
split-elim (inr y) Goal _ g₂ = g₂ y refl

-- 二つの枝の型と値が、和の値についての一つの族 `P` で書けるなら、`split` の結果は、もとの和の値での `P` である。
split-at : (P : X ⊎ Y → Typed) (v : X ⊎ Y) → ∀ {w} →
  rep (split v (λ x _ → P (inl x)) (λ y _ → P (inr y))) w ⊢ rep (P v) w
split-at _ (inl _) r = r
split-at _ (inr _) r = r

-- 二つの枝が同じ型と値なら、`split` の結果は、その型と値である。
split-const : (v : X ⊎ Y) {T : Typed} → ∀ {w} →
  rep (split v (λ _ _ → T) (λ _ _ → T)) w ⊢ rep T w
split-const v {T} = split-at (λ _ → T) v

-- 捨ててよい変数だけなら、同じ使用を、両方に渡してよい。
discard-split : DiscardD Γ u → SplitD Γ u u u
discard-split nil = nil
discard-split (skip d) = skip (discard-split d)
discard-split (copy c d) = both c (discard-split d)
discard-split (ghost d) = ghost (discard-split d)

-- 環境の表現についての補題

REnvD-split : SplitD Γ u u₁ u₂ → ∀ {γ ρ} → REnvD Γ u γ ρ ⊢ REnvD Γ u₁ γ ρ ∗ REnvD Γ u₂ γ ρ
REnvD-split nil {ρ = []} ε = sep (disjoint-empty-left ∅) ε ε
REnvD-split nil {ρ = _ ∷ _} ()
REnvD-split (left s) {ρ = []} ()
REnvD-split (left s) {ρ = _ ∷ _} r = sep-assoc⁻ (sep-mono (λ x → x) (REnvD-split s) r)
REnvD-split (right s) {ρ = []} ()
REnvD-split (right s) {ρ = _ ∷ _} r = sep-left-comm (sep-mono (λ x → x) (REnvD-split s) r)
REnvD-split (both c s) {ρ = []} ()
REnvD-split (both c s) {ρ = _ ∷ _} r =
  sep-interchange (sep-mono (λ q → emp-dup (c _ q) q) (REnvD-split s) r)
REnvD-split (skip s) {ρ = []} ()
REnvD-split (skip s) {ρ = _ ∷ _} r = REnvD-split s r
REnvD-split (ghost s) r = REnvD-split s r

REnvD-discard : DiscardD Γ u → ∀ {γ ρ} → REnvD Γ u γ ρ ⊢ emp
REnvD-discard nil {ρ = []} r = r
REnvD-discard nil {ρ = _ ∷ _} ()
REnvD-discard (skip d) {ρ = []} ()
REnvD-discard (skip d) {ρ = _ ∷ _} r = REnvD-discard d r
REnvD-discard (copy c d) {ρ = []} ()
REnvD-discard (copy c d) {ρ = _ ∷ _} (sep _ r₁ r₂) = emp-union (c _ r₁) (REnvD-discard d r₂)
REnvD-discard (ghost d) r = REnvD-discard d r

REnvD-var : {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P → ∀ {γ ρ h} → REnvD Γ u γ ρ h →
  Σ[ w ∈ Val ] (lookup ρ i ≡ just w) × rep (P γ) w h
REnvD-var (here d) {ρ = []} ()
REnvD-var (here {S = S} d) {γ = γ} {ρ = w ∷ _} (sep dj r₁ r₂) =
  w , refl , sep-emp {P = S (γ .fst) .Rep (γ .snd) w} (sep dj r₁ (REnvD-discard d r₂))
REnvD-var (there {o = true} c x) {ρ = []} ()
REnvD-var (there {o = true} {P = P} c x) {γ = γ} {ρ = _ ∷ _} (sep dj r₁ r₂) =
  let (w , q , r) = REnvD-var x r₂ in
  w , q , emp-sep {P = rep (P (γ .fst)) w} (sep dj (c _ r₁) r)
REnvD-var (there {o = false} _ x) {ρ = []} ()
REnvD-var (there {o = false} _ x) {ρ = _ ∷ _} r = REnvD-var x r
REnvD-var (ghost x) r = REnvD-var x r

-- 場所の表現についての補題

-- 場所にある値の読み替え。
At-mono : ∀ {C : Val → Val} {x : A .Pure} {x' : A' .Pure} →
  (∀ {w} → A .Rep x w ⊢ A' .Rep x' w) → At p C A x ⊢ At p C A' x'
At-mono k (w , s) = w , sep-mono (λ z → z) k s

-- 領域全体を占める場所の表現は、領域を所有する値の表現である。
own-at : ∀ {x : A .Pure} → At p (λ w → w) A x ⊢ Own A .Rep x (addr p)
own-at (_ , r) = own r

-- 場所の表現を、焦点の表現と、焦点を書き換えたあとに場所の表現へ戻す分離含意とに分ける。
-- 焦点の型は、借りる前の `A` と、返すときの `A'` とで、違ってよい。

lend-fst-to : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x : A .Pure} {y : B .Pure} {x' : A' .Pure} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B .Rep y w₂) ⊢
    At p (λ w → C (pair w w₂)) A x ∗
      (At p (λ w → C (pair w w₂)) A' x' −∗ At p C (A' ▸ λ _ → B) (x' , y))
lend-fst-to C w₁ w₂ r = sep-mono (λ s → w₁ , s)
  (λ r₂ d (w , s) → pair w w₂ ,
    sep-mono (λ z → z) (λ z → pair (sep-comm z)) (sep-left-comm (sep d r₂ s)))
  (sep-assoc⁻ r)

lend-snd-to : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x : A .Pure} {y : B .Pure} {y' : A' .Pure} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B .Rep y w₂) ⊢
    At p (λ w → C (pair w₁ w)) B y ∗
      (At p (λ w → C (pair w₁ w)) A' y' −∗ At p C (A ▸ λ _ → A') (x , y'))
lend-snd-to C w₁ w₂ r = sep-mono (λ s → w₂ , s)
  (λ r₁ d (w , s) → pair w₁ w , sep-mono (λ z → z) pair (sep-left-comm (sep d r₁ s)))
  (sep-assoc⁻ (sep-mono (λ z → z) sep-comm r))

lend-inl-to : (C : Val → Val) (w : Val) → ∀ {x : A .Pure} {x' : A' .Pure} →
  p ↦ C (inl w) ∗ A .Rep x w ⊢
    At p (λ w → C (inl w)) A x ∗ (At p (λ w → C (inl w)) A' x' −∗ At p C (A' ⊕ B) (inl x'))
lend-inl-to C w r = sep-comm
  (sep (disjoint-empty-left _) (λ d (w , s) → inl w , sep-mono (λ z → z) inl s) (w , r))

lend-inr-to : (C : Val → Val) (w : Val) → ∀ {y : B .Pure} {y' : A' .Pure} →
  p ↦ C (inr w) ∗ B .Rep y w ⊢
    At p (λ w → C (inr w)) B y ∗ (At p (λ w → C (inr w)) A' y' −∗ At p C (A ⊕ A') (inr y'))
lend-inr-to C w r = sep-comm
  (sep (disjoint-empty-left _) (λ d (w , s) → inr w , sep-mono (λ z → z) inr s) (w , r))

lend-own-to : (C : Val → Val) (q : Addr) (w : Val) → ∀ {x : A .Pure} {x' : A' .Pure} →
  p ↦ C (addr q) ∗ (q ↦ w ∗ A .Rep x w) ⊢
    At q (λ w → w) A x ∗ (At q (λ w → w) A' x' −∗ At p C (Own A') x')
lend-own-to C q w r = sep-comm (sep-mono (λ z d (_ , s) → addr q , sep d z (own s)) (λ s → w , s) r)

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-root; hole-part)
  open import SankhataTheory.Adequacy L using (triple-binop)

  -- 項の適合性。型の付いた項を機械で動かすと、環境の断片を消費して、エラーなく停止し、
  -- 結果が、型付けに書いた純粋な値 `P γ .val` を、型 `P γ .ty` の値として表す。
  -- 確保の回数は `allocsD d γ` である。
  Adequate : Type₁
  Adequate = ∀ {Γ u e} {P : ⟪ Γ ⟫ → Typed} (d : HasTypeD Γ u e P) (γ : ⟪ Γ ⟫) (ρ : List Val) →
    CountedTriple (allocsD d γ) (REnvD Γ u γ ρ) (run e ρ) (rep (P γ))

  -- 手続きの適合性。型の付いた手続きは、型 `P γ .ty` の値 `P γ .val` がある場所を、
  -- 型 `P' γ .ty` の値 `P' γ .val` に書き換え、型 `Q γ .ty` の値 `Q γ .val` を表す結果を作る。
  -- 確保の回数は `allocsCmdD d γ` である。
  AdequateCmd : Type₁
  AdequateCmd = ∀ {Γ u c o} {P P' Q : ⟪ Γ ⟫ → Typed} (d : HasCmdD Γ u P c P' Q) (γ : ⟪ Γ ⟫)
    (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ) (At p C (P γ .ty) (P γ .val) ∗ REnvD Γ u γ ρ)
      (runCmd c (p , o) ρ) (λ r → At p C (P' γ .ty) (P' γ .val) ∗ rep (Q γ) r)

  private variable
    Z : Type
    k : ℕ
    C : Val → Val
    E F F' G' : HProp Val
    Q : Z → HProp Val
    m : M Z

  -- 借用の規則。`P` を焦点 `F` と分離含意に分け、`m` に焦点だけを貸す。
  -- `m` が焦点を `F'` にして終わると、その断片は `G'` を満たす。
  triple-lend-to : ∀ {P : HProp Val} → P ⊢ F ∗ (F' −∗ G') →
    CountedTriple k (F ∗ E) m (λ r → F' ∗ Q r) → CountedTriple k (P ∗ E) m (λ r → G' ∗ Q r)
  triple-lend-to {F' = F'} {G' = G'} hP hm =
    triple-conseq
      (λ r → sep-assoc⁻ (sep-mono (λ z → z) sep-comm (sep-assoc (sep-mono hP (λ z → z) r))))
      (triple-frame (F' −∗ G') hm)
      (λ _ r → sep-mono {P' = G'} (wand-elim {P = F'} {Q = G'}) (λ z → z) (sep-assoc⁻ (sep-comm r)))

  -- 領域を所有する値から、アドレスと領域を取り出す。
  triple-matchOwn : ∀ {x : A .Pure} {g : Addr → M Z} (w : Val) →
    (∀ q → CountedTriple k (At q (λ w → w) A x ∗ E) (g q) Q) →
    CountedTriple k (Own A .Rep x w ∗ E) (matchAddr w g) Q
  triple-matchOwn _ H .spec _ f s (sep d (own r) hE) = H _ .spec _ f s (sep d (_ , r) hE)

  -- 領域を所有する値を解放すると、中身を表す値が残る。
  triple-free-own : ∀ {x : A .Pure} (w : Val) →
    CountedTriple 0 (Own A .Rep x w) (matchAddr w M.free) (A .Rep x)
  triple-free-own {A = A} {x = x} _ .spec h f s (own {p = q} {w = w'} r) =
    triple-conseq (λ z → z) (triple-frame (A .Rep x w') (triple-free q w'))
      (λ a t → let (e , hR) = lift-sep t in subst (λ a → A .Rep x a _) (sym e) hR) .spec h f s r

  -- 場所にある値を読む。読んだ値は、場所にある値そのものである。
  triple-load-at : ∀ {o} (C : Val → Val) → Hole o C → (p : Addr) → ∀ {x : A .Pure} →
    CountedTriple 0 (At p C A x) (M.load (p , o)) (λ r → p ↦ C r ∗ A .Rep x r)
  triple-load-at {A = A} C hC p {x} .spec h f s (w , t) =
    triple-conseq (λ z → z) (triple-frame (A .Rep x w) (triple-load C hC p w))
      (λ r t' → let (e , t'') = lift-sep (sep-assoc t') in
        subst (λ a → (p ↦ C a ∗ A .Rep x a) _) (sym e) t'') .spec h f s t

  -- 和を表す値で分岐する。和の純粋な値が `inl x` に等しいと分かっているときは、左の枝だけが動く。
  triple-matchInl : ∀ {v : (A ⊕ B) .Pure} {x : A .Pure} → v ≡ inl x →
    {g₁ g₂ : Val → M Z} (w : Val) →
    (∀ w' → CountedTriple k (A .Rep x w' ∗ E) (g₁ w') Q) →
    CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q
  triple-matchInl {A = A} {B = B} {k = k} {E = E} {Q = Q} {x = x} q {g₁} {g₂} w H =
    subst (λ v → CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((A ⊕ B) .Rep (inl x) w ∗ E) (matchSum w g₁ g₂) Q
    base _ .spec _ f s (sep d (inl r) hE) = H _ .spec _ f s (sep d r hE)

  triple-matchInr : ∀ {v : (A ⊕ B) .Pure} {y : B .Pure} → v ≡ inr y →
    {g₁ g₂ : Val → M Z} (w : Val) →
    (∀ w' → CountedTriple k (B .Rep y w' ∗ E) (g₂ w') Q) →
    CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q
  triple-matchInr {A = A} {B = B} {k = k} {E = E} {Q = Q} {y = y} q {g₁} {g₂} w H =
    subst (λ v → CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((A ⊕ B) .Rep (inr y) w ∗ E) (matchSum w g₁ g₂) Q
    base _ .spec _ f s (sep d (inr r) hE) = H _ .spec _ f s (sep d r hE)

  -- 場所にある和の中身を貸す。和の純粋な値が `inl x` に等しいと分かっているときである。
  triple-lend-inl : ∀ {v : (A ⊕ B) .Pure} {x : A .Pure} {x' : A' .Pure} → v ≡ inl x →
    {m₂ : M Z} (w : Val) →
    CountedTriple k (At p (λ w → C (inl w)) A x ∗ E) m
      (λ r → At p (λ w → C (inl w)) A' x' ∗ Q r) →
    CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E) (matchSum w (λ _ → m) (λ _ → m₂))
      (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)
  triple-lend-inl {A = A} {B = B} {A' = A'} {k = k} {p = p} {C = C} {E = E} {m = m} {Q = Q}
      {x = x} {x' = x'} q {m₂} w H =
    subst (λ v → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E)
      (matchSum w (λ _ → m) (λ _ → m₂)) (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep (inl x) w) ∗ E)
      (matchSum w (λ _ → m) (λ _ → m₂)) (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)
    base _ .spec h f s (sep dj (sep dj' z (inl {w = w'} r)) hE) =
      triple-lend-to (lend-inl-to {A = A} {A' = A'} {B = B} C w') H
        .spec h f s (sep dj (sep dj' z r) hE)

  triple-lend-inr : ∀ {v : (A ⊕ B) .Pure} {y : B .Pure} {y' : A' .Pure} → v ≡ inr y →
    {m₁ : M Z} (w : Val) →
    CountedTriple k (At p (λ w → C (inr w)) B y ∗ E) m
      (λ r → At p (λ w → C (inr w)) A' y' ∗ Q r) →
    CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E) (matchSum w (λ _ → m₁) (λ _ → m))
      (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)
  triple-lend-inr {A = A} {B = B} {A' = A'} {k = k} {p = p} {C = C} {E = E} {m = m} {Q = Q}
      {y = y} {y' = y'} q {m₁} w H =
    subst (λ v → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E)
      (matchSum w (λ _ → m₁) (λ _ → m)) (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep (inr y) w) ∗ E)
      (matchSum w (λ _ → m₁) (λ _ → m)) (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)
    base _ .spec h f s (sep dj (sep dj' z (inr {w = w'} r)) hE) =
      triple-lend-to (lend-inr-to {B = B} {A' = A'} {A = A} C w') H
        .spec h f s (sep dj (sep dj' z r) hE)

  -- 適合性。`Adequate` と `AdequateCmd` の証明である。
  adequate : Adequate
  adequateCmd : AdequateCmd

  adequate (var {i = i} x) γ ρ .spec h f s hP hd hv =
    let (w , q , r) = REnvD-var x hP in
    w , h , s , cong (λ t → Maybe.rec (M.fail stuck) M.pure t (mem (h ∪ f) s)) q ,
      hd , hv , r , refl
  adequate (lit d) γ ρ = triple-pure λ hP → u64 (REnvD-discard d hP)
  adequate (binop {op = op} sp d₁ d₂) γ ρ =
    triple-bind₂ (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ) (triple-binop {op = op})
  adequate (pair {A = A} {B = B} sp d₁ d₂) γ ρ =
    triple-pair L {A = A γ} {B = B γ} (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ)
  adequate (letPair {A = A} {B = B} {f = f} sp d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d₁ γ ρ) λ w →
      triple-unpair L {A = A γ} {B = B γ} {x = f γ .fst} {y = f γ .snd} w λ w₁ w₂ →
        adequate d₂ ((γ , f γ .fst) , f γ .snd) (w₂ ∷ w₁ ∷ ρ)
  adequate (inl d) γ ρ = triple-then (adequate d γ ρ) λ _ → triple-pure λ r → inl r
  adequate (inr d) γ ρ = triple-then (adequate d γ ρ) λ _ → triple-pure λ r → inr r
  adequate {Γ = Γ} (case {u₂ = u₂} {e₁ = e₁} {e₂ = e₂} {A = A} {B = B} {s = s} {Q₁ = Q₁} {Q₂ = Q₂}
      sp d d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d γ ρ) λ w →
      split-elim (s γ)
        (λ n t → CountedTriple
          (n (λ x q → allocsD d₁ ((γ , x) , q)) (λ y q → allocsD d₂ ((γ , y) , q)))
          ((A γ ⊕ B γ) .Rep (s γ) w ∗ REnvD Γ u₂ γ ρ)
          (matchSum w (λ w' → run e₁ (w' ∷ ρ)) (λ w' → run e₂ (w' ∷ ρ)))
          (rep (t (λ x q → Q₁ ((γ , x) , q)) (λ y q → Q₂ ((γ , y) , q)))))
        (λ x q → triple-matchInl {A = A γ} {B = B γ} q w λ w' →
          adequate d₁ ((γ , x) , q) (w' ∷ ρ))
        (λ y q → triple-matchInr {A = A γ} {B = B γ} q w λ w' →
          adequate d₂ ((γ , y) , q) (w' ∷ ρ))
  adequate (letIn {P = P} sp d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d₁ γ ρ) λ w →
      adequate d₂ (γ , P γ .val) (w ∷ ρ)
  adequate (alloc d) γ ρ =
    triple-count (+-comm (allocsD d γ) 1)
      (triple-bind (adequate d γ ρ) λ w →
        triple-bind-frame emp-sep⁻ (triple-alloc w) λ _ → triple-pure λ r → own r)
  adequate (free {A = A} d) γ ρ = triple-then (adequate d γ ρ) (triple-free-own {A = A γ})
  adequate (replace {A = A} {Q = Q} sp d₁ d₂) γ ρ =
    triple-bind₂ (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ) λ w₁ w₂ →
      triple-matchOwn {A = A γ} w₁ λ q →
        triple-then (swap-at L (A γ) (Q γ .ty) (λ w → w) hole-root q w₂) λ _ →
          triple-pure λ r → pair (sep-mono (own-at {A = Q γ .ty}) (λ z → z) r)
  adequate (borrow {A = A} {P' = P'} sp d c) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d γ ρ) λ w →
      triple-matchOwn {A = A γ} w λ q →
        triple-then (adequateCmd c γ ρ q (λ w → w) hole-root) λ _ →
          triple-pure λ r → pair (sep-mono (own-at {A = P' γ .ty}) (λ z → z) r)
  adequate (sub d k) γ ρ = triple-conseq (λ z → z) (adequate d γ ρ) (λ _ → k γ)

  adequateCmd (exchange {P = P} {Q = Q} d) γ ρ p C hC =
    triple-count (+-zero _)
      (triple-bind-frame sep-comm (adequate d γ ρ) λ w →
        triple-conseq sep-comm (swap-at L (P γ .ty) (Q γ .ty) C hC p w) (λ _ r → r))
  adequateCmd (ret d) γ ρ p C hC =
    triple-conseq sep-comm (triple-frame _ (adequate d γ ρ)) (λ _ → sep-comm)
  adequateCmd (seq {S = S} sp c₁ c₂) γ ρ p C hC =
    triple-bind-frame (λ r → sep-assoc⁻ (sep-mono (λ z → z) (REnvD-split sp) r))
      (adequateCmd c₁ γ ρ p C hC) λ w →
        triple-conseq sep-assoc (adequateCmd c₂ (γ , S γ .val) (w ∷ ρ) p C hC) (λ _ r → r)
  adequateCmd (onFst {A = A} {B = B} {v = v} {P' = P'} d) γ ρ p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-lend-to (lend-fst-to {A = A γ} {B = B γ (v γ .fst)} {A' = P' γ .ty} C w₁ w₂)
      (adequateCmd d γ ρ p _ (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd (onSnd {A = A} {B = B} {v = v} {P' = P'} d) γ ρ p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-lend-to (lend-snd-to {A = A γ} {B = B γ (v γ .fst)} {A' = P' γ .ty} C w₁ w₂)
      (adequateCmd d γ ρ p _ (hole-part C π₂ (pair w₁) (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd {Γ = Γ} {u = u} (onOwn {c = c} {A = A} {x = x} {P' = P'} {Q = Q} d) γ ρ p C hC =
    triple-bind (triple-frame _ (triple-load-at {A = Own (A γ)} C hC p)) go
    where
    go : (w : Val) →
      CountedTriple (allocsCmdD d γ) ((p ↦ C w ∗ Own (A γ) .Rep (x γ) w) ∗ REnvD Γ u γ ρ)
        (matchAddr w λ q → runCmd c (q , []) ρ)
        (λ r → At p C (Own (P' γ .ty)) (P' γ .val) ∗ rep (Q γ) r)
    go _ .spec h f s (sep dj (sep dj' z (own {p = q} {w = w} r)) hE) =
      triple-lend-to (lend-own-to {A = A γ} {A' = P' γ .ty} C q w)
        (adequateCmd d γ ρ q (λ w → w) hole-root) .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd {Γ = Γ} {u = u} {o = o}
      (onSum {c₁ = c₁} {c₂ = c₂} {A = A} {B = B} {s = s} {P₁ = P₁} {Q₁ = Q₁} {P₂ = P₂} {Q₂ = Q₂}
        d₁ d₂) γ ρ p C hC =
    triple-bind (triple-frame _ (triple-load-at {A = A γ ⊕ B γ} C hC p)) λ w →
      split-elim (s γ)
        (λ n t → CountedTriple
          (n (λ x q → allocsCmdD d₁ (γ , x , q)) (λ y q → allocsCmdD d₂ (γ , y , q)))
          ((p ↦ C w ∗ (A γ ⊕ B γ) .Rep (s γ) w) ∗ REnvD Γ u γ ρ)
          (matchSum w (λ _ → runCmd c₁ (p , ι₁ ∷ o) ρ) (λ _ → runCmd c₂ (p , ι₂ ∷ o) ρ))
          (λ r →
            At p C
              (t (λ x q → (P₁ (γ , x , q) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , q) .val))
                (λ y q → (A γ ⊕ P₂ (γ , y , q) .ty) ∋ inr (P₂ (γ , y , q) .val)) .ty)
              (t (λ x q → (P₁ (γ , x , q) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , q) .val))
                (λ y q → (A γ ⊕ P₂ (γ , y , q) .ty) ∋ inr (P₂ (γ , y , q) .val)) .val) ∗
            rep (t (λ x q → Q₁ (γ , x , q)) (λ y q → Q₂ (γ , y , q))) r))
        (λ x q → triple-lend-inl {A = A γ} {B = B γ} {A' = P₁ (γ , x , q) .ty} q w
          (adequateCmd d₁ (γ , x , q) ρ p _ (hole-part C ι₁ inl (λ _ → refl) hC)))
        (λ y q → triple-lend-inr {A = A γ} {B = B γ} {A' = P₂ (γ , y , q) .ty} q w
          (adequateCmd d₂ (γ , y , q) ρ p _ (hole-part C ι₂ inr (λ _ → refl) hC)))
  adequateCmd (post {P' = P'} {P″ = P″} d k₁ k₂) γ ρ p C hC =
    triple-conseq (λ z → z) (adequateCmd d γ ρ p C hC)
      (λ _ → sep-mono (At-mono {A = P' γ .ty} {A' = P″ γ .ty} (k₁ γ)) (k₂ γ))
  adequateCmd (pre {P₀ = P₀} {P = P} k d) γ ρ p C hC =
    triple-conseq (sep-mono (At-mono {A = P₀ γ .ty} {A' = P γ .ty} (k γ)) (λ z → z))
      (adequateCmd d γ ρ p C hC) (λ _ r → r)

  -- 閉じた項の適合性。空のヒープから動かすと、エラーなく停止する。
  -- 残るヒープは、結果の表現の断片だけである。
  adequate-closed : {P : ⟪ ◇ ⟫ → Typed} (d : HasTypeD ◇ [] e P) →
    Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s ∈ State ]
      (run e [] init ≡ ok w (mem h s)) × rep (P tt) w h × (count s ≡ allocsD d tt + count start)
  adequate-closed d =
    let (w , h , s , q , _ , _ , r , c) =
          adequate d tt [] .spec ∅ ∅ start ε (disjoint-empty-left ∅) start-valid
    in w , h , s , q ∙ cong (λ H → ok w (mem H s)) (union-empty h) , r , c
