-- 領域の種類分け
--
-- 領域を、中身の型によって種類に分ける (`Classification`)。
-- 種類は、たとえば中身の大きさや、割り当て器が大きさを丸めて作る区分である。
-- 領域に入れ直してよい中身を限るには、導出の中のどの `replace` にも条件を課す (`EveryReplace`)。
-- 条件を満たし、確保しない導出で計算できる関数を、`TypedInPlace` で表す。
module SankhataTheory.Class where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; Discrete)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells

private variable
  A N : Type
  Δ : List Ty
  u : Usage
  a τ : Ty
  e : Tm
  c : Cmd

module _ (B : Type) (P : Ty → Ty → Type) where

  -- 型 `σ` の中身を型 `τ` の中身に取り替える `replace` は、どれも `P σ τ` を満たす。
  -- `borrow` は中身の型を変えないので、`P` を課さない。`borrow` を使うには `B` が要る。
  EveryReplace : HasType Δ u e τ → Type

  -- 借りた場所を使う手続きの中の、どの `replace` と `borrow` も、同じ条件を満たす。
  EveryReplaceCmd : HasCmd Δ u a c τ → Type

  EveryReplace (var _) = Unit
  EveryReplace (lit _) = Unit
  EveryReplace (binop _ d₁ d₂) = EveryReplace d₁ × EveryReplace d₂
  EveryReplace (pair _ d₁ d₂) = EveryReplace d₁ × EveryReplace d₂
  EveryReplace (letPair _ d₁ d₂) = EveryReplace d₁ × EveryReplace d₂
  EveryReplace (inl d) = EveryReplace d
  EveryReplace (inr d) = EveryReplace d
  EveryReplace (case _ d d₁ d₂) = EveryReplace d × EveryReplace d₁ × EveryReplace d₂
  EveryReplace (letIn _ d₁ d₂) = EveryReplace d₁ × EveryReplace d₂
  EveryReplace (alloc d) = EveryReplace d
  EveryReplace (free d) = EveryReplace d
  EveryReplace (replace {σ = σ} {τ = τ} _ d₁ d₂) = P σ τ × EveryReplace d₁ × EveryReplace d₂
  EveryReplace (borrow _ d c) = B × EveryReplace d × EveryReplaceCmd c

  EveryReplaceCmd (exchange d) = EveryReplace d
  EveryReplaceCmd (ret d) = EveryReplace d
  EveryReplaceCmd (seq _ c₁ c₂) = EveryReplaceCmd c₁ × EveryReplaceCmd c₂
  EveryReplaceCmd (onFst c) = EveryReplaceCmd c
  EveryReplaceCmd (onSnd c) = EveryReplaceCmd c
  EveryReplaceCmd (onOwn c) = EveryReplaceCmd c
  EveryReplaceCmd (onSum c₁ c₂) = EveryReplaceCmd c₁ × EveryReplaceCmd c₂

  -- どの `replace` も `P` を満たす導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
  TypedInPlace : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
  TypedInPlace σ τ f =
    Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ] EveryReplace d ×
      ((v : ⟦ σ ⟧) → (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ 0))

-- 成り立てば `1`、成り立たなければ `0`。
indicator : Dec A → ℕ
indicator (yes _) = 1
indicator (no _) = 0

indicator-yes : (d : Dec A) → A → 1 ≤ indicator d
indicator-yes (yes _) _ = ≤-refl
indicator-yes (no q) p = ⊥.rec (q p)

indicator-no : (d : Dec A) → ¬ A → indicator d ≡ 0
indicator-no (yes p) q = ⊥.rec (q p)
indicator-no (no _) _ = refl

-- 領域の種類分け。種類が等しいかどうかは決定できる。
record Classification : Type₁ where
  field
    Class : Type
    _≟_ : Discrete Class
    -- 中身の型が `a` の領域の種類。
    class : Ty → Class
    -- 種類が `k` の空いた領域に入れておく中身の型。どの種類にも、暗黙に捨ててよい中身が要る。
    blank : Class → Ty
    blank-copy : (k : Class) → Copy (blank k)
    class-blank : (a : Ty) → class (blank (class a)) ≡ class a

  -- どちらの型の中身を入れても、領域の種類は等しい。
  SameClass : Ty → Ty → Type
  SameClass a b = class a ≡ class b

  -- 種類が `k` なら `1`、そうでなければ `0`。
  tally : Class → Class → ℕ
  tally k j = indicator (j ≟ k)

  -- 純粋な値の表現が所有する領域のうち、種類が `k` のものの数。
  cellsOf : Class → (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
  cellsOf k = weight λ a → tally k (class a)
