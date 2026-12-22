-- 領域の種類分け
--
-- 領域を、中身の型によって種類に分ける (`Classification`)。
-- 種類は、たとえば中身の大きさや、割り当て器が大きさを丸めて作る区分である。
-- 領域の種類が変わることを禁じるには、導出の中のどの `replace` にも条件を課す (`EveryReplace`)。
module SankhataTheory.Class where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Relation.Nullary using (Discrete; decRec)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells

private variable
  N : Type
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
  tally k j = decRec (λ _ → 1) (λ _ → 0) (j ≟ k)

  -- 純粋な値の表現が所有する領域のうち、種類が `k` のものの数。
  cellsOf : Class → (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
  cellsOf k = weight λ a → tally k (class a)
