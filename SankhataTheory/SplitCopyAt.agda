-- 後方関数が分かれる関数の実行が、別々の二つの分離含意を残す場合。仮定を、ライフタイムごとの条件に弱めた形
--
-- `SplitCopy` の定理は、引数の型と結果の型の中の、参照の指す先の型が、どれも領域を持たないこと (`CopyRefs`) を仮定する。
-- ここでは、その仮定を、ライフタイムごとの条件に弱めた文を、予想として立てる。
-- 引数の型では `long` の参照、結果の型では `short` の参照の、指す先の型だけが、領域を持たないとする。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopyAt (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit)
open import SankhataTheory.Syntax using (Copy)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Triple L
open import SankhataTheory.OneOrder using (Exact)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either)

-- 型の中の、ライフタイムが `ℓ` の参照の指す先の型が、どれも領域を持たないこと。
-- ライフタイムの違う参照の指す先と、参照でない成分 (`val`) の型には、条件を付けない。
CopyRefsAt : Life → RTy → Type
CopyRefsAt _ (val _) = Unit
CopyRefsAt short (ref short a) = Copy a
CopyRefsAt long (ref long a) = Copy a
CopyRefsAt short (ref long _) = Unit
CopyRefsAt long (ref short _) = Unit
CopyRefsAt ℓ (σ ⊗ τ) = CopyRefsAt ℓ σ × CopyRefsAt ℓ τ
CopyRefsAt ℓ (σ ⊕ τ) = CopyRefsAt ℓ σ × CopyRefsAt ℓ τ
CopyRefsAt ℓ (box σ) = CopyRefsAt ℓ σ

-- 予想 1。ライフタイムが `ℓ` の参照の指す先の型が、どれも領域を持たなければ、
-- `ℓ` の終わりに返す述語を満たす断片は、あっても一つである。
OwedExactAt : Type
OwedExactAt = ∀ {σ} (ℓ : Life) → CopyRefsAt ℓ σ → (x : gives σ) (g : Where σ x) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 2。`SplitCopy.SplitRest` の仮定を、引数の型では `long`、結果の型では `short` の参照だけの条件に弱めた文。
SplitRestAt : Type
SplitRestAt = ∀ {σ τ} → CopyRefsAt long σ → CopyRefsAt short τ →
  (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) (k : Apart σ τ x y)
  (w' : Val) (a h : Heap Val) → Rep τ y g' w' a → Disjoint a h →
  ShortFirst σ τ x g y g' (λ q → k short q , k long) h → Either σ τ x g y g' k h

-- 予想 3。`SplitCopy.SplitEitherCopy` の仮定を、同じように弱めた文。
SplitEitherAt : Type
SplitEitherAt = ∀ {σ τ} → CopyRefsAt long σ → CopyRefsAt short τ →
  (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))
