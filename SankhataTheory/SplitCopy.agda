-- 後方関数が分かれる関数の実行が、別々の二つの分離含意を残す場合
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、`LifetimeOrder.SplitEither` を、
-- 参照の指す先の型が領域を持たない (`Copy`) 場合に限って調べる。
-- 使う道具は、言語によらない補題 `OneOrder.one-apart-no-common` である。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
-- いまあるのは、予想の型だけである。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopy (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (Ty; Copy)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Triple L
open import SankhataTheory.OneOrder using (Exact)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either)

-- 型の中の参照の指す先の型が、どれも、領域を持たない (`Copy`)。
CopyRefs : RTy → Type
CopyRefs (val _) = Unit
CopyRefs (ref _ a) = Copy a
CopyRefs (σ ⊗ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (σ ⊕ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (box σ) = CopyRefs σ

-- 予想 1。参照の指す先の型が領域を持たなければ、ライフタイムの終わりに返す述語を満たす断片は、あっても一つである。
OwedExact : Type
OwedExact = ∀ {σ} → CopyRefs σ → (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 2。予想 1 から、指す先の型が領域を持たないことを外した文。
OwedExactAny : Type
OwedExactAny = ∀ {σ} (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 3。結果の表現と交わらない残りの断片が、`short`、`long` の順に使え、後方関数の組が、
-- ライフタイムごとの関数 `k` に分かれた形をしているなら、残りは、別々に使える。
-- 引数の型と結果の型の、参照の指す先の型は、どれも、領域を持たないとする。
SplitRest : Type
SplitRest = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) (k : Apart σ τ x y)
  (w' : Val) (a h : Heap Val) → Rep τ y g' w' a → Disjoint a h →
  ShortFirst σ τ x g y g' (λ q → k short q , k long) h → Either σ τ x g y g' k h

-- 予想 4。`LifetimeOrder.SplitEither` を、参照の指す先の型が領域を持たない場合に限った文。
-- 純粋な意味の後方関数の組が、ライフタイムごとの関数 `k` に分かれる関数の実行は、別々の二つの分離含意を残す。
SplitEitherCopy : Type
SplitEitherCopy = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))
