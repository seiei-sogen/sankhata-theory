-- 確保しない項では計算できない関数の例
--
-- `in-place` の二つの条件は、どちらも外せない。
-- 機械整数が `0` かどうかを和で返す関数 `isZero` は、領域の数を増やさないが、形ごとに一様でない (`isZero-not-in-place`)。
-- 機械整数を領域に入れる関数は、形ごとに一様だが、領域の数を増やす (`box-not-in-place`)。
--
-- `isZero` は、確保してよいとしても、どの項でも計算できない (`isZero-not-computed`)。
-- 項に限らなければ、一度も確保せず、アドレスの付け替えについて不変な計算で計算できる (`isZero-any-in-place`)。
-- だから、行儀の良い計算が確保せずに計算する関数を、すべて項で書けるわけではない。
--
-- 項に限らない計算についての `any-in-place` は、割り当て器が `bump` のときの定理である。
-- 確保した回数を次のアドレスとは別に覚える割り当て器には、成り立たないものがある (`box-uncounted`)。
module SankhataTheory.NotInPlace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat using (zero; suc; caseNat; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero; ≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Uniform
open import SankhataTheory.Natural using (parts-map)
open import SankhataTheory.Cells
open import SankhataTheory.HProp using (sep-emp⁻)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R)
open import SankhataTheory.Allocator
open import SankhataTheory.Reuse using (recycle; module FreeList)
open import SankhataTheory.Machine word64 bump using (M)
open import SankhataTheory.Renaming using (bump-renamable)
open import SankhataTheory.Invariance bump bump-renamable using (AddrInvariant)
open import SankhataTheory.AnyInPlace using (Computes₀; any-in-place⁻)
import SankhataTheory.Symbolic
import SankhataTheory.InPlace
import SankhataTheory.Machine
import SankhataTheory.Triple
import SankhataTheory.Adequacy

private variable
  σ τ : Ty

-- 一様な関数では、出力の形は入力の形だけで決まる。
uniform-shape : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f → (v v' : ⟦ σ ⟧) →
  shape σ v ≡ shape σ v' → shape τ (f v) ≡ shape τ (f v')
uniform-shape {σ = σ} {τ = τ} {f = f} (φ , e) v v' p =
  go v ∙ cong (λ s → shape τ (φ s)) p ∙ sym (go v')
  where
  go : ∀ v → shape τ (f v) ≡ shape τ (φ (shape σ v))
  go v = cong (shape τ) (e v) ∙ cong fst (parts-map τ _ _)

-- 機械整数が `0` なら左に、そうでなければ右に入れて返す。
isZero : ⟦ u64 ⟧ → ⟦ sum u64 u64 ⟧
isZero n = caseNat (inl n) (inr n) (toℕ n)

isZero-not-uniform : ¬ Uniform u64 (sum u64 u64) isZero
isZero-not-uniform u =
  subst (⊎.rec (λ _ → Unit) (λ _ → ⊥))
    (uniform-shape {σ = u64} {τ = sum u64 u64} {f = isZero} u (fromℕ 0) (fromℕ 1) refl) tt

-- どの割り当て器のもとでも、`isZero` を計算する項はない。項に型が付くかどうかによらない。
isZero-not-computed : (L : Allocator) (e : Tm) →
  ¬ SankhataTheory.Symbolic.Computes L u64 (sum u64 u64) e isZero
isZero-not-computed L e he =
  isZero-not-uniform (SankhataTheory.Symbolic.computes-uniform L {e = e} he)

isZero-not-in-place : (L : Allocator) → ¬ SankhataTheory.InPlace.InPlace L u64 (sum u64 u64) isZero
isZero-not-in-place L p = isZero-not-uniform (SankhataTheory.InPlace.in-place L p .fst)

isZero-any-in-place : Σ[ m ∈ (Val → M Val) ] AddrInvariant m × Computes₀ u64 (sum u64 u64) isZero m
isZero-any-in-place = any-in-place⁻ λ n → go n (toℕ n)
  where
  go : (n : Word64) (k : _) → cells (sum u64 u64) (caseNat (inl n) (inr n) k) ≤ 0
  go _ zero = ≤-refl
  go _ (suc _) = ≤-refl

-- 機械整数を領域に入れる項は、必ず確保する。
box-not-in-place : (L : Allocator) → ¬ SankhataTheory.InPlace.InPlace L u64 (own u64) (λ n → n)
box-not-in-place L p = ¬-<-zero (SankhataTheory.InPlace.in-place L p .snd (fromℕ 0))

-- 解放したアドレスを使い直さず、確保した回数を、次のアドレスとは別に覚える割り当て器。
renewing : Allocator
renewing = recycle tt (λ _ → true) (λ _ → tt)

module _ where
  open SankhataTheory.Machine word64 renewing renaming (M to M')
  open SankhataTheory.Triple renewing
  open SankhataTheory.Adequacy renewing using (fundamental)
  open FreeList

  -- `renewing` の機械では、確保してから回数を戻す計算が、回数を変えずに、機械整数を領域に入れる。
  -- 領域の数は 0 から 1 に増えるので、`any-in-place` と同じ文は成り立たない。
  box-uncounted : Σ[ m ∈ (Val → M' Val) ]
    ((n : Word64) (w : Val) → CountedTriple 0 (R u64 n w) (m w) (R (own u64) n))
  box-uncounted = (λ w μ → back (run (alloc (var 0)) (w ∷ []) μ)) , λ n w → counted λ h f s r d hv →
    let (a , h' , (s' , p) , e , d' , hv' , q , c) =
          fundamental (alloc (var (here nil))) (n , tt) (w ∷ []) .spec h f s (sep-emp⁻ r) d hv
    in a , h' , (record s' { total = predℕ (s' .total) } , p) ,
       cong back e , d' , hv' , q , cong predℕ c
    where
    back : Res Val → Res Val
    back (ok a (mem h (s , p))) = ok a (mem h (record s { total = predℕ (s .total) } , p))
    back (error e) = error e
