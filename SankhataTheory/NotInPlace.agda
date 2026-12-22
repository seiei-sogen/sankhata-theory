-- 確保しない項では計算できない関数の例
--
-- `in-place` の二つの条件は、どちらも外せない。
-- 機械整数が `0` かどうかを和で返す関数 `isZero` は、領域の数を増やさないが、形ごとに一様でない (`isZero-not-in-place`)。
-- 機械整数を領域に入れる関数は、形ごとに一様だが、領域の数を増やす (`box-not-in-place`)。
--
-- `isZero` は、確保してよいとしても、どの項でも計算できない (`isZero-not-computed`)。
-- モナド `M` の計算ならば、一度も確保せず、アドレスの付け替えについて不変なものでも、この関数を計算できる
-- (`testZero-computes`、`testZero-addrInvariant`)。
-- だから、行儀の良い計算が確保せずに計算する関数を、すべて項で書けるわけではない。
module SankhataTheory.NotInPlace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; caseNat)
open import Cubical.Data.Nat.Order using (¬-<-zero)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Uniform
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Rep
open import SankhataTheory.Triple bump
open import SankhataTheory.Invariance
import SankhataTheory.Symbolic
import SankhataTheory.InPlace

private variable
  N N' : Type
  σ τ : Ty

shape-map : (τ : Ty) (g : N → N') (v : ⟦ τ ⟧[ N ]) → shape τ (mapPure τ g v) ≡ shape τ v
shape-map u64 _ _ = refl
shape-map (prod a b) g (x , y) = cong₂ _,_ (shape-map a g x) (shape-map b g y)
shape-map (sum a b) g (inl x) = cong inl (shape-map a g x)
shape-map (sum a b) g (inr y) = cong inr (shape-map b g y)
shape-map (own a) g x = shape-map a g x

-- 一様な関数では、出力の形は入力の形だけで決まる。
uniform-shape : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f → (v v' : ⟦ σ ⟧) →
  shape σ v ≡ shape σ v' → shape τ (f v) ≡ shape τ (f v')
uniform-shape {σ = σ} {τ = τ} {f = f} (φ , e) v v' p =
  go v ∙ cong (λ s → shape τ (φ s)) p ∙ sym (go v')
  where
  go : ∀ v → shape τ (f v) ≡ shape τ (φ (shape σ v))
  go v = cong (shape τ) (e v) ∙ shape-map τ _ _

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

-- 機械整数を領域に入れる項は、必ず確保する。
box-not-in-place : (L : Allocator) → ¬ SankhataTheory.InPlace.InPlace L u64 (own u64) (λ n → n)
box-not-in-place L p = ¬-<-zero (SankhataTheory.InPlace.in-place L p .snd (fromℕ 0))

-- `isZero` を計算する、機械の計算。機械整数の値で分岐する。
testZero : Val → M Val
testZero w = matchInt w λ n → M.pure (caseNat (inl (int n)) (inr (int n)) (toℕ n))

testZero-computes : (v : ⟦ u64 ⟧) (w : Val) →
  CountedTriple 0 (R u64 v w) (testZero w) (R (sum u64 u64) (isZero v))
testZero-computes v _ .spec _ f s (u64 ε) hd hv = _ , ∅ , s , refl , hd , hv , go (toℕ v) , refl
  where
  go : (k : ℕ) →
    R (sum u64 u64) (caseNat (inl v) (inr v) k) (caseNat (inl (int v)) (inr (int v)) k) ∅
  go zero = inl (u64 ε)
  go (suc _) = inr (u64 ε)

testZero-addrInvariant : AddrInvariant testZero
testZero-addrInvariant β _ _ hw = mrel-matchInt hw λ n → mrel-pure (go n (toℕ n))
  where
  go : (n : Word64) (k : ℕ) → ValRel β (caseNat (inl (int n)) (inr (int n)) k)
    (caseNat (inl (int n)) (inr (int n)) k)
  go _ zero = inl int
  go _ (suc _) = inr int
