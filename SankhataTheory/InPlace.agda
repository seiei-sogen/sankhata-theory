-- 確保しない項が計算する関数の特徴づけ
--
-- 純粋な関数 `f` を計算し、一度も確保しない項があるのは、
-- `f` が形ごとに一様で、どの入力でも領域の数を増やさないとき、そのときに限る。
-- 割り当て器 `L` は何でもよい。左の条件は機械についての文で、右の条件は純粋な関数だけについての文である。
open import SankhataTheory.Allocator

module SankhataTheory.InPlace (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat using (_∸_)
open import Cubical.Data.Nat.Order using (_≤_; n∸m≡0)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Optimal
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Symbolic L
open import SankhataTheory.LowerBound L

private variable
  σ τ : Ty

-- 純粋な関数 `f` を計算し、どの入力でも確保しない項がある。項に型が付くことは求めない。
InPlace : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
InPlace σ τ f = Σ[ e ∈ Tm ]
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple 0 (R σ v w) (run e (w ∷ [])) (R τ (f v)))

in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → InPlace σ τ f →
  Uniform σ τ f × ((v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v)
in-place (e , t) = computes-uniform {e = e} (λ v w → forget (t v w)) , in-place-cells e t

in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f → ((v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v) →
  InPlace σ τ f
in-place⁻ {σ} {τ} u le =
  let (e , d , spec) = uniform-optimal u in e , λ v w →
    subst2 (λ k x → CountedTriple k (R σ v w) (run e (w ∷ [])) (R τ x))
      (spec v .snd ∙ n∸m≡0 _ _ (le v)) (spec v .fst)
      (triple-conseq sep-emp⁻ (fundamental d (v , tt) (w ∷ [])) (λ _ r → r))
