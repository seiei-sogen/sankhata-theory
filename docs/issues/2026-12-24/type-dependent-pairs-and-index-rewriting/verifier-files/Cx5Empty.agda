-- 予想 5 (`DependentRewrite` の `NaiveRewrite`) は、機械を動かさなくても否定できる
--
-- `NaiveRewrite` は、三つ組の外で、新しい添字で決まる型の純粋な値 `y'` を一つ求める。
-- 新しい添字で決まる型の純粋な値の型が空なら、`y'` はない。
-- 事前条件を満たすヒープも、機械の実行も、使わない。
module SankhataTheory.Cx5Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Sigma using (_,_; fst)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite
open import SankhataTheory.Cx5Tag using (Tag; z)
open import SankhataTheory.Cx5Padded using (setInr; setInr-typed)

-- 純粋な値のない型。
Void : Sem
Void .Pure = ⊥
Void .Rep ()

-- タグが `inl` なら機械整数、`inr` なら値のない型。
Gone : ⟦ sum u64 u64 ⟧ → Sem
Gone (inl _) = ⌜ u64 ⌝
Gone (inr _) = Void

module _ (L : Allocator) where

  open import SankhataTheory.Triple L using (hole)

  naive-rewrite-false : ¬ NaiveRewrite L
  naive-rewrite-false N =
    N {Γ = ◇} {u = []} {c = setInr} {o = []} {A = λ _ → Tag} {B = λ _ → Gone}
      {v = λ _ → inl z , z} {x₁ = λ _ → inr z} {Q = λ _ → Tag ∋ inl z}
      setInr-typed tt [] 0 (λ w → w) (hole λ _ → refl) .fst
