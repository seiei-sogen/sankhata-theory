-- 純粋な意味
--
-- 型 `τ` に Agda の型 `⟦ τ ⟧` を、型の付いた項に Agda の関数を割り当てる。
-- ポインタもヒープも現れない。
module SankhataTheory.Pure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing

-- 型 `τ` の純粋な値の型 `⟦ τ ⟧`。`own` は消える。
⟦_⟧ : Ty → Type
⟦ u64 ⟧ = Word64
⟦ prod a b ⟧ = ⟦ a ⟧ × ⟦ b ⟧
⟦ sum a b ⟧ = ⟦ a ⟧ ⊎ ⟦ b ⟧
⟦ own a ⟧ = ⟦ a ⟧

-- 純粋な値の環境。`Δ` の変数すべてに値を持つ。
Env : List Ty → Type
Env [] = Unit
Env (τ ∷ Δ) = ⟦ τ ⟧ × Env Δ

private variable
  Δ : List Ty
  u : Usage
  τ : Ty
  e : Tm

-- 変数の純粋な値を、環境から取り出す。
get : ∀ {i} → Var Δ u i τ → Env Δ → ⟦ τ ⟧
get (here _) γ = γ .fst
get (there _ x) γ = get x (γ .snd)

-- 型の付いた項の純粋な意味 `⟦e⟧`。純粋な値の環境から純粋な値への関数である。
denote : HasType Δ u e τ → Env Δ → ⟦ τ ⟧
denote (var x) γ = get x γ
denote (lit {n = n} _) _ = n
denote (binop {op = op} _ d₁ d₂) γ = eval op (denote d₁ γ) (denote d₂ γ)
denote (pair _ d₁ d₂) γ = denote d₁ γ , denote d₂ γ
denote (letPair _ d₁ d₂) γ = denote d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ)
denote (inl d) γ = inl (denote d γ)
denote (inr d) γ = inr (denote d γ)
denote (case _ d d₁ d₂) γ =
  ⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) (denote d γ)
denote (letIn _ d₁ d₂) γ = denote d₂ (denote d₁ γ , γ)
denote (alloc d) γ = denote d γ
denote (free d) γ = denote d γ
denote (replace _ d₁ d₂) γ = denote d₂ γ , denote d₁ γ
