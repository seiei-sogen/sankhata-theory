-- セルの数と、確保と解放の回数
--
-- `cells τ v` は、純粋な値 `v` の表現が所有する領域の数である。純粋な値と型だけで決まる。
-- `allocs` と `frees` は、型付けの導出を動かしたときの、確保と解放の回数である。
-- どちらも純粋な値の上で定義し、機械を使わない。
module SankhataTheory.Cells where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure

private variable
  N : Type
  Δ : List Ty
  u : Usage
  a τ : Ty
  e : Tm
  c : Cmd

-- 純粋な値 `v : ⟦ τ ⟧` の表現が所有する領域の数。型の中の `own` を、値の形に沿って数える。
cells : (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
cells u64 _ = 0
cells (prod a b) (x , y) = cells a x + cells b y
cells (sum a b) (inl x) = cells a x
cells (sum a b) (inr y) = cells b y
cells (own a) x = suc (cells a x)

-- 環境のうち、所有する変数の値の表現が所有する領域の数。
cellsEnv : (Δ : List Ty) → Usage → Env[ N ] Δ → ℕ
cellsEnv (τ ∷ Δ) (true ∷ u) (x , γ) = cells τ x + cellsEnv Δ u γ
cellsEnv (_ ∷ Δ) (false ∷ u) (_ , γ) = cellsEnv Δ u γ
cellsEnv _ _ _ = 0

-- 導出を環境 `γ` で動かしたときのコスト。確保を一回 `α`、解放を一回 `φ` と数える。
cost : (α φ : ℕ) → HasType Δ u e τ → Env Δ → ℕ

-- 借りた場所を使う手続きのコスト。
costCmd : (α φ : ℕ) → HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ

cost α φ (var _) _ = 0
cost α φ (lit _) _ = 0
cost α φ (binop _ d₁ d₂) γ = cost α φ d₁ γ + cost α φ d₂ γ
cost α φ (pair _ d₁ d₂) γ = cost α φ d₁ γ + cost α φ d₂ γ
cost α φ (letPair _ d₁ d₂) γ =
  cost α φ d₁ γ + cost α φ d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ)
cost α φ (inl d) γ = cost α φ d γ
cost α φ (inr d) γ = cost α φ d γ
cost α φ (case _ d d₁ d₂) γ =
  cost α φ d γ + ⊎.rec (λ x → cost α φ d₁ (x , γ)) (λ y → cost α φ d₂ (y , γ)) (denote d γ)
cost α φ (letIn _ d₁ d₂) γ = cost α φ d₁ γ + cost α φ d₂ (denote d₁ γ , γ)
cost α φ (alloc d) γ = α + cost α φ d γ
cost α φ (free d) γ = φ + cost α φ d γ
cost α φ (replace _ d₁ d₂) γ = cost α φ d₁ γ + cost α φ d₂ γ
cost α φ (borrow _ d c) γ = cost α φ d γ + costCmd α φ c (denote d γ) γ

costCmd α φ (exchange d) _ γ = cost α φ d γ
costCmd α φ (ret d) _ γ = cost α φ d γ
costCmd α φ (seq _ c₁ c₂) x γ =
  costCmd α φ c₁ x γ + costCmd α φ c₂ (act c₁ x γ .fst) (act c₁ x γ .snd , γ)
costCmd α φ (onFst c) (x , _) γ = costCmd α φ c x γ
costCmd α φ (onSnd c) (_ , y) γ = costCmd α φ c y γ
costCmd α φ (onOwn c) x γ = costCmd α φ c x γ
costCmd α φ (onSum c₁ _) (inl x) γ = costCmd α φ c₁ x γ
costCmd α φ (onSum _ c₂) (inr y) γ = costCmd α φ c₂ y γ

-- 確保の回数。
allocs : HasType Δ u e τ → Env Δ → ℕ
allocs = cost 1 0

-- 解放の回数。
frees : HasType Δ u e τ → Env Δ → ℕ
frees = cost 0 1
