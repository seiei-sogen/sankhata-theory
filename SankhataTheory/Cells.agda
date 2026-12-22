-- セルの数と、確保と解放の回数
--
-- `cells τ v` は、純粋な値 `v` の表現が所有する領域の数である。純粋な値と型だけで決まる。
-- 領域に重さを付けて足す `weight` の、どの重さも `1` とした場合に当たる。
-- `allocs` と `frees` は、型付けの導出を動かしたときの、確保と解放の回数である。
-- どちらも純粋な値の上で定義し、機械を使わない。
-- `alloc` を含まない項は、どの入力でも一度も確保しない (`no-alloc`)。
module SankhataTheory.Cells where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit)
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

-- 純粋な値 `v : ⟦ τ ⟧` の表現が所有する領域の重さの和。
-- 型の中の `own` を、値の形に沿って数える。中身の型が `a` の領域を、重さ `w a` と数える。
weight : (w : Ty → ℕ) (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
weight w u64 _ = 0
weight w (prod a b) (x , y) = weight w a x + weight w b y
weight w (sum a b) (inl x) = weight w a x
weight w (sum a b) (inr y) = weight w b y
weight w (own a) x = w a + weight w a x

-- 環境のうち、所有する変数の値の表現が所有する領域の重さの和。
weightEnv : (w : Ty → ℕ) (Δ : List Ty) → Usage → Env[ N ] Δ → ℕ
weightEnv w (τ ∷ Δ) (true ∷ u) (x , γ) = weight w τ x + weightEnv w Δ u γ
weightEnv w (_ ∷ Δ) (false ∷ u) (_ , γ) = weightEnv w Δ u γ
weightEnv w _ _ _ = 0

-- 純粋な値 `v : ⟦ τ ⟧` の表現が所有する領域の数。
cells : (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
cells = weight λ _ → 1

-- 環境のうち、所有する変数の値の表現が所有する領域の数。
cellsEnv : (Δ : List Ty) → Usage → Env[ N ] Δ → ℕ
cellsEnv = weightEnv λ _ → 1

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

-- 項と手続きが `alloc` を含まない。
NoAlloc : Tm → Type
NoAllocCmd : Cmd → Type
NoAlloc (var _) = Unit
NoAlloc (lit _) = Unit
NoAlloc (binop _ e₁ e₂) = NoAlloc e₁ × NoAlloc e₂
NoAlloc (pair e₁ e₂) = NoAlloc e₁ × NoAlloc e₂
NoAlloc (letPair e₁ e₂) = NoAlloc e₁ × NoAlloc e₂
NoAlloc (inl e) = NoAlloc e
NoAlloc (inr e) = NoAlloc e
NoAlloc (case e e₁ e₂) = NoAlloc e × NoAlloc e₁ × NoAlloc e₂
NoAlloc (letIn e₁ e₂) = NoAlloc e₁ × NoAlloc e₂
NoAlloc (alloc _) = ⊥
NoAlloc (free e) = NoAlloc e
NoAlloc (replace e₁ e₂) = NoAlloc e₁ × NoAlloc e₂
NoAlloc (borrow e c) = NoAlloc e × NoAllocCmd c
NoAllocCmd (exchange e) = NoAlloc e
NoAllocCmd (ret e) = NoAlloc e
NoAllocCmd (seq c₁ c₂) = NoAllocCmd c₁ × NoAllocCmd c₂
NoAllocCmd (onFst c) = NoAllocCmd c
NoAllocCmd (onSnd c) = NoAllocCmd c
NoAllocCmd (onOwn c) = NoAllocCmd c
NoAllocCmd (onSum c₁ c₂) = NoAllocCmd c₁ × NoAllocCmd c₂

no-alloc : (d : HasType Δ u e τ) (γ : Env Δ) → NoAlloc e → allocs d γ ≡ 0
no-allocCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) → NoAllocCmd c → costCmd 1 0 d x γ ≡ 0
no-alloc (var _) _ _ = refl
no-alloc (lit _) _ _ = refl
no-alloc (binop _ d₁ d₂) γ (n₁ , n₂) = cong₂ _+_ (no-alloc d₁ γ n₁) (no-alloc d₂ γ n₂)
no-alloc (pair _ d₁ d₂) γ (n₁ , n₂) = cong₂ _+_ (no-alloc d₁ γ n₁) (no-alloc d₂ γ n₂)
no-alloc (letPair _ d₁ d₂) γ (n₁ , n₂) = cong₂ _+_ (no-alloc d₁ γ n₁) (no-alloc d₂ _ n₂)
no-alloc (inl d) γ n = no-alloc d γ n
no-alloc (inr d) γ n = no-alloc d γ n
no-alloc (case _ d d₁ d₂) γ (n , n₁ , n₂) = cong₂ _+_ (no-alloc d γ n)
  (⊎.elim {C = λ v → ⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ)) v ≡ 0}
    (λ x → no-alloc d₁ (x , γ) n₁) (λ y → no-alloc d₂ (y , γ) n₂) (denote d γ))
no-alloc (letIn _ d₁ d₂) γ (n₁ , n₂) = cong₂ _+_ (no-alloc d₁ γ n₁) (no-alloc d₂ _ n₂)
no-alloc (free d) γ n = no-alloc d γ n
no-alloc (replace _ d₁ d₂) γ (n₁ , n₂) = cong₂ _+_ (no-alloc d₁ γ n₁) (no-alloc d₂ γ n₂)
no-alloc (borrow _ d c) γ (n , m) = cong₂ _+_ (no-alloc d γ n) (no-allocCmd c _ γ m)
no-allocCmd (exchange d) _ γ n = no-alloc d γ n
no-allocCmd (ret d) _ γ n = no-alloc d γ n
no-allocCmd (seq _ c₁ c₂) x γ (n₁ , n₂) =
  cong₂ _+_ (no-allocCmd c₁ x γ n₁) (no-allocCmd c₂ _ _ n₂)
no-allocCmd (onFst c) (x , _) γ n = no-allocCmd c x γ n
no-allocCmd (onSnd c) (_ , y) γ n = no-allocCmd c y γ n
no-allocCmd (onOwn c) x γ n = no-allocCmd c x γ n
no-allocCmd (onSum c₁ _) (inl x) γ (n , _) = no-allocCmd c₁ x γ n
no-allocCmd (onSum _ c₂) (inr y) γ (_ , n) = no-allocCmd c₂ y γ n
