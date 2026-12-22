-- セルの数と、命令の回数
--
-- `cells τ v` は、純粋な値 `v` の表現が所有する領域の数である。純粋な値と型だけで決まる。
-- 領域に重さを付けて足す `weight` の、どの重さも `1` とした場合に当たる。
-- `cost ω d γ` は、型付けの導出 `d` を動かしたときに動く命令の、値段の和である。
-- 値段 `ω` は、命令の種類ごとに決める。確保だけを数えれば `allocs`、解放だけを数えれば `frees` になる。
-- どれも純粋な値の上で定義し、機械を使わない。
-- 確保と解放の回数が、機械が実際に行う回数に等しいことは、`Adequacy` と `Freed` で示す。
-- どの種類の命令の回数も、機械の実行に沿って数えた回数に等しいことは、`Steps` で示す。
-- `alloc` を含まない項は、どの入力でも一度も確保しない (`no-alloc`)。
module SankhataTheory.Cells where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; _∷_)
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

-- 純粋な値 `v : ⟦ τ ⟧` の表現が所有する領域の数。
cells : (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
cells = weight λ _ → 1

-- 環境のうち、所有する変数の値の表現が所有する領域の数。
cellsEnv : (Δ : List Ty) → Usage → Env[ N ] Δ → ℕ
cellsEnv (τ ∷ Δ) (true ∷ u) (x , γ) = cells τ x + cellsEnv Δ u γ
cellsEnv (_ ∷ Δ) (false ∷ u) (_ , γ) = cellsEnv Δ u γ
cellsEnv _ _ _ = 0

-- 数える命令の種類。項と手続きの構文のうち、変数と `letIn` のほかのものである。
-- 変数と `letIn` は、値に名前を付けて使うだけなので、数えない。
data Instr : Type where
  lit binop pair letPair inl inr case alloc free replace borrow : Instr
  exchange ret seq onFst onSnd onOwn onSum : Instr

-- 命令の種類ごとの値段。
Prices : Type
Prices = Instr → ℕ

-- 導出を環境 `γ` で動かしたときのコスト。動かす命令の値段の和である。
cost : Prices → HasType Δ u e τ → Env Δ → ℕ

-- 借りた場所を使う手続きのコスト。
costCmd : Prices → HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ

cost ω (var _) _ = 0
cost ω (lit _) _ = ω lit
cost ω (binop _ d₁ d₂) γ = ω binop + (cost ω d₁ γ + cost ω d₂ γ)
cost ω (pair _ d₁ d₂) γ = ω pair + (cost ω d₁ γ + cost ω d₂ γ)
cost ω (letPair _ d₁ d₂) γ =
  ω letPair + (cost ω d₁ γ + cost ω d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ))
cost ω (inl d) γ = ω inl + cost ω d γ
cost ω (inr d) γ = ω inr + cost ω d γ
cost ω (case _ d d₁ d₂) γ =
  ω case + (cost ω d γ + ⊎.rec (λ x → cost ω d₁ (x , γ)) (λ y → cost ω d₂ (y , γ)) (denote d γ))
cost ω (letIn _ d₁ d₂) γ = cost ω d₁ γ + cost ω d₂ (denote d₁ γ , γ)
cost ω (alloc d) γ = ω alloc + cost ω d γ
cost ω (free d) γ = ω free + cost ω d γ
cost ω (replace _ d₁ d₂) γ = ω replace + (cost ω d₁ γ + cost ω d₂ γ)
cost ω (borrow _ d c) γ = ω borrow + (cost ω d γ + costCmd ω c (denote d γ) γ)

costCmd ω (exchange d) _ γ = ω exchange + cost ω d γ
costCmd ω (ret d) _ γ = ω ret + cost ω d γ
costCmd ω (seq _ c₁ c₂) x γ =
  ω seq + (costCmd ω c₁ x γ + costCmd ω c₂ (act c₁ x γ .fst) (act c₁ x γ .snd , γ))
costCmd ω (onFst c) (x , _) γ = ω onFst + costCmd ω c x γ
costCmd ω (onSnd c) (_ , y) γ = ω onSnd + costCmd ω c y γ
costCmd ω (onOwn c) x γ = ω onOwn + costCmd ω c x γ
costCmd ω (onSum c₁ _) (inl x) γ = ω onSum + costCmd ω c₁ x γ
costCmd ω (onSum _ c₂) (inr y) γ = ω onSum + costCmd ω c₂ y γ

-- 確保だけを一回と数える値段と、解放だけを一回と数える値段。
onAlloc onFree : Prices
onAlloc alloc = 1
onAlloc _ = 0
onFree free = 1
onFree _ = 0

-- 確保の回数。
allocs : HasType Δ u e τ → Env Δ → ℕ
allocs = cost onAlloc

allocsCmd : HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ
allocsCmd = costCmd onAlloc

-- 解放の回数。
frees : HasType Δ u e τ → Env Δ → ℕ
frees = cost onFree

freesCmd : HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ
freesCmd = costCmd onFree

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
no-allocCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) → NoAllocCmd c → allocsCmd d x γ ≡ 0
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
