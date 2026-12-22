-- 領域の数の保存
--
-- 項を動かすと、結果が所有する領域の数と解放の回数の和は、始めに所有する領域の数と確保の回数の和に等しい。
-- 領域の数 `cells` も回数も純粋な値の上で定義してあるので、証明は機械を使わない。
-- とくに、確保しない項は、領域の数を増やせない (`cells-bounded`)。
-- 環境と変数の補題は、領域にどんな重さ `w` を付けても成り立つ形で述べる。
module SankhataTheory.Conservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells

private variable
  N : Type
  Δ : List Ty
  u u₁ u₂ : Usage
  a τ : Ty
  e : Tm
  c : Cmd
  i k k' k₁ k₂ f f₁ f₂ m m' m₁ m₂ n n₁ n₂ : ℕ
  w : Ty → ℕ

swap-left : (k m n : ℕ) → k + (m + n) ≡ m + (k + n)
swap-left k m n = solveℕ!

-- `Copy` の型の値は、領域を所有しない。
copy-cells : (τ : Ty) → Copy τ → (v : ⟦ τ ⟧[ N ]) → weight w τ v ≡ 0
copy-cells u64 _ _ = refl
copy-cells (prod a b) (ca , cb) (x , y) = cong₂ _+_ (copy-cells a ca x) (copy-cells b cb y)
copy-cells (sum a b) (ca , _) (inl x) = copy-cells a ca x
copy-cells (sum a b) (_ , cb) (inr y) = copy-cells b cb y

-- 暗黙に捨ててよい変数は、領域を所有しない。
discard-cells : Discard Δ u → (γ : Env[ N ] Δ) → weightEnv w Δ u γ ≡ 0
discard-cells nil _ = refl
discard-cells (skip d) (_ , γ) = discard-cells d γ
discard-cells (copy {τ = τ} c d) (x , γ) = cong₂ _+_ (copy-cells τ c x) (discard-cells d γ)

-- 所有する変数を二つに分けると、領域の重さも二つに分かれる。
split-cells : Split Δ u u₁ u₂ → (γ : Env[ N ] Δ) →
  weightEnv w Δ u γ ≡ weightEnv w Δ u₁ γ + weightEnv w Δ u₂ γ
split-cells nil _ = refl
split-cells {w = w} (left {τ = τ} s) (x , γ) =
  cong (weight w τ x +_) (split-cells s γ) ∙ +-assoc (weight w τ x) _ _
split-cells {w = w} (right {u₁ = u₁} {τ = τ} s) (x , γ) =
  cong (weight w τ x +_) (split-cells s γ) ∙ swap-left (weight w τ x) (weightEnv w _ u₁ γ) _
split-cells (both {τ = τ} c s) (x , γ) =
  let z = copy-cells τ c x
  in cong₂ _+_ z (split-cells s γ) ∙ sym (cong₂ (λ k₁ k₂ → k₁ + _ + (k₂ + _)) z z)
split-cells (skip s) (_ , γ) = split-cells s γ

-- 変数を使うと、環境が所有する領域が、すべて結果に移る。
var-cells : (x : Var Δ u i τ) (γ : Env[ N ] Δ) → weight w τ (get x γ) ≡ weightEnv w Δ u γ
var-cells {τ = τ} {w = w} (here d) (x , γ) =
  sym (+-zero _) ∙ cong (weight w τ x +_) (sym (discard-cells d γ))
var-cells (there {o = false} _ x) (_ , γ) = var-cells x γ
var-cells {w = w} (there {o = true} {σ = σ} c x) (y , γ) =
  var-cells x γ ∙ cong (_+ weightEnv w _ _ γ) (sym (copy-cells σ c y))

-- 対を分解して束縛しても、環境が所有する領域の重さは変わらない。
pair-cells : (a b : Ty) (x : ⟦ a ⟧[ N ]) (y : ⟦ b ⟧[ N ]) (u : Usage) (γ : Env[ N ] Δ) →
  weightEnv w (b ∷ a ∷ Δ) (true ∷ true ∷ u) (y , x , γ) ≡
    weight w (prod a b) (x , y) + weightEnv w Δ u γ
pair-cells {w = w} a b x y _ _ =
  swap-left (weight w b y) (weight w a x) _ ∙ +-assoc (weight w a x) _ _

private
  -- 始めに `m` 個の領域を所有し、`n` 回確保して `f` 回解放すると、`k` 個の領域が残る。
  -- レコードで包むのは、四つの数を型検査器が推論できるようにするためである。
  record Balance (k f m n : ℕ) : Type where
    constructor balance
    field
      equation : k + f ≡ m + n

  open Balance

  -- 前と後の領域の数を、等しい数に取り替える。
  rebalance : k ≡ k' → m ≡ m' → Balance k f m n → Balance k' f m' n
  rebalance {f = f} {n = n} p q (balance r) =
    balance (cong (_+ f) (sym p) ∙ r ∙ cong (_+ n) q)

  -- 計算が触れない `i` 個の領域を足す。
  frame : (i : ℕ) → Balance k f m n → Balance (i + k) f (i + m) n
  frame i (balance r) = balance (sym (+-assoc i _ _) ∙ cong (i +_) r ∙ +-assoc i _ _)

  -- 二つの計算を順に動かす。
  -- 二つ目は、一つ目が残した `k₁` 個と、一つ目に渡さなかった `m₂` 個の領域から始める。
  sequence : Balance k₁ f₁ m₁ n₁ → m' ≡ k₁ + m₂ → Balance k₂ f₂ m' n₂ → m ≡ m₁ + m₂ →
    Balance k₂ (f₁ + f₂) m (n₁ + n₂)
  sequence {k₁} {f₁} {m₁} {n₁} {m'} {m₂} {k₂} {f₂} {n₂} {m} (balance p₁) q (balance p₂) s =
    balance (
      k₂ + (f₁ + f₂) ≡⟨ solveℕ! ⟩
      k₂ + f₂ + f₁ ≡⟨ cong (_+ f₁) (p₂ ∙ cong (_+ n₂) q) ⟩
      k₁ + m₂ + n₂ + f₁ ≡⟨ solveℕ! ⟩
      k₁ + f₁ + (m₂ + n₂) ≡⟨ cong (_+ (m₂ + n₂)) p₁ ⟩
      m₁ + n₁ + (m₂ + n₂) ≡⟨ solveℕ! ⟩
      m₁ + m₂ + (n₁ + n₂) ≡⟨ cong (_+ (n₁ + n₂)) (sym s) ⟩
      m + (n₁ + n₂) ∎)

  -- 二つの計算を順に動かし、どちらの結果も残す。
  parallel : Balance k₁ f₁ m₁ n₁ → Balance k₂ f₂ m₂ n₂ → m ≡ m₁ + m₂ →
    Balance (k₁ + k₂) (f₁ + f₂) m (n₁ + n₂)
  parallel p₁ p₂ = sequence p₁ refl (frame _ p₂)

  balanced : (d : HasType Δ u e τ) (γ : Env Δ) →
    Balance (cells τ (denote d γ)) (frees d γ) (cellsEnv Δ u γ) (allocs d γ)

  balancedCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) →
    Balance (cells a (act d x γ .fst) + cells τ (act d x γ .snd)) (costCmd 0 1 d x γ)
      (cells a x + cellsEnv Δ u γ) (costCmd 1 0 d x γ)

  balanced (var x) γ = balance (cong (_+ 0) (var-cells x γ))
  balanced (lit d) γ = balance (cong (_+ 0) (sym (discard-cells d γ)))
  balanced (binop s d₁ d₂) γ = parallel (balanced d₁ γ) (balanced d₂ γ) (split-cells s γ)
  balanced (pair s d₁ d₂) γ = parallel (balanced d₁ γ) (balanced d₂ γ) (split-cells s γ)
  balanced (letPair {u₂ = u₂} {a = a} {b = b} s d₁ d₂) γ =
    sequence (balanced d₁ γ) (pair-cells a b _ _ u₂ γ) (balanced d₂ _) (split-cells s γ)
  balanced (inl d) γ = balanced d γ
  balanced (inr d) γ = balanced d γ
  balanced (case {u₂ = u₂} {a = a} {b = b} {τ = τ} s d d₁ d₂) γ =
    sequence (balanced d γ) refl (branch (denote d γ)) (split-cells s γ)
    where
    branch : (v : ⟦ sum a b ⟧) →
      Balance (cells τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v))
        (⊎.rec (λ x → frees d₁ (x , γ)) (λ y → frees d₂ (y , γ)) v)
        (cells (sum a b) v + cellsEnv _ u₂ γ)
        (⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ)) v)
    branch (inl x) = balanced d₁ (x , γ)
    branch (inr y) = balanced d₂ (y , γ)
  balanced (letIn s d₁ d₂) γ =
    sequence (balanced d₁ γ) refl (balanced d₂ _) (split-cells s γ)
  balanced (alloc d) γ = balance (cong suc (balanced d γ .equation) ∙ sym (+-suc _ _))
  balanced (free d) γ = balance (+-suc _ _ ∙ balanced d γ .equation)
  balanced (replace {σ = σ} s d₁ d₂) γ =
    rebalance (cong suc (+-comm (cells σ _) _)) refl
      (parallel (balanced d₁ γ) (balanced d₂ γ) (split-cells s γ))
  balanced (borrow s d c) γ =
    sequence (balanced d γ) refl (frame 1 (balancedCmd c (denote d γ) γ)) (split-cells s γ)

  balancedCmd {a = a} (exchange d) x γ =
    rebalance (+-comm (cells a x) _) refl (frame (cells a x) (balanced d γ))
  balancedCmd {a = a} (ret d) x γ = frame (cells a x) (balanced d γ)
  balancedCmd {a = a} (seq s c₁ c₂) x γ =
    sequence (balancedCmd c₁ x γ) (+-assoc (cells a _) _ _) (balancedCmd c₂ _ _)
      (cong (cells a x +_) (split-cells s γ) ∙ +-assoc (cells a x) _ _)
  balancedCmd (onFst {a = a} {b = b} c) (x , y) γ =
    rebalance (regroup (cells a _)) (regroup (cells a x)) (frame (cells b y) (balancedCmd c x γ))
    where
    regroup : (k : ℕ) → cells b y + (k + m) ≡ k + cells b y + m
    regroup k = swap-left (cells b y) k _ ∙ +-assoc k _ _
  balancedCmd (onSnd {a = a} c) (x , y) γ =
    rebalance (+-assoc (cells a x) _ _) (+-assoc (cells a x) _ _)
      (frame (cells a x) (balancedCmd c y γ))
  balancedCmd (onOwn c) x γ = frame 1 (balancedCmd c x γ)
  balancedCmd (onSum c₁ _) (inl x) γ = balancedCmd c₁ x γ
  balancedCmd (onSum _ c₂) (inr y) γ = balancedCmd c₂ y γ

-- 領域の数の保存則。
conservation : (d : HasType Δ u e τ) (γ : Env Δ) →
  cells τ (denote d γ) + frees d γ ≡ cellsEnv Δ u γ + allocs d γ
conservation d γ = balanced d γ .equation

-- 借りた場所を使う手続きの保存則。場所にある値が所有する領域も、前と後の両方で数える。
conservationCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) →
  cells a (act d x γ .fst) + cells τ (act d x γ .snd) + costCmd 0 1 d x γ ≡
    cells a x + cellsEnv Δ u γ + costCmd 1 0 d x γ
conservationCmd d x γ = balancedCmd d x γ .equation

-- 確保しない項は、領域の数を増やせない。
cells-bounded : (d : HasType Δ u e τ) (γ : Env Δ) → allocs d γ ≡ 0 →
  cells τ (denote d γ) ≤ cellsEnv Δ u γ
cells-bounded d γ z =
  frees d γ , +-comm (frees d γ) _ ∙ conservation d γ ∙ cong (_ +_) z ∙ +-zero _
