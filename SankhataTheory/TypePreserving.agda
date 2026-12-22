-- 型を保つ書き換え
--
-- `replace` は、古い中身と型の違う中身を入れてよい。この緩さが、確保しない計算の力を増やすことを示す。
-- どの `replace` も中身の型を保ち、`borrow` を使わない導出を考える (`TypePreserving`)。
-- このとき、確保せずに `own (own u64)` から `own (own u64)` へ計算できるのは、恒等関数だけである
-- (`typePreserving-identity`)。内側の領域の中身に `1` を足すことはできない。
--
-- 外側の領域の中身を取り替えるには、外側、内側、代わりの三つの領域が要る。
-- 手元の領域は二つで、確保しない項は領域の数を増やせない (`Conservation`)。
--
-- 内側の領域の中身に `1` を足すには、次のどれか一つがあればよい。
-- 余分な領域を一つ受け取る (`spare-addOne`)。`borrow` を使う (`borrow-addOne`)。
-- `replace` で中身の型を変える (`typeChanging-addOne`)。
module SankhataTheory.TypePreserving where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; m+n≡0→m≡0×n≡0; snotz; znots)
open import Cubical.Data.Nat.Order
  using (_≤_; ≤-refl; ≤-trans; ≤-+k; ≤-k+; ≤-+-≤; ≤SumLeft; ≤SumRight; suc-≤-suc; ¬m<m)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Conservation
open import SankhataTheory.Examples using (addOneInside-typed)

private variable
  Δ : List Ty
  u u₁ u₂ : Usage
  σ τ : Ty
  e : Tm
  i : ℕ

-- 導出は `borrow` を使わない。
-- 型 `σ` の中身を型 `τ` の中身に取り替える `replace` は、どれも `P σ τ` を満たす。
EveryReplace : (Ty → Ty → Type) → HasType Δ u e τ → Type
EveryReplace P (var _) = Unit
EveryReplace P (lit _) = Unit
EveryReplace P (binop _ d₁ d₂) = EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (pair _ d₁ d₂) = EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (letPair _ d₁ d₂) = EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (inl d) = EveryReplace P d
EveryReplace P (inr d) = EveryReplace P d
EveryReplace P (case _ d d₁ d₂) = EveryReplace P d × EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (letIn _ d₁ d₂) = EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (alloc d) = EveryReplace P d
EveryReplace P (free d) = EveryReplace P d
EveryReplace P (replace {σ = σ} {τ = τ} _ d₁ d₂) = P σ τ × EveryReplace P d₁ × EveryReplace P d₂
EveryReplace P (borrow _ _ _) = ⊥

-- 導出は `borrow` を使わず、どの `replace` でも、古い中身と新しい中身の型が等しい。
TypePreserving : HasType Δ u e τ → Type
TypePreserving = EveryReplace _≡_

-- 導出は `borrow` を使わない。`replace` は中身の型を変えてよい。
BorrowFree : HasType Δ u e τ → Type
BorrowFree = EveryReplace λ _ _ → Unit

private
  left-bounded : Split Δ u u₁ u₂ → (γ : Env Δ) → cellsEnv Δ u₁ γ ≤ cellsEnv Δ u γ
  left-bounded s γ = subst (_ ≤_) (sym (split-cells s γ)) ≤SumLeft

  right-bounded : Split Δ u u₁ u₂ → (γ : Env Δ) → cellsEnv Δ u₂ γ ≤ cellsEnv Δ u γ
  right-bounded s γ = subst (_ ≤_) (sym (split-cells s γ)) ≤SumRight

  -- 一つ目の部分項が確保しなければ、その結果と残りの環境とを合わせても、領域の数は増えない。
  rest-bounded : Split Δ u u₁ u₂ → (d : HasType Δ u₁ e σ) (γ : Env Δ) → allocs d γ ≡ 0 →
    cells σ (denote d γ) + cellsEnv Δ u₂ γ ≤ cellsEnv Δ u γ
  rest-bounded s d γ z = subst (_ ≤_) (sym (split-cells s γ)) (≤-+k (cells-bounded d γ z))

  occupied : τ ≡ own u64 → (x : ⟦ τ ⟧) → 1 ≤ cells τ x
  occupied p = subst (λ τ → (x : ⟦ τ ⟧) → 1 ≤ cells τ x) (sym p) (λ _ → ≤-refl)

  -- `u64` を `own` で包んだ型の値が持つ機械整数。ほかの型での値は使わない。
  content : (τ : Ty) → ⟦ τ ⟧ → Word64
  content u64 n = n
  content (own a) x = content a x
  content _ _ = fromℕ 0

  module _ (n₀ : Word64) where

    -- 不変量。値の中にある `own (own u64)` の値は、どれも中身が `n₀` である。
    Fixed : (τ : Ty) → ⟦ τ ⟧ → Type
    Fixed u64 _ = Unit
    Fixed (prod a b) (x , y) = Fixed a x × Fixed b y
    Fixed (sum a b) (inl x) = Fixed a x
    Fixed (sum a b) (inr y) = Fixed b y
    Fixed (own a) x = (a ≡ own u64 → content a x ≡ n₀) × Fixed a x

    FixedEnv : (Δ : List Ty) → Env Δ → Type
    FixedEnv [] _ = Unit
    FixedEnv (τ ∷ Δ) (x , γ) = Fixed τ x × FixedEnv Δ γ

    fixed-get : (x : Var Δ u i τ) (γ : Env Δ) → FixedEnv Δ γ → Fixed τ (get x γ)
    fixed-get (here _) _ (g , _) = g
    fixed-get (there _ x) (_ , γ) (_ , g) = fixed-get x γ g

    -- 所有する領域が二つ以下のとき、確保しない、型を保つ導出は、不変量を保つ。
    fixed : (d : HasType Δ u e τ) → TypePreserving d → (γ : Env Δ) → FixedEnv Δ γ →
      allocs d γ ≡ 0 → cellsEnv Δ u γ ≤ 2 → Fixed τ (denote d γ)
    fixed (var x) _ γ g _ _ = fixed-get x γ g
    fixed (lit _) _ _ _ _ _ = tt
    fixed (binop _ _ _) _ _ _ _ _ = tt
    fixed (pair s d₁ d₂) (t₁ , t₂) γ g z l =
      let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
      in fixed d₁ t₁ γ g z₁ (≤-trans (left-bounded s γ) l) ,
         fixed d₂ t₂ γ g z₂ (≤-trans (right-bounded s γ) l)
    fixed (letPair {u₂ = u₂} {a = a} {b = b} s d₁ d₂) (t₁ , t₂) γ g z l =
      let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
          (gx , gy) = fixed d₁ t₁ γ g z₁ (≤-trans (left-bounded s γ) l)
      in fixed d₂ t₂ _ (gy , gx , g) z₂
           (subst (_≤ 2) (sym (pair-cells a b _ _ u₂ γ)) (≤-trans (rest-bounded s d₁ γ z₁) l))
    fixed (inl d) t γ g z l = fixed d t γ g z l
    fixed (inr d) t γ g z l = fixed d t γ g z l
    fixed {τ = τ} (case {u₂ = u₂} {a = a} {b = b} s d d₁ d₂) (t , t₁ , t₂) γ g z l =
      let (z₀ , z₁) = m+n≡0→m≡0×n≡0 {allocs d γ} z
      in branch (denote d γ) (fixed d t γ g z₀ (≤-trans (left-bounded s γ) l)) z₁
           (≤-trans (rest-bounded s d γ z₀) l)
      where
      branch : (v : ⟦ sum a b ⟧) → Fixed (sum a b) v →
        ⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ)) v ≡ 0 →
        cells (sum a b) v + cellsEnv _ u₂ γ ≤ 2 →
        Fixed τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v)
      branch (inl x) gx = fixed d₁ t₁ (x , γ) (gx , g)
      branch (inr y) gy = fixed d₂ t₂ (y , γ) (gy , g)
    fixed (letIn s d₁ d₂) (t₁ , t₂) γ g z l =
      let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
          gx = fixed d₁ t₁ γ g z₁ (≤-trans (left-bounded s γ) l)
      in fixed d₂ t₂ _ (gx , g) z₂ (≤-trans (rest-bounded s d₁ γ z₁) l)
    fixed (alloc _) _ _ _ z _ = ⊥.rec (snotz z)
    fixed (free d) t γ g z l = fixed d t γ g z l .snd
    -- 新しい中身の型が `own u64` なら、古い中身の型も `own u64` である。
    -- このとき領域が三つ要るが、手元には二つしかない。
    fixed (replace {σ = σ} {τ = τ} s d₁ d₂) (q , t₁ , t₂) γ g z l =
      ((λ p → ⊥.rec (¬m<m (≤-trans (three p) two))) , gy) , gx
      where
      z₁ = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z .fst
      z₂ = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z .snd
      gx = fixed d₁ t₁ γ g z₁ (≤-trans (left-bounded s γ) l) .snd
      gy = fixed d₂ t₂ γ g z₂ (≤-trans (right-bounded s γ) l)
      three : τ ≡ own u64 → 3 ≤ cells (own σ) (denote d₁ γ) + cells τ (denote d₂ γ)
      three p = ≤-+-≤ (suc-≤-suc (occupied (q ∙ p) (denote d₁ γ))) (occupied p (denote d₂ γ))
      two : cells (own σ) (denote d₁ γ) + cells τ (denote d₂ γ) ≤ 2
      two = ≤-trans (≤-k+ (cells-bounded d₂ γ z₂)) (≤-trans (rest-bounded s d₁ γ z₁) l)

-- 型を保つ導出が、確保せずに `own (own u64)` から `own (own u64)` へ計算するのは、恒等関数だけである。
typePreserving-identity : (d : HasType (own (own u64) ∷ []) (true ∷ []) e (own (own u64))) →
  TypePreserving d → (n : Word64) → allocs d (n , tt) ≡ 0 → denote d (n , tt) ≡ n
typePreserving-identity d t n z =
  fixed n d t (n , tt) (((λ _ → refl) , (λ _ → refl) , tt) , tt) z ≤-refl .fst refl

-- だから、型を保つ導出は、確保せずに内側の中身に `1` を足すことができない。
no-typePreserving-addOne :
  ¬ (Σ[ e ∈ Tm ] Σ[ d ∈ HasType (own (own u64) ∷ []) (true ∷ []) e (own (own u64)) ]
    TypePreserving d × ((n : Word64) → allocs d (n , tt) ≡ 0) ×
      ((n : Word64) → denote d (n , tt) ≡ eval add n (fromℕ 1)))
no-typePreserving-addOne (_ , d , t , z , f) =
  znots (cong toℕ (sym (typePreserving-identity d t (fromℕ 0) (z _)) ∙ f (fromℕ 0)))

private
  -- 変数 `0` の `own u64` の値の中身に、その場で `1` を足す。
  increment : Tm
  increment =
    letPair (replace (var 0) (lit (fromℕ 0))) (
    letPair (replace (var 1) (binop add (var 0) (lit (fromℕ 1)))) (
    var 1))

  -- `increment` に型が付く。`Δ` の変数は使わない。
  -- 二つの仮定は、それらを捨ててよいことと、どの部分項に渡してもよいことを表す。
  increment-typed : Discard Δ u → Split Δ u u u →
    HasType (own u64 ∷ Δ) (true ∷ u) increment (own u64)
  increment-typed w s =
    letPair (left s) (replace (left s) (var (here w)) (lit (skip w))) (
    letPair (left (left (skip s)))
      (replace (right (left (skip s))) (var (there tt (here (skip w))))
        (binop (left (skip (skip s))) (var (here (skip (skip w)))) (lit (skip (skip (skip w)))))) (
    var (there tt (here (skip (skip (skip w)))))))

-- 余分な領域を一つ受け取れば、型を保つ導出でも、確保せずに `1` を足せる。
-- 余分な領域を外側の領域に入れて内側の領域を取り出し、書き換えてから入れ直す。
-- 余分な領域は、もとの中身のまま返る。
spare-addOne :
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (own (own u64) ∷ own u64 ∷ []) (true ∷ true ∷ []) e
      (prod (own (own u64)) (own u64)) ]
    TypePreserving d × ((n m : Word64) → allocs d (n , m , tt) ≡ 0) ×
      ((n m : Word64) → denote d (n , m , tt) ≡ (eval add n (fromℕ 1) , m))
spare-addOne =
  letPair (replace (var 0) (var 1)) (replace (var 1) increment) ,
  letPair (left (left nil))
    (replace (left (right nil)) (var (here (skip nil))) (var (there tt (here nil))))
    (replace (right (left (skip (skip nil)))) (var (there tt (here (skip (skip nil)))))
      (increment-typed (skip (skip (skip nil))) (skip (skip (skip nil))))) ,
  ((refl , _) , refl , _ , (refl , _) , (refl , _) , _) , (λ _ _ → refl) , (λ _ _ → refl)

-- `borrow` を使えば、余分な領域も、中身の型を変える `replace` も要らない。
borrow-addOne : (n : Word64) → (allocs addOneInside-typed (n , tt) ≡ 0) ×
  (denote addOneInside-typed (n , tt) .fst ≡ eval add n (fromℕ 1))
borrow-addOne _ = refl , refl

-- `replace` が中身の型を変えてよければ、`borrow` も余分な領域も要らない。
-- 外側の領域に機械整数を入れて、内側の領域を取り出す。
typeChanging-addOne :
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (own (own u64) ∷ []) (true ∷ []) e (own (own u64)) ]
    BorrowFree d × ((n : Word64) → allocs d (n , tt) ≡ 0) ×
      ((n : Word64) → denote d (n , tt) ≡ eval add n (fromℕ 1))
typeChanging-addOne =
  letPair (letPair (replace (var 0) (lit (fromℕ 0))) (replace (var 1) increment)) (var 1) ,
  letPair (left nil)
    (letPair (left nil) (replace (left nil) (var (here nil)) (lit (skip nil)))
      (replace (right (left (skip nil))) (var (there tt (here (skip nil))))
        (increment-typed (skip (skip nil)) (skip (skip nil)))))
    (var (there tt (here (skip nil)))) ,
  _ , (λ _ → refl) , (λ _ → refl)
