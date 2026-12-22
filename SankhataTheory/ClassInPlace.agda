-- 領域の種類を保つ、確保しない項が計算する関数の特徴づけ
--
-- 領域を種類に分け、どの `replace` も、古い中身と同じ種類の中身を入れる導出を考える。
-- このような導出で、一度も確保せずに純粋な関数 `f` を計算できるのは、
-- `f` が形ごとに一様で、どの種類の領域の数も増やさないとき、そのときに限る
-- (`class-in-place`、`class-in-place⁻`)。
-- `borrow` に課す条件 `B` は何でもよい。`borrow` を許しても禁じても、計算できる関数は変わらない。
--
-- 行きは、導出についての帰納法で示す (`bounded`)。
-- 帰りは、`Assemble` で項を組み立てる。空いた領域の中から、出力に要る種類の領域を順に探す (`find`)。
-- どの種類にも、暗黙に捨ててよい中身があることを使う。領域を空けるときに、代わりに入れる値が要るからである。
--
-- 種類を中身の型そのものとすると、`own` を含む型の種類には、そのような中身がない。
-- このとき `borrow` を禁じると、二つの条件を満たしても、確保せずには計算できない関数がある
-- (`TypePreserving.no-typePreserving-addOne`)。
open import Cubical.Foundations.Prelude
open import SankhataTheory.Class

module SankhataTheory.ClassInPlace (B : Type) (C : Classification) where

open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-comm; +-assoc; m+n≡0→m≡0×n≡0; snotz)
open import Cubical.Data.Nat.Order
  using (_≤_; zero-≤; suc-≤-suc; ≤-refl; ≤-trans; ≤-+k; ≤-k+; ≤-+-≤; ≤-k+-cancel; ≤SumRight;
    ¬-<-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.Conservation
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Symbolic bump using (denote-uniform)

open Classification C
open import SankhataTheory.Code B SameClass
open import SankhataTheory.Assemble B C

private variable
  N : Type
  Δ : List Ty
  u u₁ u₂ : Usage
  a σ τ : Ty
  e : Tm
  c : Cmd
  m m' n n' : ℕ

-- `replace` が領域の重さ `w` を増やさないとする。
module _ {w : Ty → ℕ} {P : Ty → Ty → Type} (shrink : ∀ {σ τ} → P σ τ → w τ ≤ w σ) where

  private
    swap-right : (k m n : ℕ) → k + m + n ≡ k + n + m
    swap-right k m n = solveℕ!

    -- 二つの部分項に分けた領域を合わせる。
    combine : Split Δ u u₁ u₂ → (γ : Env Δ) → m ≤ weightEnv w Δ u₁ γ → n ≤ weightEnv w Δ u₂ γ →
      m + n ≤ weightEnv w Δ u γ
    combine s γ p q = subst (_ ≤_) (sym (split-cells s γ)) (≤-+-≤ p q)

    -- 計算が触れない領域の重さ `k` を足す。
    frame : (k : ℕ) → m + n ≤ m' + n' → k + m + n ≤ k + m' + n'
    frame k p = subst2 _≤_ (+-assoc k _ _) (+-assoc k _ _) (≤-k+ {k = k} p)

  -- 確保しない導出は、所有する領域の重さの和を増やさない。
  bounded : (d : HasType Δ u e τ) → EveryReplace B P d → (γ : Env Δ) → allocs d γ ≡ 0 →
    weight w τ (denote d γ) ≤ weightEnv w Δ u γ

  -- 借りた場所を使う手続きでも同じである。場所にある値が所有する領域も、前と後の両方で数える。
  boundedCmd : (d : HasCmd Δ u a c τ) → EveryReplaceCmd B P d → (x : ⟦ a ⟧) (γ : Env Δ) →
    costCmd 1 0 d x γ ≡ 0 →
    weight w a (act d x γ .fst) + weight w τ (act d x γ .snd) ≤ weight w a x + weightEnv w Δ u γ

  bounded (var x) _ γ _ = 0 , var-cells x γ
  bounded (lit _) _ _ _ = zero-≤
  bounded (binop _ _ _) _ _ _ = zero-≤
  bounded (pair s d₁ d₂) (k₁ , k₂) γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in combine s γ (bounded d₁ k₁ γ z₁) (bounded d₂ k₂ γ z₂)
  bounded (letPair {u₂ = u₂} {a = a} {b = b} s d₁ d₂) (k₁ , k₂) γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in ≤-trans (bounded d₂ k₂ _ z₂) (≤-trans (0 , pair-cells a b _ _ u₂ γ)
         (combine s γ (bounded d₁ k₁ γ z₁) ≤-refl))
  bounded (inl d) = bounded d
  bounded (inr d) = bounded d
  bounded {τ = τ} (case {u₂ = u₂} {a = a} {b = b} s d d₁ d₂) (k , k₁ , k₂) γ z =
    let (z₀ , z₁) = m+n≡0→m≡0×n≡0 {allocs d γ} z
    in ≤-trans (branch (denote d γ) z₁) (combine s γ (bounded d k γ z₀) ≤-refl)
    where
    branch : (v : ⟦ sum a b ⟧) →
      ⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ)) v ≡ 0 →
      weight w τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v) ≤
        weight w (sum a b) v + weightEnv w _ u₂ γ
    branch (inl x) = bounded d₁ k₁ (x , γ)
    branch (inr y) = bounded d₂ k₂ (y , γ)
  bounded (letIn s d₁ d₂) (k₁ , k₂) γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in ≤-trans (bounded d₂ k₂ _ z₂) (combine s γ (bounded d₁ k₁ γ z₁) ≤-refl)
  bounded (alloc _) _ _ z = ⊥.rec (snotz z)
  bounded (free d) k γ z = ≤-trans ≤SumRight (bounded d k γ z)
  bounded (replace {τ = τ} s d₁ d₂) (p , k₁ , k₂) γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in ≤-trans (0 , swap-right (w τ) _ _)
         (combine s γ (≤-trans (≤-+k (shrink p)) (bounded d₁ k₁ γ z₁)) (bounded d₂ k₂ γ z₂))
  bounded (borrow {a = a} s d c) (_ , k , kc) γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d γ} z
    in ≤-trans (frame (w a) (boundedCmd c kc _ γ z₂)) (combine s γ (bounded d k γ z₁) ≤-refl)

  boundedCmd {a = a} (exchange d) k x γ z =
    ≤-trans (0 , +-comm _ (weight w a x)) (≤-k+ (bounded d k γ z))
  boundedCmd (ret d) k x γ z = ≤-k+ (bounded d k γ z)
  boundedCmd {a = a} (seq s c₁ c₂) (k₁ , k₂) x γ z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {costCmd 1 0 c₁ x γ} z
    in ≤-trans (boundedCmd c₂ k₂ _ _ z₂) (≤-trans (0 , +-assoc (weight w a _) _ _)
         (≤-trans (≤-+k (boundedCmd c₁ k₁ x γ z₁))
           (0 , sym (+-assoc (weight w a x) _ _) ∙
             cong (weight w a x +_) (sym (split-cells s γ)))))
  boundedCmd (onFst {a = a} {b = b} c) k (x , y) γ z =
    subst2 _≤_ (swap-right (weight w a _) _ _) (swap-right (weight w a x) _ _)
      (≤-+k {k = weight w b y} (boundedCmd c k x γ z))
  boundedCmd (onSnd {a = a} c) k (x , y) γ z = frame (weight w a x) (boundedCmd c k y γ z)
  boundedCmd (onOwn {a = a} c) k x γ z = frame (w a) (boundedCmd c k x γ z)
  boundedCmd (onSum c₁ _) (k₁ , _) (inl x) = boundedCmd c₁ k₁ x
  boundedCmd (onSum _ c₂) (_ , k₂) (inr y) = boundedCmd c₂ k₂ y

private
  -- 並び `ks` にある、種類が `k` の領域の数。
  count : Class → List Class → ℕ
  count k = total (tally k)

  -- 先頭の領域は、その種類の数に入る。
  counted : (k : Class) (ks : List Class) → 1 ≤ count k (k ∷ ks)
  counted k _ with k ≟ k
  ... | yes _ = suc-≤-suc zero-≤
  ... | no k≢k = ⊥.rec (k≢k refl)

  -- 並び `ks` から、種類が `k` の空いた領域を一つ探し、先頭に出す。残りの並びは `ks'` である。
  find : (k : Class) (ks : List Class) → 1 ≤ count k ks →
    Σ[ ks' ∈ List Class ] ((j : Class) → count j ks ≡ count j (k ∷ ks')) × Refit ks (k ∷ ks') 0
  find k [] p = ⊥.rec (¬-<-zero p)
  find k (i ∷ ks) p with i ≟ k
  ... | yes q = ks , (λ j → cong (λ i → count j (i ∷ ks)) q) ,
    subst (λ k → Refit (i ∷ ks) (k ∷ ks) 0) q (_ , code-var)
  ... | no _ =
    let (ks' , e , _ , m) = find k ks p
    in i ∷ ks' , (λ j → cong (tally j i +_) (e j) ∙ swap-left (tally j i) (tally j k) _) ,
       _ , second m ⨾ left-comm

  -- どの種類の領域も足りていれば、空いた領域の並びを、確保せずに変えられる。
  adjust : (ks ms : List Class) → ((k : Class) → count k ms ≤ count k ks) → Refit ks ms 0
  adjust ks [] _ = release ks
  adjust ks (m ∷ ms) enough =
    let (ks' , e , _ , c) = find m ks (≤-trans (counted m ms) (enough m))
        rest = λ k → ≤-k+-cancel {k = tally k m} (subst (_ ≤_) (e k) (enough k))
    in _ , c ⨾ second (adjust ks' ms rest .snd)

  -- どの形も、その形の値を持つ。
  shape-plug : (τ : Ty) (s : Shape τ) (ι : Pos τ s → N) → shape τ (plug τ s ι) ≡ s
  shape-plug u64 _ _ = refl
  shape-plug (prod a b) (s , t) ι = cong₂ _,_ (shape-plug a s _) (shape-plug b t _)
  shape-plug (sum a b) (inl s) ι = cong inl (shape-plug a s ι)
  shape-plug (sum a b) (inr t) ι = cong inr (shape-plug b t ι)
  shape-plug (own a) s ι = shape-plug a s ι

-- 領域の種類を保つ導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
ClassInPlace : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
ClassInPlace σ τ f =
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ] EveryReplace B SameClass d ×
    ((v : ⟦ σ ⟧) → (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ 0))

-- 領域の種類を保ち、確保しない項が計算する関数は、形ごとに一様で、どの種類の領域の数も増やさない。
class-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → ClassInPlace σ τ f →
  Uniform σ τ f × ((k : Class) (v : ⟦ σ ⟧) → cellsOf k τ (f v) ≤ cellsOf k σ v)
class-in-place {σ = σ} {τ = τ} (_ , d , kept , spec) =
  subst (Uniform σ τ) (funExt λ v → spec v .fst) (denote-uniform d) , λ k v →
    subst2 (λ x n → cellsOf k τ x ≤ n) (spec v .fst) (+-zero _)
      (bounded (λ p → 0 , cong (tally k) (sym p)) d kept (v , tt) (spec v .snd))

-- 逆に、そのような関数には、それを計算する、領域の種類を保ち、確保しない項がある。
class-in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  ((k : Class) (v : ⟦ σ ⟧) → cellsOf k τ (f v) ≤ cellsOf k σ v) → ClassInPlace σ τ f
class-in-place⁻ {σ = σ} {τ = τ} u le =
  let m = assemble u λ s → adjust (owned σ s) _ (enough s) in
  m .term , m .typed [] , m .kept [] , λ v → m .sound [] v tt , m .priced [] v tt
  where
  enough : (s : Shape σ) (k : Class) → count k (owned τ (shape τ (u .fst s))) ≤ count k (owned σ s)
  enough s k =
    subst (λ s → count k (owned τ (shape τ (u .fst s))) ≤ count k (owned σ s)) (shape-plug σ s _)
      (subst2 _≤_ (sym (output-total (tally k) σ τ u v)) (sym (owned-total (tally k) σ v)) (le k v))
    where
    v = plug σ s λ _ → fromℕ 0
