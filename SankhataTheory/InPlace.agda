-- 確保しない項が計算する関数の特徴づけ
--
-- 純粋な関数 `f` を計算し、一度も確保しない項があるのは、
-- `f` が形ごとに一様で、どの入力でも領域の数を増やさないとき、そのときに限る。
-- 割り当て器 `L` は何でもよい。左の条件は機械についての文で、右の条件は純粋な関数だけについての文である。
-- 導出とその純粋な意味について、確保の回数が `0` であると示せば、左の条件が従う (`typed-in-place`)。
--
-- 形ごとに一様な関数 `σ → τ` のすべてが確保なしに計算できるかどうかは、型 `σ` と `τ` だけで決まる
-- (`all-in-place`、`all-in-place⁻`)。
open import SankhataTheory.Allocator

module SankhataTheory.InPlace (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat.Order using (_≤_; n∸m≡0)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Class using (TypedInPlace)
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
  e : Tm

-- 純粋な関数 `f` を計算し、どの入力でも確保しない項がある。項に型が付くことは求めない。
InPlace : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
InPlace σ τ f = Σ[ e ∈ Tm ]
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple 0 (R σ v w) (run e (w ∷ [])) (R τ (f v)))

in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → InPlace σ τ f →
  Uniform σ τ f × ((v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v)
in-place (e , t) = computes-uniform {e = e} (λ v w → forget (t v w)) , in-place-cells e t

-- 導出が、入力 `v` に対して `y` を返し、確保しないとする。
-- その項を機械で動かしても、確保せずに、`v` の表現から `y` の表現を作る。
typed-triple : {y : ⟦ τ ⟧} (d : HasType (σ ∷ []) (true ∷ []) e τ) (v : ⟦ σ ⟧) (w : Val) →
  (denote d (v , tt) ≡ y) × (allocs d (v , tt) ≡ 0) →
  CountedTriple 0 (R σ v w) (run e (w ∷ [])) (R τ y)
typed-triple {τ} {σ} {e} d v w (p , q) =
  subst2 (λ k x → CountedTriple k (R σ v w) (run e (w ∷ [])) (R τ x)) q p
    (triple-conseq sep-emp⁻ (fundamental d (v , tt) (w ∷ [])) (λ _ r → r))

-- どの入力でも確保せずに純粋な関数 `f` を計算する導出の項は、機械の上でも、確保せずに `f` を計算する。
typed-in-place : {B : Type} {P : Ty → Ty → Type} {f : ⟦ σ ⟧ → ⟦ τ ⟧} (p : TypedInPlace B P σ τ f)
  (v : ⟦ σ ⟧) (w : Val) → CountedTriple 0 (R σ v w) (run (p .fst) (w ∷ [])) (R τ (f v))
typed-in-place (_ , d , _ , spec) v w = typed-triple d v w (spec v)

-- `uniform-optimal` の項は、出力の領域の数が入力を超えない入力では、確保しない。
optimal-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} (u : Uniform σ τ f) (v : ⟦ σ ⟧) (w : Val) →
  cells τ (f v) ≤ cells σ v →
  CountedTriple 0 (R σ v w) (run (uniform-optimal {σ} {τ} {f} u .fst) (w ∷ [])) (R τ (f v))
optimal-in-place {σ} {τ} {f} u v w le =
  let (_ , d , spec) = uniform-optimal {σ} {τ} {f} u
  in typed-triple d v w (spec v .fst , spec v .snd ∙ n∸m≡0 _ _ le)

in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f → ((v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v) →
  InPlace σ τ f
in-place⁻ {σ} {τ} {f} u le =
  uniform-optimal {σ} {τ} {f} u .fst , λ v w → optimal-in-place {σ} {τ} {f} u v w (le v)

-- 型の付かない項を許しても、確保なしに計算できる関数は増えない。
in-place-typed : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → InPlace σ τ f →
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ]
    ((v : ⟦ σ ⟧) → (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ 0))
in-place-typed p =
  let (u , le) = in-place p
      (e , d , spec) = uniform-optimal u
  in e , d , λ v → spec v .fst , spec v .snd ∙ n∸m≡0 _ _ (le v)

-- 定数関数は、形ごとに一様である。
const-uniform : (y : ⟦ τ ⟧) → Uniform σ τ (λ _ → y)
const-uniform {τ} {σ} y = (λ _ → mapPure τ lit y) , λ v → sym (go τ y v)
  where
  go : ∀ τ (y : ⟦ τ ⟧) (v : ⟦ σ ⟧) → mapPure τ (value (ints σ v)) (mapPure τ lit y) ≡ y
  go u64 _ _ = refl
  go (prod a b) (x , y) v = cong₂ _,_ (go a x v) (go b y v)
  go (sum a b) (inl x) v = cong inl (go a x v)
  go (sum a b) (inr y) v = cong inr (go b y v)
  go (own a) x v = go a x v

-- 形ごとに一様な関数 `σ → τ` のすべてが確保なしに計算できるのは、`τ` のどの値の領域の数も、
-- `σ` のどの値の領域の数を超えないとき、そのときに限る。
all-in-place : ((f : ⟦ σ ⟧ → ⟦ τ ⟧) → Uniform σ τ f → InPlace σ τ f) →
  (v : ⟦ σ ⟧) (y : ⟦ τ ⟧) → cells τ y ≤ cells σ v
all-in-place {σ} {τ} H v y = in-place (H (λ _ → y) (const-uniform {τ} {σ} y)) .snd v

all-in-place⁻ : ((v : ⟦ σ ⟧) (y : ⟦ τ ⟧) → cells τ y ≤ cells σ v) →
  (f : ⟦ σ ⟧ → ⟦ τ ⟧) → Uniform σ τ f → InPlace σ τ f
all-in-place⁻ {σ} {τ} H f u = in-place⁻ {σ} {τ} u λ v → H v (f v)
