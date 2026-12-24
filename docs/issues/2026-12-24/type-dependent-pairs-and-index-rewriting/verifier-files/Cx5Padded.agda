-- 予想 5 (`DependentRewrite` の `NaiveRewrite`) の、`y'` の位置についての確かめ
--
-- `NaiveRewrite` は、`y'` を三つ組の外で選ぶ。だから、`y'` は機械の状態によれない。
-- `DependentBorrow` の `Padded` は、弱い意味で添字を貸せる族である (`Padded-weakly-lendable`)。
-- その `Padded` でも、タグを `inl 0` から `inr 0` に書き換える手続きで、`NaiveRewrite` は成り立たない
-- (`naive-rewrite-false`)。残る機械整数 `n` が表す値は `n` で、はじめの純粋な値 `tt` からは決まらない。
-- 同じ手続きと同じ事前条件で、`y'` を事後条件の中で選んでよいことにすれば、三つ組は成り立つ (`inside`)。
--
-- 割り当て器 `L` は何でもよい。
module SankhataTheory.Cx5Padded where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just)
open import Cubical.Data.Nat using (znots)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (HasCmd; nil; lit; inr; exchange)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; Padded; rewrite-index)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite
open import SankhataTheory.Cx5Tag using (Tag; z; toTag)

-- タグを `inr 0` に書き換え、古いタグを返す手続き。
setInr : Cmd
setInr = exchange (inr (lit z))

-- 借りたときのタグは `inl 0`、返したときのタグは `inr 0` で、場所の型はどちらも `Tag` である。
setInr-typed : HasCmdD ◇ [] (λ _ → Tag ∋ inl z) setInr (λ _ → Tag ∋ inr z) (λ _ → Tag ∋ inl z)
setInr-typed =
  exchange (sub (inr {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit nil)) (λ _ → toTag))

-- 足場の型付け。
setInr-scaffold : HasCmd [] [] (sum u64 u64) setInr (sum u64 u64)
setInr-scaffold = exchange (inr (lit nil))

-- はじめに場所にある値。タグは `inl 0`、第二成分は機械整数 `n` である。
-- どの `n` でも、対 `(inl 0 , tt)` を表す。
w₀ : Word64 → Val
w₀ n = pair (inl (int z)) (int n)

-- 書き換えたあとに場所にある値。
w₁ : Word64 → Val
w₁ n = pair (inr (int z)) (int n)

-- 対の第二成分の機械整数。
sndInt : Word64 → Maybe Val → Word64
sndInt _ (just (pair _ (int n))) = n
sndInt d _ = d

module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  p : Addr
  p = pick start

  h₀ : Word64 → Heap Val
  h₀ n = (single p (w₀ n) ∪ (∅ ∪ ∅)) ∪ ∅

  -- どの `n` でも、はじめのヒープは、同じ事前条件を満たす。
  pre₀ : ∀ n → (At p (λ w → w) (Tag ▸ Padded) (inl z , tt) ∗ REnvD ◇ [] tt []) (h₀ n)
  pre₀ n = sep (disjoint-empty-right _)
    (w₀ n , sep (disjoint-empty-right _) pts
      (pair (sep (disjoint-empty-left _) (inl (u64 ε)) (n , u64 ε))))
    ε

  valid₀ : ∀ n → Valid (h₀ n ∪ ∅) (taken start)
  valid₀ n = subst (λ H → Valid H (taken start))
    (sym (union-empty (h₀ n) ∙ union-empty (single p (w₀ n) ∪ ∅))) (taken-valid (w₀ n) start-valid)

  at-p : ∀ n → (h₀ n ∪ ∅) p ≡ just (w₀ n)
  at-p n = subset-union-left (h₀ n) ∅ p (w₀ n)
    (subset-union-left (single p (w₀ n) ∪ (∅ ∪ ∅)) ∅ p (w₀ n)
      (subset-union-left (single p (w₀ n)) (∅ ∪ ∅) p (w₀ n) (single-same p (w₀ n))))

  step : ∀ n (H : Heap Val) (s : State) → H p ≡ just (w₀ n) →
    runCmd (onFst setInr) (p , []) [] (mem H s) ≡ ok (inl (int z)) (mem (insert H p (w₁ n)) s)
  step n H s e = cong (Maybe.rec _ _) e

  -- 事後条件が成り立てば、`y'` は、残った機械整数に等しい。
  post-val : ∀ {n y' r h'} →
    (At p (λ w → w) (Tag ▸ Padded) (inr z , y') ∗ rep (Tag ∋ inl z) r) h' →
    h' p ≡ just (w₁ n) → y' ≡ n
  post-val {y' = y'} (sep {h₂ = hQ} _
      (_ , sep _ pts (pair {w₁ = u₁} (sep {h₁ = hA} {h₂ = hB} _ _ (u64 _)))) _) e =
    cong (sndInt y')
      (sym (subset-union-left (single p (pair u₁ (int y')) ∪ (hA ∪ hB)) hQ p (pair u₁ (int y'))
        (subset-union-left (single p (pair u₁ (int y'))) (hA ∪ hB) p (pair u₁ (int y'))
          (single-same p (pair u₁ (int y'))))) ∙ e)

  -- 三つ組が成り立てば、`y'` は、どの `n` にも等しい。
  forced : ∀ {k y'} →
    CountedTriple k (At p (λ w → w) (Tag ▸ Padded) (inl z , tt) ∗ REnvD ◇ [] tt [])
      (runCmd (onFst setInr) (p , []) [])
      (λ r → At p (λ w → w) (Tag ▸ Padded) (inr z , y') ∗ rep (Tag ∋ inl z) r) →
    ∀ n → y' ≡ n
  forced T n =
    let (r , h' , s' , e , _ , _ , q , _) =
          T .spec (h₀ n) ∅ (taken start) (pre₀ n) (disjoint-empty-right (h₀ n)) (valid₀ n)
        e' = sym e ∙ step n (h₀ n ∪ ∅) (taken start) (at-p n)
    in post-val q
         (sym (orElse-nothing (h' p)) ∙ (λ i → heap (ok-inj-mem e' i) p) ∙
           insert-same (h₀ n ∪ ∅) p (w₁ n))

  -- 弱い意味で添字を貸せる族 `Padded` でも、`NaiveRewrite` は成り立たない。
  naive-rewrite-false : ¬ NaiveRewrite L
  naive-rewrite-false N =
    let (y' , T) = N {Γ = ◇} {u = []} {c = setInr} {o = []} {A = λ _ → Tag} {B = λ _ → Padded}
          {v = λ _ → inl z , tt} {x₁ = λ _ → inr z} {Q = λ _ → Tag ∋ inl z}
          setInr-typed tt [] p (λ w → w) (hole λ _ → refl)
    in znots (cong toℕ (sym (forced T (fromℕ 0)) ∙ forced T (fromℕ 1)))

  -- `y'` を事後条件の中で選んでよいことにすれば、同じ手続きと同じ事前条件で、三つ組は成り立つ。
  inside : CountedTriple 0 (At p (λ w → w) (Tag ▸ Padded) (inl z , tt) ∗ REnvD ◇ [] tt [])
    (runCmd (onFst setInr) (p , []) [])
    (λ r → ex λ y' → At p (λ w → w) (Tag ▸ Padded) (inr z , y') ∗ rep (Tag ∋ inl z) r)
  inside = triple-conseq (sep-mono weaken (λ e → e))
    (rewrite-index L {o = []} {B = λ x → Some (Padded x)} setInr-scaffold (inl z) tt [] {y = tt} {y' = tt}
      (λ (_ , r) → r) p (λ w → w) (hole λ _ → refl))
    (λ _ → strengthen)
    where
    weaken : At p (λ w → w) (Tag ▸ Padded) (inl z , tt) ⊢
      At p (λ w → w) (Tag ▸ λ x → Some (Padded x)) (inl z , tt)
    weaken (w , t) =
      w , sep-mono (λ q → q) (λ { (pair t') → pair (sep-mono (λ q → q) (λ r → tt , r) t') }) t
    strengthen : ∀ {r} →
      At p (λ w → w) (Tag ▸ λ x → Some (Padded x)) (inr z , tt) ∗ R (sum u64 u64) (inl z) r ⊢
      ex λ y' → At p (λ w → w) (Tag ▸ Padded) (inr z , y') ∗ rep (Tag ∋ inl z) r
    strengthen (sep d (w , sep d' pts (pair (sep d'' rA (y' , rB)))) rQ) =
      y' , sep d (w , sep d' pts (pair (sep d'' rA rB))) rQ
