-- 予想 5 (`DependentRewrite` の `NaiveRewrite`) の反例、その二
--
-- 長さを隣に持つ配列 `⌜ u64 ⌝ ▸ λ n → Vec ⌜ u64 ⌝ (toℕ n)` のある場所で、長さ (添字) を `0` から `1` に書き換える。
-- 手続きは `exchange (lit 1)` で、型付けは、規則 `exchange` と `lit` だけでできる。
-- 読み替えの規則 (`sub`、`pre`、`post`) も、和も、領域も使わない。
-- 書き換えたあと、第二成分には、空の配列を埋めていた機械整数が残る。
-- 長さ `1` の配列の表現は機械の対なので、どの `y'` についても、場所は対 `(1 , y')` を表さない。
--
-- 割り当て器 `L` は何でもよい。
module SankhataTheory.Cx5Array where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite

z one : Word64
z = fromℕ 0
one = fromℕ 1

-- 長さの型と、長さで決まる配列の型。合わせると、`Dependent` の `Array ⌜ u64 ⌝` である。
Len : Sem
Len = ⌜ u64 ⌝

Arr : Word64 → Sem
Arr n = Vec ⌜ u64 ⌝ (toℕ n)

_ : (Len ▸ Arr) ≡ Array ⌜ u64 ⌝
_ = refl

-- 長さを `1` に書き換え、古い長さを返す手続き。
setLen : Cmd
setLen = exchange (lit one)

-- 借りたときの長さは `0`、返したときの長さは `1` で、場所の型はどちらも `Len` である。
setLen-typed : HasCmdD ◇ [] (λ _ → Len ∋ z) setLen (λ _ → Len ∋ one) (λ _ → Len ∋ z)
setLen-typed = exchange (lit nil)

-- はじめに場所にある値。長さ `0` と、空の配列を埋める機械整数 `0` である。
w₀ : Val
w₀ = pair (int z) (int z)

-- 書き換えたあとに場所にある値。長さは `1` で、第二成分は機械整数 `0` のままである。
w₁ : Val
w₁ = pair (int one) (int z)

-- 第二成分が対である対。
PairSnd : Maybe Val → Type
PairSnd (just (pair _ (pair _ _))) = Unit
PairSnd _ = ⊥

-- `bump` での実行。
module _ where

  open import SankhataTheory.Machine word64 bump

  _ : runCmd (onFst setLen) (0 , []) [] (mem (single 0 w₀) 1) ≡
    ok (int z) (mem (insert (single 0 w₀) 0 w₁) 1)
  _ = refl

module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  p : Addr
  p = pick start

  h₀ : Heap Val
  h₀ = (single p w₀ ∪ (∅ ∪ ∅)) ∪ ∅

  -- はじめのヒープは、事前条件を満たす。場所は、長さ `0` の配列を表す。
  pre₀ : (At p (λ w → w) (Len ▸ Arr) (z , tt) ∗ REnvD ◇ [] tt []) h₀
  pre₀ = sep (disjoint-empty-right _)
    (w₀ , sep (disjoint-empty-right _) pts (pair (sep (disjoint-empty-left _) (u64 ε) (z , u64 ε))))
    ε

  valid₀ : Valid (h₀ ∪ ∅) (taken start)
  valid₀ = subst (λ H → Valid H (taken start))
    (sym (union-empty h₀ ∙ union-empty (single p w₀ ∪ ∅))) (taken-valid w₀ start-valid)

  at-p : (h₀ ∪ ∅) p ≡ just w₀
  at-p = subset-union-left h₀ ∅ p w₀ (subset-union-left (single p w₀ ∪ (∅ ∪ ∅)) ∅ p w₀
    (subset-union-left (single p w₀) (∅ ∪ ∅) p w₀ (single-same p w₀)))

  step : (H : Heap Val) (s : State) → H p ≡ just w₀ →
    runCmd (onFst setLen) (p , []) [] (mem H s) ≡ ok (int z) (mem (insert H p w₁) s)
  step H s e = cong (Maybe.rec _ _) e

  -- 長さ `1` の配列の機械の値は、対でなければならない。
  no-post : ∀ {y' r h'} →
    (At p (λ w → w) (Len ▸ Arr) (one , y') ∗ rep (Len ∋ z) r) h' → h' p ≡ just w₁ → ⊥
  no-post (sep {h₂ = hQ} _
      (_ , sep _ pts (pair {w₁ = u₁} (sep {h₁ = hA} {h₂ = hB} _ _ (pair {w₁ = u₂} {w₂ = u₃} _)))) _) e =
    subst PairSnd
      (sym (subset-union-left (single p (pair u₁ (pair u₂ u₃)) ∪ (hA ∪ hB)) hQ p (pair u₁ (pair u₂ u₃))
        (subset-union-left (single p (pair u₁ (pair u₂ u₃))) (hA ∪ hB) p (pair u₁ (pair u₂ u₃))
          (single-same p (pair u₁ (pair u₂ u₃))))) ∙ e)
      tt

  -- どの割り当て器でも、`NaiveRewrite` は成り立たない。
  naive-rewrite-false : ¬ NaiveRewrite L
  naive-rewrite-false N =
    let (y' , T) = N {Γ = ◇} {u = []} {c = setLen} {o = []} {A = λ _ → Len} {B = λ _ → Arr}
          {v = λ _ → z , tt} {x₁ = λ _ → one} {Q = λ _ → Len ∋ z}
          setLen-typed tt [] p (λ w → w) (hole λ _ → refl)
        (r , h' , s' , e , _ , _ , q , _) =
          T .spec h₀ ∅ (taken start) pre₀ (disjoint-empty-right h₀) valid₀
        e' = sym e ∙ step (h₀ ∪ ∅) (taken start) at-p
    in no-post {y' = y'} q
         (sym (orElse-nothing (h' p)) ∙ (λ i → heap (ok-inj-mem e' i) p) ∙ insert-same (h₀ ∪ ∅) p w₁)

  -- `y'` を事後条件の中で選んでよいことにしても、成り立たない。
  naive-rewrite-inside-false :
    ¬ CountedTriple 0 (At p (λ w → w) (Len ▸ Arr) (z , tt) ∗ REnvD ◇ [] tt [])
        (runCmd (onFst setLen) (p , []) [])
        (λ r → ex λ y' → At p (λ w → w) (Len ▸ Arr) (one , y') ∗ rep (Len ∋ z) r)
  naive-rewrite-inside-false T =
    let (r , h' , s' , e , _ , _ , (y' , q) , _) =
          T .spec h₀ ∅ (taken start) pre₀ (disjoint-empty-right h₀) valid₀
        e' = sym e ∙ step (h₀ ∪ ∅) (taken start) at-p
    in no-post {y' = y'} q
         (sym (orElse-nothing (h' p)) ∙ (λ i → heap (ok-inj-mem e' i) p) ∙ insert-same (h₀ ∪ ∅) p w₁)
