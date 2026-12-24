-- 予想 5 (`DependentRewrite` の `NaiveRewrite`) の反例
--
-- 依存する対 `⌜ sum u64 u64 ⌝ ▸ MaybeBoxed` のある場所で、タグ (添字) を `inr 0` から `inl 0` に書き換える。
-- 手続きは `exchange (inl (lit 0))` で、依存する型付けで型が付く。
-- 書き換えたあと、第二成分には機械整数 `0` が残る。
-- 新しいタグ `inl 0` で決まる型 `MaybeBoxed (inl 0)` は `⌜ own u64 ⌝` で、その値の表現はアドレスだけである。
-- だから、どの `y'` についても、場所は対 `(inl 0 , y')` を表さない。
--
-- 割り当て器 `L` は何でもよい。場所のアドレスは、`L` がはじめに確保するアドレス `pick start` にとる。
module SankhataTheory.Cx5Tag where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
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

-- 添字の型。ライブラリの例 `UnboxTyped` と同じ、足場の和の型の意味である。
Tag : Sem
Tag = ⌜ sum u64 u64 ⌝

z : Word64
z = fromℕ 0

-- タグを `inl 0` に書き換え、古いタグを返す手続き。`DependentBorrow` の `resetTag` と同じ項である。
setInl : Cmd
setInl = exchange (inl (lit z))

-- 意味としての和 `⌜ u64 ⌝ ⊕ ⌜ u64 ⌝` の表現は、足場の和の型の表現でもある。
toTag : ∀ {x w} → (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) .Rep x w ⊢ Tag .Rep x w
toTag (inl r) = inl r
toTag (inr r) = inr r

-- `setInl` の型付け。借りたときのタグは `inr 0`、返したときのタグは `inl 0` で、場所の型はどちらも `Tag` である。
-- 結果は、古いタグ `inr 0` である。
setInl-typed : HasCmdD ◇ [] (λ _ → Tag ∋ inr z) setInl (λ _ → Tag ∋ inl z) (λ _ → Tag ∋ inr z)
setInl-typed =
  exchange (sub (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit nil)) (λ _ → toTag))

-- はじめに場所にある値。タグは `inr 0`、第二成分は機械整数 `0` である。
w₀ : Val
w₀ = pair (inr (int z)) (int z)

-- 書き換えたあとに場所にある値。タグは `inl 0` で、第二成分は機械整数 `0` のままである。
w₁ : Val
w₁ = pair (inl (int z)) (int z)

-- 第二成分がアドレスである対。
AddrSnd : Maybe Val → Type
AddrSnd (just (pair _ (addr _))) = Unit
AddrSnd _ = ⊥

-- `bump` での実行。アドレス `0` の領域に `w₀` があるメモリから始めると、
-- エラーなく止まり、古いタグ `inr 0` を返し、領域の中身は `w₁` になる。確保はしない。
module _ where

  open import SankhataTheory.Machine word64 bump

  _ : runCmd (onFst setInl) (0 , []) [] (mem (single 0 w₀) 1) ≡
    ok (inr (int z)) (mem (insert (single 0 w₀) 0 w₁) 1)
  _ = refl

  _ : insert (single 0 w₀) 0 w₁ 0 ≡ just w₁
  _ = refl

  -- 書き換えたあとの場所を、対 `(inl 0 , y')` のある場所として使う手続きを続けると、機械は止まる。
  -- 第二成分を取り出して解放しようとすると、取り出した値は機械整数 `0` で、アドレスではない。
  _ : runCmd (seq (onFst setInl) (seq (onSnd (exchange (lit z))) (ret (free (var 0))))) (0 , []) []
        (mem (single 0 w₀) 1) ≡ error stuck
  _ = refl

module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  -- 場所のアドレス。
  p : Addr
  p = pick start

  -- はじめのヒープの断片。アドレス `p` の領域だけを持ち、中身は `w₀` である。
  h₀ : Heap Val
  h₀ = (single p w₀ ∪ (∅ ∪ ∅)) ∪ ∅

  -- はじめのヒープは、事前条件を満たす。場所は、対 `(inr 0 , 0)` を表す。
  pre₀ : (At p (λ w → w) (Tag ▸ MaybeBoxed) (inr z , z) ∗ REnvD ◇ [] tt []) h₀
  pre₀ = sep (disjoint-empty-right _)
    (w₀ , sep (disjoint-empty-right _) pts (pair (sep (disjoint-empty-left _) (inr (u64 ε)) (u64 ε))))
    ε

  -- 割り当て器の状態 `taken start` は、はじめのヒープに合っている。
  valid₀ : Valid (h₀ ∪ ∅) (taken start)
  valid₀ = subst (λ H → Valid H (taken start))
    (sym (union-empty h₀ ∙ union-empty (single p w₀ ∪ ∅))) (taken-valid w₀ start-valid)

  at-p : (h₀ ∪ ∅) p ≡ just w₀
  at-p = subset-union-left h₀ ∅ p w₀ (subset-union-left (single p w₀ ∪ (∅ ∪ ∅)) ∅ p w₀
    (subset-union-left (single p w₀) (∅ ∪ ∅) p w₀ (single-same p w₀)))

  -- 機械の実行。アドレス `p` の領域に `w₀` があれば、`onFst setInl` は、エラーなく止まり、
  -- 古いタグ `inr 0` を返し、領域の中身を `w₁` にする。割り当て器の状態は変わらない。
  step : (H : Heap Val) (s : State) → H p ≡ just w₀ →
    runCmd (onFst setInl) (p , []) [] (mem H s) ≡ ok (inr (int z)) (mem (insert H p w₁) s)
  step H s e = cong (Maybe.rec _ _) e

  -- 事後条件は、中身が `w₁` の領域では成り立たない。
  -- 対 `(inl 0 , y')` の第二成分は `⌜ own u64 ⌝` の値で、機械の値はアドレスでなければならない。
  no-post : ∀ {y' r h'} →
    (At p (λ w → w) (Tag ▸ MaybeBoxed) (inl z , y') ∗ rep (Tag ∋ inr z) r) h' →
    h' p ≡ just w₁ → ⊥
  no-post (sep {h₂ = hQ} _
      (_ , sep _ pts (pair {w₁ = u₁} (sep {h₁ = hA} {h₂ = hB} _ _ (own {p = q} _)))) _) e =
    subst AddrSnd
      (sym (subset-union-left (single p (pair u₁ (addr q)) ∪ (hA ∪ hB)) hQ p (pair u₁ (addr q))
        (subset-union-left (single p (pair u₁ (addr q))) (hA ∪ hB) p (pair u₁ (addr q))
          (single-same p (pair u₁ (addr q))))) ∙ e)
      tt

  -- どの割り当て器でも、`NaiveRewrite` は成り立たない。
  naive-rewrite-false : ¬ NaiveRewrite L
  naive-rewrite-false N =
    let (y' , T) = N {Γ = ◇} {u = []} {c = setInl} {o = []} {A = λ _ → Tag} {B = λ _ → MaybeBoxed}
          {v = λ _ → inr z , z} {x₁ = λ _ → inl z} {Q = λ _ → Tag ∋ inr z}
          setInl-typed tt [] p (λ w → w) (hole λ _ → refl)
        (r , h' , s' , e , _ , _ , q , _) =
          T .spec h₀ ∅ (taken start) pre₀ (disjoint-empty-right h₀) valid₀
        e' = sym e ∙ step (h₀ ∪ ∅) (taken start) at-p
    in no-post {y' = y'} q
         (sym (orElse-nothing (h' p)) ∙ (λ i → heap (ok-inj-mem e' i) p) ∙ insert-same (h₀ ∪ ∅) p w₁)

  -- `y'` を事後条件の中で選んでよいことにしても、成り立たない。
  -- 反例は、純粋な値 `y'` の選び方によらない。
  naive-rewrite-inside-false :
    ¬ CountedTriple 0 (At p (λ w → w) (Tag ▸ MaybeBoxed) (inr z , z) ∗ REnvD ◇ [] tt [])
        (runCmd (onFst setInl) (p , []) [])
        (λ r → ex λ y' → At p (λ w → w) (Tag ▸ MaybeBoxed) (inl z , y') ∗ rep (Tag ∋ inr z) r)
  naive-rewrite-inside-false T =
    let (r , h' , s' , e , _ , _ , (y' , q) , _) =
          T .spec h₀ ∅ (taken start) pre₀ (disjoint-empty-right h₀) valid₀
        e' = sym e ∙ step (h₀ ∪ ∅) (taken start) at-p
    in no-post {y' = y'} q
         (sym (orElse-nothing (h' p)) ∙ (λ i → heap (ok-inj-mem e' i) p) ∙ insert-same (h₀ ∪ ∅) p w₁)

-- とくに、`bump` で成り立たない。
_ : ¬ NaiveRewrite bump
_ = naive-rewrite-false bump
