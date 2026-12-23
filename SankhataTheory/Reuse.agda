-- アドレスの再利用
--
-- 解放したアドレスを使い直す割り当て器を二つ定義する。
-- `bump` の機械で言えたことのうち、何が残り、何が壊れるかを示す。
-- `lifo` は、解放したアドレスがあれば、最後に解放したものを必ず使う。
-- `alternate` は、解放したアドレスを使う確保と、使わない確保とを、交互に行う。
--
-- 適合性は割り当て器によらないので、型の付いた項は、どちらの機械でも純粋な意味のとおりに動く。
-- 型の付かない項と、アドレスの付け替えについての不変性では、違いが出る。
--
-- - 解放したアドレスを使う項 `useAfterFree` は、`bump` の機械ではエラーで止まる。
--   `lifo` の機械では、エラーにならずに終わる (`run-useAfterFree-lifo`)。
-- - `lifo` は、アドレスの付け替えについて不変である (`lifo-renamable`)。
--   だから `lifo` の機械でも、降下が成り立つ (`Descent.descent`、`Descent.run-descent`)。
--   `σ` の表現を `τ` の表現に移す項は、型が付かなくても、純粋な関数を計算する。
-- - `alternate` は、不変でない (`alternate-not-renamable`)。
--   型の付いた項でも、付け替えを広げるだけでは、結果を結べない (`freeThenAlloc-not-invariant`)。
--   型の付かない項には、純粋な関数を計算しないものがある (`not-run-descent`)。
--
-- だから、降下を壊すのは、再利用そのものではない。
-- `alternate` では、解放の直後に二回続けて確保すると、最後に解放したアドレスが、
-- そのどちらかで必ず使い直される。
-- どちらになるかは、計算から見えない状態で決まる。
-- だから、解放した領域に書く項がエラーにならず、どの領域に書いたのかだけが、状態によって変わる。
module SankhataTheory.Reuse where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; znots; snotz; injSuc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; ≤-sucℕ; <→≢)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator
open import SankhataTheory.Examples using (useAfterFree)
open import SankhataTheory.Renaming
import SankhataTheory.Machine word64 bump as Bump
import SankhataTheory.Adequacy bump as BumpAdequacy

private variable
  A : Type
  h : Heap A
  n : Addr

-- 割り当て器

-- 並び `xs` に `x` が現れる。
_∈_ : Addr → List Addr → Type
x ∈ [] = ⊥
x ∈ (y ∷ ys) = (x ≡ y) ⊎ (x ∈ ys)

-- 並びの中のアドレスは、互いに異なる。
Distinct : List Addr → Type
Distinct [] = Unit
Distinct (x ∷ xs) = (¬ (x ∈ xs)) × Distinct xs

-- `n` 以上のアドレスには領域がない。
-- `xs` のアドレスは、`n` より小さく、領域を持たず、互いに異なる。
Unused : Heap A → Addr → List Addr → Type
Unused h n xs = Fresh h n × (∀ x → x ∈ xs → (x < n) × (h x ≡ nothing)) × Distinct xs

-- 解放したアドレスを覚えておく割り当て器の状態。
record FreeList : Type where
  constructor freeList
  field
    -- まだ一度も使っていないアドレスのうち、最も小さいもの。
    fresh : Addr
    -- 解放したあと、まだ使い直していないアドレス。最後に解放したものが先頭にある。
    freed : List Addr
    -- これまでに確保した回数。
    total : ℕ

open FreeList

-- 次に確保するアドレスと、確保したあとの状態。
-- `renew` が `true` なら、解放したアドレスがあっても、まだ一度も使っていないアドレスを使う。
choose : (renew : Bool) → FreeList → Addr × FreeList
choose true (freeList n xs k) = n , freeList (suc n) xs (suc k)
choose false (freeList n [] k) = n , freeList (suc n) [] (suc k)
choose false (freeList n (x ∷ xs) k) = x , freeList n xs (suc k)

private
  -- まだ一度も使っていないアドレスに確保する。
  use-fresh : (xs : List Addr) → Unused h n xs →
    (h n ≡ nothing) × (∀ w → Unused (single n w ∪ h) (suc n) xs)
  use-fresh _ (hf , hx , ds) =
    hf _ ≤-refl , λ w → Allocator.taken-valid bump w hf ,
      (λ x m → let (lt , e) = hx x m in
        ≤-suc lt , cong₂ orElse (single-diff w λ p → <→≢ lt (sym p)) e) ,
      ds

  -- 解放したアドレスに確保する。
  use-freed : (x : Addr) (xs : List Addr) → Unused h n (x ∷ xs) →
    (h x ≡ nothing) × (∀ w → Unused (single x w ∪ h) n xs)
  use-freed x xs (hf , hx , x∉xs , ds) =
    let (lt , e) = hx x (inl refl) in
    e , λ w → fresh-union (fresh-single lt) hf ,
      (λ y m → let (lt , e) = hx y (inr m) in
        lt , cong₂ orElse (single-diff w λ p → x∉xs (subst (_∈ xs) (sym p) m)) e) ,
      ds

  choose-valid : (renew : Bool) (s : FreeList) → Unused h (s .fresh) (s .freed) →
    let (a , s') = choose renew s in
    (h a ≡ nothing) × (∀ w → Unused (single a w ∪ h) (s' .fresh) (s' .freed))
  choose-valid true (freeList _ xs _) = use-fresh xs
  choose-valid false (freeList _ [] _) = use-fresh []
  choose-valid false (freeList _ (x ∷ xs) _) = use-freed x xs

  choose-total : (renew : Bool) (s : FreeList) → choose renew s .snd .total ≡ suc (s .total)
  choose-total true _ = refl
  choose-total false (freeList _ [] _) = refl
  choose-total false (freeList _ (_ ∷ _) _) = refl

  -- 領域を解放して、そのアドレスを並びに加える。
  add-freed : (a : Addr) (w : A) (xs : List Addr) → Disjoint (single a w) h →
    Unused (single a w ∪ h) n xs → Unused h n (a ∷ xs)
  add-freed {h = h} {n = n} a w xs d (hf , hx , ds) =
    hf₁₂ .snd , below , (λ m → ¬just≡nothing (sym (single-same a w) ∙ absent a m .fst)) , ds
    where
    hf₁₂ = fresh-union-inv {h₁ = single a w} hf
    absent : ∀ x → x ∈ xs → (single a w x ≡ nothing) × (h x ≡ nothing)
    absent x m = orElse≡nothing (single a w x) (h x) (hx x m .snd)
    below : ∀ x → x ∈ (a ∷ xs) → (x < n) × (h x ≡ nothing)
    below x (inl e) = subst (λ x → (x < n) × (h x ≡ nothing)) (sym e)
      (fresh-single-inv {a = a} {w = w} (hf₁₂ .fst) , disjoint-single-left-inv {a = a} {w = w} d)
    below x (inr m) = hx x m .fst , absent x m .snd

  -- 領域の中身を取り替えても、領域のないアドレスは変わらない。
  write-absent : (a : Addr) (w w' : A) (h : Heap A) (x : Addr) →
    (single a w ∪ h) x ≡ nothing → (single a w' ∪ h) x ≡ nothing
  write-absent a w w' h x e with discreteℕ a x
  ... | yes _ = ⊥.rec (¬just≡nothing e)
  ... | no _ = e

-- 解放したアドレスを使い直す割り当て器。
-- 使い直す時期は `P` の状態で決める。はじめの状態は `p₀` で、確保するたびに `step` で進める。
-- `renew p` が `true` なら、次の確保は、解放したアドレスを使わない。
recycle : {P : Type} (p₀ : P) (renew : P → Bool) (step : P → P) → Allocator
recycle {P} p₀ renew step = record
  { State = FreeList × P
  ; start = freeList 0 [] 0 , p₀
  ; pick = λ (s , p) → choose (renew p) s .fst
  ; taken = λ (s , p) → choose (renew p) s .snd , step p
  ; released = λ a (s , p) → record s { freed = a ∷ s .freed } , p
  ; count = λ (s , _) → s .total
  ; Valid = λ h (s , _) → Unused h (s .fresh) (s .freed)
  ; start-valid = fresh-empty 0 , (λ _ ()) , tt
  ; pick-free = λ {_} {_} {(s , p)} hv → choose-valid (renew p) s hv .fst
  ; taken-valid = λ {_} {_} {(s , p)} w hv → choose-valid (renew p) s hv .snd w
  ; released-valid = λ {_} {_} {(s , _)} a w d → add-freed a w (s .freed) d
  ; write-valid = λ {_} {h} a w w' (hf , hx , ds) →
      Allocator.write-valid bump a w w' hf ,
      (λ x m → hx x m .fst , write-absent a w w' h x (hx x m .snd)) , ds
  ; count-taken = λ (s , p) → choose-total (renew p) s
  ; count-released = λ _ _ → refl
  }

-- 解放したアドレスがあれば、必ず使い直す割り当て器。
lifo : Allocator
lifo = recycle tt (λ _ → false) (λ _ → tt)

-- 解放したアドレスを使う確保と、使わない確保とを、交互に行う割り当て器。
alternate : Allocator
alternate = recycle false (λ renew → renew) not

-- `lifo` の機械

import SankhataTheory.Machine word64 lifo as Lifo
import SankhataTheory.Triple lifo as LifoTriple
import SankhataTheory.Adequacy lifo as LifoAdequacy
import SankhataTheory.Descent lifo as LifoDescent

-- `lifo` の二つの状態の対応。
-- 計算が解放したアドレスは、どちらの並びでも先頭に、同じ順に積まれていて、`β` で結ばれている。
-- その下にあるアドレスを、計算は知らない。
-- つまり、`β` が結ぶアドレスのすべてに、`β` で移り合う中身の領域があるヒープ `h₁` と `h₂` に、
-- そこから下の状態が合う。
data StackRel (β : Ren) (n₁ n₂ : Addr) : List Addr → List Addr → Type where
  rest : ∀ {xs ys} {h₁ h₂ : Heap Val} → Unused h₁ n₁ xs → Unused h₂ n₂ ys → Linked β h₁ h₂ →
    StackRel β n₁ n₂ xs ys
  push : ∀ {x y xs ys} → β x y → StackRel β n₁ n₂ xs ys → StackRel β n₁ n₂ (x ∷ xs) (y ∷ ys)

private
  -- 状態の対応は、同じ組を結ぶ付け替えに取り替えても変わらない。
  stack-resp : ∀ {β β' n₁ n₂ xs ys} → Le β β' → Le β' β →
    StackRel β n₁ n₂ xs ys → StackRel β' n₁ n₂ xs ys
  stack-resp l l' (rest u₁ u₂ hl) = rest u₁ u₂ λ a b h →
    let (c₁ , c₂ , e₁ , e₂ , hc) = hl a b (l' a b h) in c₁ , c₂ , e₁ , e₂ , ValRel-mono hc l
  stack-resp l l' (push h r) = push (l _ _ h) (stack-resp l l' r)

-- `lifo` は、アドレスの付け替えについて不変である。
lifo-renamable : Renamable lifo
lifo-renamable = record
  { StateRel = λ β (s₁ , _) (s₂ , _) →
      StackRel β (s₁ .fresh) (s₂ .fresh) (s₁ .freed) (s₂ .freed)
  ; live-rel = rest
  ; taken-rel = λ {β} {s₁} {s₂} → go (s₁ .fst) (s₂ .fst)
  ; released-rel = push
  }
  where
  go : ∀ {β} (s₁ s₂ : FreeList) → Bij β →
    StackRel β (s₁ .fresh) (s₂ .fresh) (s₁ .freed) (s₂ .freed) →
    let (p , s₁') = choose false s₁
        (q , s₂') = choose false s₂
    in Bij (link β p q) × StackRel (link β p q) (s₁' .fresh) (s₂' .fresh) (s₁' .freed) (s₂' .freed)
  -- どちらも、計算が最後に解放したアドレスを使い直す。その組は、もう `β` にある。
  go {β} (freeList _ (x ∷ _) _) (freeList _ (y ∷ _) _) hb (push h r) =
    record { func = λ h₁ h₂ → hb .Bij.func (back _ _ h₁) (back _ _ h₂)
           ; inj = λ h₁ h₂ → hb .Bij.inj (back _ _ h₁) (back _ _ h₂) } ,
    stack-resp (λ _ _ → inl) back r
    where
    back : Le (link β x y) β
    back _ _ (inl h') = h'
    back _ _ (inr (ea , eb)) = subst2 β (sym ea) (sym eb) h
  -- どちらも、計算の知らないアドレスを使う。
  go s₁ s₂ hb (rest u₁ u₂ hl) =
    let (ep , hv₁) = choose-valid false s₁ u₁
        (eq , hv₂) = choose-valid false s₂ u₂
        (hb' , hl') = linked-cons ep eq (int {n = fromℕ 0}) hb hl
    in hb' , rest (hv₁ _) (hv₂ _) hl'

-- `useAfterFree` は、型が付かないのに (`Examples.useAfterFree-untypable`)、エラーなく終わる。
-- 二つ目の確保がアドレス `0` を使い直すので、解放した値を通した書き換えは、二つ目の領域に届く。
-- 結果の `7` は、二つ目の領域の中身である。
run-useAfterFree-lifo :
  Σ[ σ ∈ Lifo.Mem ] Lifo.run useAfterFree [] Lifo.init ≡ Lifo.ok (pair (addr 0) (int (fromℕ 7))) σ
run-useAfterFree-lifo = _ , refl

-- `alternate` の機械

open import SankhataTheory.Machine word64 alternate
open import SankhataTheory.Triple alternate
open import SankhataTheory.Adequacy alternate
open import SankhataTheory.Coherence alternate using (R-agree)
open import SankhataTheory.Descent alternate using (run-descent)
open Allocator alternate

-- アドレス `0` の領域だけを持つヒープ。
cell : Heap Val
cell = single 0 (int (fromℕ 0))

-- ヒープ `cell` に合う、割り当て器の二つの状態。
-- 次の確保は、`stateAt false` では解放したアドレスを使い、`stateAt true` では使わない。
stateAt : Bool → State
stateAt false = freeList 2 (1 ∷ []) 2 , false
stateAt true = freeList 1 [] 1 , true

stateAt-valid : {h : Heap Val} → Fresh h 1 → (b : Bool) → Valid h (stateAt b)
stateAt-valid {h = h} hf false =
  fresh-mono hf ≤-sucℕ ,
  (λ { x (inl e) → subst (λ x → (x < 2) × (h x ≡ nothing)) (sym e) (≤-refl , hf 1 ≤-refl) }) ,
  (λ ()) , tt
stateAt-valid hf true = hf , (λ _ ()) , tt

-- どちらの状態にも、`init` から、型の付く項を動かして着く。
stateAt-reachable : (b : Bool) →
  Σ[ e ∈ Tm ] HasType [] [] e (own u64) × (run e [] init ≡ ok (addr 0) (mem cell (stateAt b)))
stateAt-reachable false =
  letIn (alloc (lit (fromℕ 0))) (letIn (free (alloc (lit (fromℕ 0)))) (var 1)) ,
  letIn nil (alloc (lit nil))
    (letIn (right nil) (free (alloc (lit (skip nil)))) (var (there tt (here nil)))) ,
  cong {B = λ _ → Res Val} (λ H → ok (addr 0) (mem H (stateAt false)))
    (funExt λ { zero → refl ; (suc zero) → refl ; (suc (suc _)) → refl })
stateAt-reachable true = alloc (lit (fromℕ 0)) , alloc (lit nil) , refl

-- 領域を解放してから、その中身を入れた領域を確保する。
freeThenAlloc : Tm
freeThenAlloc = letIn (free (var 0)) (alloc (var 0))

-- `freeThenAlloc` に型が付く。
freeThenAlloc-typed : HasType (own u64 ∷ []) (true ∷ []) freeThenAlloc (own u64)
freeThenAlloc-typed = letIn (left nil) (free (var (here nil))) (alloc (var (here (skip nil))))

-- 型の付いた項でも、アドレスの付け替えを広げるだけでは、二つの結果を結べない。
--
-- 二つの実行は、同じ入力 `w` と同じヒープ `H` から始まる。違うのは、割り当て器の状態だけである。
-- 付け替え `β` は部分全単射で、二つの入力と、ヒープの領域とを対応させる。
-- それでも、`β` を広げた部分全単射は、どれも、二つの結果 `r₁` と `r₂` を対応させない。
--
-- 解放したアドレスは `β` に残っていて、片方の実行だけが、それを使い直す。
-- 解放したアドレスを `β` から外すと、`β` は狭くなる。
-- すると、逐次合成 (`Invariance.mrel-bind`) で、環境の対応を続きの計算に渡せない。
freeThenAlloc-not-invariant :
  Σ[ β ∈ Ren ] Σ[ w ∈ Val ] Σ[ H ∈ Heap Val ] Σ[ s₁ ∈ State ] Σ[ s₂ ∈ State ]
    Bij β × ValRel β w w × Linked β H H × Valid H s₁ × Valid H s₂ ×
    (Σ[ r₁ ∈ Val ] Σ[ r₂ ∈ Val ] Σ[ σ₁ ∈ Mem ] Σ[ σ₂ ∈ Mem ]
      (run freeThenAlloc (w ∷ []) (mem H s₁) ≡ ok r₁ σ₁) ×
      (run freeThenAlloc (w ∷ []) (mem H s₂) ≡ ok r₂ σ₂) ×
      (∀ β' → Le β β' → Bij β' → ¬ ValRel β' r₁ r₂))
freeThenAlloc-not-invariant =
  (λ a b → (a ≡ 0) × (b ≡ 0)) , addr 0 , cell , stateAt false , stateAt true ,
  bij-single 0 0 , addr (refl , refl) ,
  (λ _ _ (ea , eb) → int (fromℕ 0) , int (fromℕ 0) , cong cell ea , cong cell eb , int) ,
  stateAt-valid (fresh-single ≤-refl) false , stateAt-valid (fresh-single ≤-refl) true ,
  addr 0 , addr 1 , _ , _ , refl , refl ,
  λ { β' l hb (addr h) → znots (hb .Bij.func (l 0 0 (refl , refl)) h) }

-- 領域を解放し、`1` と `2` を入れた領域を順に確保してから、`e` を動かす。
-- `e` の中で、添字 `3` が解放した値を、`1` と `0` が一つ目と二つ目の領域を指す。
afterFree : Tm → Tm
afterFree e =
  letIn (free (var 0)) (
  letIn (alloc (lit (fromℕ 1))) (
  letIn (alloc (lit (fromℕ 2)))
  e))

afterFree-typed : ∀ {e τ} →
  HasType (own u64 ∷ own u64 ∷ u64 ∷ own u64 ∷ []) (true ∷ true ∷ true ∷ false ∷ []) e τ →
  HasType (own u64 ∷ []) (true ∷ []) (afterFree e) τ
afterFree-typed d =
  letIn (left nil) (free (var (here nil))) (
  letIn (right (skip nil)) (alloc (lit (skip (skip nil)))) (
  letIn (right (right (skip nil))) (alloc (lit (skip (skip (skip nil)))))
  d))

-- 解放した値を通して中身を `3` に書き換え、確保した二つの領域の対を返す。
-- 解放した値をもう一度使うので、型は付かない (`replaceStale-untypable`)。
replaceStale : Tm
replaceStale = afterFree (letIn (replace (var 3) (lit (fromℕ 3))) (pair (var 2) (var 1)))

-- `replaceStale` の書き換えを、確保した領域に向けた項。
-- `replaceLive false` は一つ目の領域を、`replaceLive true` は二つ目の領域を書き換える。
replaceLive : Bool → Tm
replaceLive false = afterFree (letPair (replace (var 1) (lit (fromℕ 3))) (pair (var 1) (var 2)))
replaceLive true = afterFree (letPair (replace (var 0) (lit (fromℕ 3))) (pair (var 3) (var 1)))

-- `replaceLive` には、どちらも型が付く。
replaceLive-typed : (b : Bool) →
  HasType (own u64 ∷ []) (true ∷ []) (replaceLive b) (prod (own u64) (own u64))
replaceLive-typed false = afterFree-typed (
  letPair (right (left (right (skip nil))))
    (replace (skip (left (skip (skip nil))))
      (var (there tt (here (skip (skip nil))))) (lit (skip (skip (skip (skip nil))))))
    (pair (left (left (right (skip (left (skip nil))))))
      (var (there tt (here (skip (skip (copy tt (skip nil)))))))
      (var (there tt (there tt (here (skip (skip (skip nil)))))))))
replaceLive-typed true = afterFree-typed (
  letPair (left (right (right (skip nil))))
    (replace (left (skip (skip (skip nil))))
      (var (here (skip (skip (skip nil))))) (lit (skip (skip (skip (skip nil))))))
    (pair (left (right (skip (left (left (skip nil))))))
      (var (there tt (there tt (there tt (here (copy tt (skip nil)))))))
      (var (there tt (here (skip (skip (skip (skip nil)))))))))

-- 二つの項の純粋な意味は、異なる定数関数である。
_ : ∀ v → denote (replaceLive-typed false) (v , tt) ≡ (fromℕ 3 , fromℕ 2)
_ = λ _ → refl

_ : ∀ v → denote (replaceLive-typed true) (v , tt) ≡ (fromℕ 1 , fromℕ 3)
_ = λ _ → refl

-- 解放したアドレス `p` は、続く二つの確保のうち、ちょうど一つが使い直す。
-- どちらが使い直すかは、割り当て器の状態で決まる。
-- だから `replaceStale` は、状態が選ぶ `replaceLive` と、まったく同じ動きをする。
run-replaceStale : ∀ p H s →
  run replaceStale (addr p ∷ []) (mem H s) ≡ run (replaceLive (s .snd)) (addr p ∷ []) (mem H s)
run-replaceStale p H (freeList n _ _ , false) with H p
... | nothing = refl
... | just _ with discreteℕ n p
... | yes _ = refl
... | no _ with discreteℕ p p
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)
run-replaceStale p H (_ , true) with H p
... | nothing = refl
... | just _ with discreteℕ p p
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)

-- `replaceStale` は、どの状態からもエラーなく終わる。
-- 結果は、状態が選ぶ `replaceLive` の純粋な意味を表す。
replaceStale-value : ∀ {v w h f} s → R (own u64) v w h → Disjoint h f → Valid (h ∪ f) s →
  Σ[ a ∈ Val ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
    (run replaceStale (w ∷ []) (mem (h ∪ f) s) ≡ ok a (mem (h' ∪ f) s')) × Disjoint h' f ×
      Valid (h' ∪ f) s' ×
      R (prod (own u64) (own u64)) (denote (replaceLive-typed (s .snd)) (v , tt)) a h'
replaceStale-value {v = v} {h = h} {f = f} s hR@(own {p = p} _) hd hv =
  let (a , h' , s' , e , hd' , hv' , q , _) =
        adequacy (replaceLive-typed (s .snd)) (sep-emp⁻ {P = R (own u64) v (addr p)} hR) f hd s hv
  in a , h' , s' , run-replaceStale p (h ∪ f) s ∙ e , hd' , hv' , q

-- `replaceStale` は、`own u64` の表現を、`own u64` の対の表現に移す。
replaceStale-spec : (v : ⟦ own u64 ⟧) (w : Val) →
  Triple (R (own u64) v w) (run replaceStale (w ∷ []))
    (λ r → ex λ y → R (prod (own u64) (own u64)) y r)
replaceStale-spec v w .spec h f s hR hd hv =
  let (a , h' , s' , e , hd' , hv' , q) = replaceStale-value s hR hd hv
  in a , h' , s' , e , hd' , hv' , _ , q

private
  -- `cell` は、`0` の入った領域を所有する値を表す。
  cell-rep : R (own u64) (fromℕ 0) (addr 0) (cell ∪ ∅)
  cell-rep = own (sep (disjoint-empty-right cell) pts (u64 ε))

  cell-fresh : Fresh ((cell ∪ ∅) ∪ ∅) 1
  cell-fresh = fresh-union (fresh-union (fresh-single ≤-refl) (fresh-empty 1)) (fresh-empty 1)

-- `replaceStale` は純粋な関数を計算しない。
replaceStale-not-pure :
  ¬ (Σ[ g ∈ (⟦ own u64 ⟧ → ⟦ prod (own u64) (own u64) ⟧) ]
    ∀ v w → Triple (R (own u64) v w) (run replaceStale (w ∷ []))
      (R (prod (own u64) (own u64)) (g v)))
replaceStale-not-pure (g , H) =
  snotz (injSuc (cong (λ y → toℕ (y .fst)) (sym (value false) ∙ value true)))
  where
  -- 状態 `stateAt b` から始めた実行が、`g` の値を決める。
  value : (b : Bool) → g (fromℕ 0) ≡ denote (replaceLive-typed (stateAt b .snd)) (fromℕ 0 , tt)
  value b =
    let hd = disjoint-empty-right (cell ∪ ∅)
        hv = stateAt-valid cell-fresh b
        (_ , _ , _ , e₁ , _ , _ , r₁) = H _ _ .spec _ ∅ (stateAt b) cell-rep hd hv
        (_ , _ , _ , e₂ , _ , _ , r₂) = replaceStale-value (stateAt b) cell-rep hd hv
    in R-agree e₁ e₂ r₁ r₂

-- 項の実行が `σ` の表現を `τ` の表現に移しても、純粋な関数を計算するとは限らない。
not-run-descent :
  ¬ ((σ τ : Ty) (e : Tm) →
    (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (λ r → ex λ y → R τ y r)) →
    Σ[ f ∈ (⟦ σ ⟧ → ⟦ τ ⟧) ] ∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (f v)))
not-run-descent H = replaceStale-not-pure (H _ _ replaceStale replaceStale-spec)

-- `alternate` は、アドレスの付け替えについて不変でない。
alternate-not-renamable : ¬ Renamable alternate
alternate-not-renamable E = not-run-descent λ _ _ e h →
  let (f , hf , _) = run-descent E e h in f , hf

-- `bump` の機械では、`replaceStale` は、解放した値を通した書き換えでメモリエラーを起こす。
run-replaceStale-bump :
  Bump.run replaceStale (addr 0 ∷ []) (Bump.mem cell 1) ≡ Bump.error (invalidAccess 0)
run-replaceStale-bump = refl

-- `replaceStale` には、どの型も付かない。
replaceStale-untypable : ∀ {τ} → HasType (own u64 ∷ []) (true ∷ []) replaceStale τ → ⊥
replaceStale-untypable d =
  let (_ , _ , _ , e , _) =
        BumpAdequacy.adequacy d {γ = fromℕ 0 , tt} {ρ = addr 0 ∷ []}
          (sep-emp⁻ {P = R (own u64) (fromℕ 0) (addr 0)} cell-rep) ∅ (disjoint-empty-right _) 1
          cell-fresh
  in Bump.ok≢error (sym e)

-- `lifo` の機械では、`replaceStale` は、いつも一つ目の領域を書き換える。
run-replaceStale-lifo : ∀ p H s → Lifo.run replaceStale (addr p ∷ []) (Lifo.mem H s) ≡
  Lifo.run (replaceLive false) (addr p ∷ []) (Lifo.mem H s)
run-replaceStale-lifo p H (freeList n xs _ , _) with H p
... | nothing = refl
... | just _ with xs
... | [] with discreteℕ n p
... | yes _ = refl
... | no _ with discreteℕ p p
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)
run-replaceStale-lifo p H _ | just _ | x ∷ _ with discreteℕ x p
... | yes _ = refl
... | no _ with discreteℕ p p
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)

-- だから `replaceStale` は、`lifo` の機械では、`own u64` の表現を、`own u64` の対の表現に移す。
-- 型の付かない項で、`bump` の機械ではエラーになるので、適合性も `Transfer.run-transfer` も使えない。
-- 降下から、計算する純粋な関数がちょうど一つあることが分かる。
replaceStale-lifo : Σ[ f ∈ (⟦ own u64 ⟧ → ⟦ prod (own u64) (own u64) ⟧) ]
  (∀ v w → LifoTriple.Triple (R (own u64) v w) (Lifo.run replaceStale (w ∷ [])) (R _ (f v))) ×
  (∀ g → (∀ v w → LifoTriple.Triple (R (own u64) v w) (Lifo.run replaceStale (w ∷ []))
    (R _ (g v))) → g ≡ f)
replaceStale-lifo = LifoDescent.run-descent lifo-renamable replaceStale moves
  where
  moves : (v : ⟦ own u64 ⟧) (w : Val) → LifoTriple.Triple (R (own u64) v w)
    (Lifo.run replaceStale (w ∷ [])) (λ r → ex λ y → R (prod (own u64) (own u64)) y r)
  moves v w .LifoTriple.spec h f s hR@(own {p = p} _) hd hv =
    let (a , h' , s' , e , hd' , hv' , q , _) =
          LifoAdequacy.adequacy (replaceLive-typed false) {γ = v , tt} {ρ = addr p ∷ []}
            (sep-emp⁻ {P = R (own u64) v (addr p)} hR) f hd s hv
    in a , h' , s' , run-replaceStale-lifo p (h ∪ f) s ∙ e , hd' , hv' , _ , q
