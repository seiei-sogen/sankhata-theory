-- 同時に使う領域の数の最大
--
-- 引数の型が `own` を含む呼び出しを手で展開しても、`letIn` と変数のほかは、どの種類の命令が動く回数も
-- 変わらない (`Inline`、`Steps`)。
-- 同時に使う領域の数の最大は、そうではない。引数を動かす時点が変わるからである。
-- 展開すると増える例 (`peak-grows`) と、減る例 (`peak-shrinks`) を示す。
module SankhataTheory.Peak where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using ([])
open import Cubical.Data.Nat using (ℕ; suc; predℕ; max)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Inline using (expand)

-- 空のヒープから始めて、いま使っている領域の数と、これまでの最大とを数える割り当て器。
gauge : Allocator
gauge = recording (0 , 0) (λ (now , most) → suc now , max most (suc now))
  (λ (now , most) → predℕ now , most) bump

open import SankhataTheory.Machine word64 gauge

-- 閉じた項 `e` を空のヒープから動かすと、エラーを起こさずに停止する。
-- そのあいだに同時に使う領域の数は、最大で `most` 個である。
Peak : Tm → ℕ → Type
Peak e most = Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s ∈ Addr ] Σ[ now ∈ ℕ ]
  run e [] init ≡ ok w (mem h (s , now , most))

module _ (n : Word64) where

  -- 引数は、領域を二つ確保して、外側を解放する。本体は、領域を一つ確保してから、引数の値を使う。
  late : Tm
  late = letIn (free (alloc (alloc (lit n)))) (pair (alloc (lit n)) (var 0))

  late-typed : HasType [] [] late (prod (own u64) (own u64))
  late-typed = letIn nil (free (alloc (alloc (lit nil))))
    (pair (right nil) (alloc (lit (skip nil))) (var (here nil)))

  -- 呼び出しのまま動かすと最大 2 個で、展開すると最大 3 個になる。
  peak-grows : Peak late 2 × Peak (expand late-typed) 3
  peak-grows = (_ , _ , _ , _ , refl) , (_ , _ , _ , _ , refl)

  -- 引数は、領域を一つ確保する。本体は、領域を一つ確保してすぐに解放してから、引数の値を使う。
  early : Tm
  early = letIn (alloc (lit n)) (pair (free (alloc (lit n))) (var 0))

  early-typed : HasType [] [] early (prod u64 (own u64))
  early-typed = letIn nil (alloc (lit nil))
    (pair (right nil) (free (alloc (lit (skip nil)))) (var (here nil)))

  -- 呼び出しのまま動かすと最大 2 個で、展開すると最大 1 個になる。
  peak-shrinks : Peak early 2 × Peak (expand early-typed) 1
  peak-shrinks = (_ , _ , _ , _ , refl) , (_ , _ , _ , _ , refl)
