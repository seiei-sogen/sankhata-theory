-- 例
--
-- 引き算の値の例を一つ、型の付く項の例を三つ、型が付かずに機械がメモリエラーを起こす例を二つ置く。
-- 終わりに、二つのライフタイムの言語 (`TwoLifetimes`) の関数を機械で動かす例と、定理の仮定を満たす例を置く。
module SankhataTheory.Examples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Adequacy bump
open import SankhataTheory.HProp
open import SankhataTheory.Rep
open import SankhataTheory.Triple bump using (CountedTriple)
open import SankhataTheory.Borrow bump using (hole-root)
open import SankhataTheory.FirstClass bump using (place)
import SankhataTheory.TwoLifetimes bump as Two

-- 引き算は、第一引数から第二引数を引く。負になるときは 2^64 を足す。
_ : (eval sub (fromℕ 5) (fromℕ 3) ≡ fromℕ 2) ×
  (eval sub (fromℕ 3) (fromℕ 5) ≡ fromℕ 18446744073709551614)
_ = refl , refl

-- 領域を確保して `1` を入れ、その場で `41` に書き換え、解放する。
-- 古い中身と、解放して取り出した中身を足す。
replaceThenFree : Tm
replaceThenFree =
  letIn (alloc (lit (fromℕ 1))) (
  letPair (replace (var 0) (lit (fromℕ 41))) (
  binop add (free (var 1)) (var 0)))

-- `replaceThenFree` に型が付く。
replaceThenFree-typed : HasType [] [] replaceThenFree u64
replaceThenFree-typed =
  letIn nil (alloc (lit nil)) (
  letPair (left nil) (replace (left nil) (var (here nil)) (lit (skip nil))) (
  binop (right (left (skip nil)))
    (free (var (there tt (here (skip nil)))))
    (var (here (skip (skip nil))))))

_ : denote replaceThenFree-typed tt ≡ fromℕ 42
_ = refl

_ : Σ[ n ∈ Addr ] run replaceThenFree [] init ≡ ok (int (fromℕ 42)) (mem ∅ n)
_ = adequacy-closed-u64 replaceThenFree-typed

-- 和で分岐する。`letIn` が束縛する機械整数は複製できるので、分岐の前と枝の中で二度使う。
caseOnCopy : Tm
caseOnCopy =
  letIn (lit (fromℕ 20)) (
  case (inl (var 0))
    (binop add (var 0) (binop add (var 1) (lit (fromℕ 2))))
    (var 0))

-- `caseOnCopy` に型が付く。`inr` の枝は、束縛した機械整数を使わずに捨てる。
caseOnCopy-typed : HasType [] [] caseOnCopy u64
caseOnCopy-typed =
  letIn nil (lit nil) (
  case (both tt nil) (inl (var (here nil)))
    (binop (left (right nil)) (var (here (skip nil)))
      (binop (skip (left nil)) (var (there tt (here nil))) (lit (skip (skip nil)))))
    (var (here (copy tt nil))))

_ : denote caseOnCopy-typed tt ≡ fromℕ 42
_ = refl

-- 入れ子の `own` の内側の領域を借りて、その場で `1` を足す。
-- 外側の `own` の値は持ち主に残り、確保も解放もしない。
addOneInside : Tm
addOneInside =
  borrow (var 0) (onOwn (seq
    (exchange (lit (fromℕ 0)))
    (exchange (binop add (var 0) (lit (fromℕ 1))))))

-- `addOneInside` に型が付く。返り値の第二成分は、途中で入れた `0` である。
addOneInside-typed :
  HasType (own (own u64) ∷ []) (true ∷ []) addOneInside (prod (own (own u64)) u64)
addOneInside-typed =
  borrow (left nil) (var (here nil)) (onOwn (seq (skip nil)
    (exchange (lit (skip nil)))
    (exchange (binop (left (skip nil)) (var (here (skip nil))) (lit (skip (skip nil)))))))

_ : ∀ n → denote addOneInside-typed (n , tt) ≡ (eval add n (fromℕ 1) , fromℕ 0)
_ = λ _ → refl

_ : ∀ n → (allocs addOneInside-typed (n , tt) ≡ 0) × (frees addOneInside-typed (n , tt) ≡ 0)
_ = λ _ → refl , refl

-- 同じ `own` の値を二度解放する。変数 `0` を二度使うので、型は付かない。
doubleFree : Tm
doubleFree =
  letIn (alloc (lit (fromℕ 1))) (
  pair (free (var 0)) (free (var 0)))

-- 機械は、二度目の解放でメモリエラーを起こす。
run-doubleFree : run doubleFree [] init ≡ error (invalidFree 0)
run-doubleFree = refl

-- 領域を解放し、別の領域を確保してから、解放した `own` の値の中身を書き換える。これも型は付かない。
-- 解放したアドレスを再利用する機械では、この書き換えは成功してしまう。
useAfterFree : Tm
useAfterFree =
  letIn (alloc (lit (fromℕ 1))) (
  letIn (free (var 0)) (
  letIn (alloc (lit (fromℕ 7))) (
  replace (var 2) (lit (fromℕ 99)))))

-- 機械は、解放後の書き換えでメモリエラーを起こす。
run-useAfterFree : run useAfterFree [] init ≡ error (invalidAccess 0)
run-useAfterFree = refl

-- `doubleFree` には、どの型も付かない。
doubleFree-untypable : ∀ {τ} → HasType [] [] doubleFree τ → ⊥
doubleFree-untypable d =
  let (_ , _ , _ , e , _) = adequacy-closed d in ok≢error (sym e ∙ run-doubleFree)

-- `useAfterFree` にも、どの型も付かない。
useAfterFree-untypable : ∀ {τ} → HasType [] [] useAfterFree τ → ⊥
useAfterFree-untypable d =
  let (_ , _ , _ , e , _) = adequacy-closed d in ok≢error (sym e ∙ run-useAfterFree)

-- 二つのライフタイムの言語の関数を、機械で動かす。
-- 領域 0 に `5` がある。`long` で貸し、`short` として借り直して `7` を書き込み、使い終える。
-- 結果は、領域のアドレスと古い中身の対である。領域 0 には `7` が残り、確保はしない。
_ : Σ[ h ∈ Heap Val ]
  (Two.exec (Two.lend (Two.overwrite {a = u64})) (pair (addr 0) (int (fromℕ 7)))
      (mem (single 0 (int (fromℕ 5))) 1)
    ≡ ok (pair (addr 0) (int (fromℕ 5))) (mem h 1)) ×
  (h 0 ≡ just (int (fromℕ 7)))
_ = _ , refl , refl

-- 領域 0 に `5` がある断片は、`long` の参照の表現を持ち、`bump` の状態 `1` に合う。
-- だから、`Two.runs` の前提も、`Two.shorten-ordered` の仮定も、満たすものがある。
module _ where
  private
    x₀ : ⟦ u64 ⟧
    x₀ = fromℕ 5

    l₀ : Place
    l₀ = 0 , []

    g₀ : Two.Where (Two.ref Two.long u64) x₀
    g₀ = l₀ , (λ w → w) , hole-root

    h₀ : Heap Val
    h₀ = single 0 (int x₀)

    rep₀ : Two.Rep (Two.ref Two.long u64) x₀ g₀ (place l₀) h₀
    rep₀ = Two.ref (int x₀ ,
      subst (0 ↦ int x₀ ∗ R u64 x₀ (int x₀)) (union-empty h₀)
        (sep (disjoint-empty-right h₀) pts (u64 ε)))

  -- `long` を先に終える順の仕様は、この入力から始めるどの確保の回数についても、成り立たない。
  _ : (n : ℕ)
    (m : Σ[ y ∈ ⟦ u64 ⟧ ] Two.BackRev (Two.ref Two.long u64) (Two.ref Two.short u64) x₀ y) →
    ¬ CountedTriple n (Two.Rep (Two.ref Two.long u64) x₀ g₀ (place l₀))
        (Two.exec (Two.shorten {a = u64}) (place l₀))
        (Two.AfterRev (Two.ref Two.long u64) (Two.ref Two.short u64) x₀ g₀ m)
  _ = Two.shorten-ordered x₀ g₀ (place l₀) h₀ 1 rep₀ (fresh-single ≤-refl)

  -- `short`、`long` の順の仕様は、成り立つ。確保はしない。
  _ : CountedTriple 0 (Two.Rep (Two.ref Two.long u64) x₀ g₀ (place l₀))
        (Two.exec (Two.shorten {a = u64}) (place l₀))
        (Two.After (Two.ref Two.long u64) (Two.ref Two.short u64) x₀ g₀ (x₀ , λ q → tt , λ _ → q))
  _ = Two.runs Two.shorten x₀ g₀ (place l₀)
