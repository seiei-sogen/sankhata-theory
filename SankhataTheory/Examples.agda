-- 例
--
-- 型の付く例を二つと、型が付かずに機械がメモリエラーを起こす例を二つ置く。
module SankhataTheory.Examples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Sigma using (Σ-syntax; _,_)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.Machine
open import SankhataTheory.Adequacy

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
