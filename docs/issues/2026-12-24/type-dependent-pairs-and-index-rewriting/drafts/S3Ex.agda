-- 段 3 の小さな例。
-- 割り当て器 `bump` の機械で、台帳 3 番、5 番、6 番に関わる項を動かし、結果を `refl` で確かめる。
-- 段 5 で、定理を具体的な入力に当てた例を、モジュールに置くときの材料である。
-- このフォルダに置いたままでは、検査に掛からない。
-- 検査のしかたは、一つ上のフォルダの `handover.adoc` に書いてある。
module SankhataTheory.S3Ex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Nat using (ℕ)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Dependent using (freeTagged)
open import SankhataTheory.DependentBorrow using (resetTag)
open import SankhataTheory.DependentRewrite using (unboxInPlace)

val : Res Val → Maybe Val
val (ok a _) = just a
val (error _) = nothing

err : Res Val → Maybe Err
err (ok _ _) = nothing
err (error e) = just e

heapAt : Res Val → Addr → Maybe Val
heapAt (ok _ σ) a = σ .heap a
heapAt (error _) _ = nothing

allocated : Res Val → Maybe ℕ
allocated (ok _ σ) = just (σ .next)
allocated (error _) = nothing

-- 6: タグが inl の対を、その場で inr に書き換える。
prog₁ : Tm
prog₁ = borrow (alloc (pair (inl (lit (fromℕ 5))) (alloc (lit (fromℕ 7))))) unboxInPlace

_ : val (run prog₁ [] init) ≡ just (pair (addr 1) (int (fromℕ 7)))
_ = refl

_ : heapAt (run prog₁ [] init) 1 ≡ just (pair (inr (int (fromℕ 0))) (int (fromℕ 0)))
_ = refl

_ : heapAt (run prog₁ [] init) 0 ≡ nothing
_ = refl

_ : allocated (run prog₁ [] init) ≡ just 2
_ = refl

-- 書き換えたあとの対を、タグで分けて使う。タグは inr なので、第二成分を機械整数として読む。
useTagged : Tm
useTagged = letPair (var 0) (case (var 1) (free (var 1)) (var 1))

prog₁' : Tm
prog₁' = letPair prog₁ (binop add (var 0) (letIn (free (var 1)) useTagged))

_ : val (run prog₁' [] init) ≡ just (int (fromℕ 7))
_ = refl

_ : heapAt (run prog₁' [] init) 1 ≡ nothing
_ = refl

-- 5: タグだけを inr から inl に書き換えてから、タグで分けて使う。
prog₂ : Tm
prog₂ =
  letPair (borrow (alloc (pair (inr (lit (fromℕ 0))) (lit (fromℕ 0)))) (onFst resetTag))
    (letIn (free (var 1)) useTagged)

_ : err (run prog₂ [] init) ≡ just stuck
_ = refl

-- 5: タグだけを inl から inr に書き換える。領域が残る。
prog₃ : Tm
prog₃ =
  letPair
    (borrow (alloc (pair (inl (lit (fromℕ 5))) (alloc (lit (fromℕ 7)))))
      (onFst (exchange (inr (lit (fromℕ 0))))))
    (letIn (free (var 1)) useTagged)

_ : val (run prog₃ [] init) ≡ just (addr 0)
_ = refl

_ : heapAt (run prog₃ [] init) 0 ≡ just (int (fromℕ 7))
_ = refl

-- 3: freeTagged を、二つのタグで動かす。
prog₄ : Tm
prog₄ = letIn (pair (alloc (inl (lit (fromℕ 1)))) (alloc (lit (fromℕ 9)))) freeTagged

_ : val (run prog₄ [] init) ≡ just (int (fromℕ 9))
_ = refl

_ : (heapAt (run prog₄ [] init) 0 ≡ nothing) 
_ = refl

prog₅ : Tm
prog₅ = letIn (pair (alloc (inr (lit (fromℕ 1)))) (lit (fromℕ 9))) freeTagged

_ : val (run prog₅ [] init) ≡ just (int (fromℕ 9))
_ = refl
