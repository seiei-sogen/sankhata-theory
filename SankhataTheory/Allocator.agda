-- 割り当て器
--
-- 機械がどのアドレスに領域を確保するかを決めるものである。
-- 解放したアドレスを再利用してもしなくてもよい。
module SankhataTheory.Allocator where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Maybe using (nothing)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
open import Cubical.Data.Sigma using (_×_; _,_; snd)
open import SankhataTheory.Heap

-- 割り当て器。
record Allocator : Type₁ where
  field
    -- 割り当て器の状態。
    State : Type
    -- はじめの状態。
    start : State
    -- 次に確保するアドレス。
    pick : State → Addr
    -- 確保したあとの状態。
    taken : State → State
    -- アドレス `a` の領域を解放したあとの状態。
    released : Addr → State → State
    -- これまでに確保した回数。
    count : State → ℕ
    -- 状態がヒープに合っている。
    Valid : {A : Type} → Heap A → State → Type

    start-valid : {A : Type} → Valid (∅ {A = A}) start
    -- 次に確保するアドレスには、領域がない。
    pick-free : {A : Type} {h : Heap A} {s : State} → Valid h s → h (pick s) ≡ nothing
    taken-valid : {A : Type} {h : Heap A} {s : State} (w : A) → Valid h s →
      Valid (single (pick s) w ∪ h) (taken s)
    released-valid : {A : Type} {h : Heap A} {s : State} (a : Addr) (w : A) →
      Disjoint (single a w) h → Valid (single a w ∪ h) s → Valid h (released a s)
    write-valid : {A : Type} {h : Heap A} {s : State} (a : Addr) (w w' : A) →
      Valid (single a w ∪ h) s → Valid (single a w' ∪ h) s

    count-taken : (s : State) → count (taken s) ≡ suc (count s)
    count-released : (a : Addr) (s : State) → count (released a s) ≡ count s

-- 解放したアドレスを再利用しない割り当て器。状態は次に確保するアドレスで、確保した回数に等しい。
bump : Allocator
bump = record
  { State = Addr
  ; start = 0
  ; pick = λ n → n
  ; taken = suc
  ; released = λ _ n → n
  ; count = λ n → n
  ; Valid = Fresh
  ; start-valid = fresh-empty 0
  ; pick-free = λ {_} {_} {n} hn → hn n ≤-refl
  ; taken-valid = λ _ hn → fresh-union (fresh-single ≤-refl) (fresh-mono hn ≤-sucℕ)
  ; released-valid = λ a w _ hn → fresh-union-inv {h₁ = single a w} hn .snd
  ; write-valid = λ a w _ hn →
      let (hn₁ , hn₂) = fresh-union-inv {h₁ = single a w} hn in
      fresh-union (fresh-single (fresh-single-inv {a = a} {w = w} hn₁)) hn₂
  ; count-taken = λ _ → refl
  ; count-released = λ _ _ → refl
  }

-- 割り当て器 `L` に、記録を一つ足す。記録は、確保するたびに `take` で、解放するたびに `release` で変わる。
-- どのアドレスを選ぶかは、`L` と同じである。
recording : {X : Type} (x₀ : X) (take release : X → X) → Allocator → Allocator
recording {X} x₀ take release L = record
  { State = State × X
  ; start = start , x₀
  ; pick = λ (s , _) → pick s
  ; taken = λ (s , x) → taken s , take x
  ; released = λ a (s , x) → released a s , release x
  ; count = λ (s , _) → count s
  ; Valid = λ h (s , _) → Valid h s
  ; start-valid = start-valid
  ; pick-free = pick-free
  ; taken-valid = taken-valid
  ; released-valid = released-valid
  ; write-valid = write-valid
  ; count-taken = λ (s , _) → count-taken s
  ; count-released = λ a (s , _) → count-released a s
  }
  where open Allocator L
