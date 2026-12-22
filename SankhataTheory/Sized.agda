-- 中身の大きさを保つ、確保しない導出が計算する関数の特徴づけ
--
-- `InPlace` の特徴づけは、一語の領域に二語の中身を入れ直すことを許す。
-- 領域の大きさが確保したときに決まるなら、これはできない。
-- そこで、どの `replace` も、古い中身と大きさの等しい型の中身を入れる導出を考える。
-- このような導出で、確保せずに計算できる純粋な関数は、形ごとに一様で、
-- どの大きさの領域の数も増やさない関数である (`sized-in-place`、`sized-in-place⁻`)。
--
-- 大きさを等しく保つことは、大きさの決まった領域に要る条件より強い。小さい中身なら入るからである。
-- 大きくならないことだけを課したときの特徴づけは、`Fits` で述べる。
-- 等しく保つ条件は、領域を大きさの区分ごとに管理し、返すときに区分を中身の型から決める割り当て器に合う。
--
-- この定理は、導出とその純粋な意味についてのものである。
-- 機械の領域には大きさがないので、大きさの条件は、機械ではなく導出に課す。
-- 機械について言えるのは、導出の項が、確保せずに同じ関数を計算することである (`sized-runs`)。
--
-- 大きさを保つことは、中身の型を保つことと、何も課さないことの間にある。
-- 機械整数を複製して一つの領域に入れる関数は、大きさを問わなければ確保せずに計算でき、
-- 大きさを保つと計算できない (`twice-in-place`、`twice-not-sized-in-place`)。
-- 内側の領域の中身に `1` を足す関数は、`borrow` を使わないとき、大きさを保つだけなら計算でき、
-- 型を保つと計算できない (`addOne-sized-in-place`、`TypePreserving.no-typePreserving-addOne`)。
module SankhataTheory.Sized where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; max; predℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-refl; ≤-k+; ¬-<-zero)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Class
open import SankhataTheory.Pure
open import SankhataTheory.Uniform
open import SankhataTheory.Allocator
open import SankhataTheory.InPlace using (InPlace; in-place⁻; typed-in-place)
open import SankhataTheory.ClassInPlace using (ClassInPlace; class-in-place; class-in-place⁻)

private variable
  B : Type
  σ τ : Ty

-- 領域の中に置いた、型 `τ` の値の大きさ。機械整数とアドレスは、どちらも一語である。
-- 和の値は、枝を示す一語と、大きいほうの枝が入る場所を使う。
size : Ty → ℕ
size u64 = 1
size (prod a b) = size a + size b
size (sum a b) = suc (max (size a) (size b))
size (own _) = 1

-- 機械整数を `suc n` 個並べた型。
words : ℕ → Ty
words zero = u64
words (suc n) = prod u64 (words n)

size-words : (n : ℕ) → size (words n) ≡ suc n
size-words zero = refl
size-words (suc n) = cong suc (size-words n)

private
  words-copy : (n : ℕ) → Copy (words n)
  words-copy zero = tt
  words-copy (suc n) = tt , words-copy n

  -- どの型の値も、一語以上を使う。
  size-positive : (a : Ty) → suc (predℕ (size a)) ≡ size a
  size-positive u64 = refl
  size-positive (prod a b) =
    subst (λ n → suc (predℕ (n + size b)) ≡ n + size b) (size-positive a) refl
  size-positive (sum _ _) = refl
  size-positive (own _) = refl

-- 領域を、中身の大きさで分ける。空いた領域には、大きさの数だけ機械整数を入れておく。
sizes : Classification
sizes = record
  { Class = ℕ
  ; _≟_ = discreteℕ
  ; class = size
  ; blank = λ n → words (predℕ n)
  ; blank-copy = λ n → words-copy (predℕ n)
  ; class-blank = λ a → size-words (predℕ (size a)) ∙ size-positive a
  }

-- `cellsOf n τ v` は、値 `v` の表現が所有する領域のうち、中身の大きさが `n` のものの数である。
open Classification sizes public using (cellsOf)

-- 大きさを保つ導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
-- 大きさを保つとは、どの `replace` も、古い中身と大きさの等しい型の中身を入れることである。
-- `borrow` を使うには `B` が要る。`B` を `⊥` とすれば使えず、`Unit` とすれば自由に使える。
SizedInPlace : (B : Type) (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
SizedInPlace B = ClassInPlace B sizes

-- 大きさを保ち、確保しない導出が計算する関数は、形ごとに一様で、どの大きさの領域の数も増やさない。
sized-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → SizedInPlace B σ τ f →
  Uniform σ τ f × ((n : ℕ) (v : ⟦ σ ⟧) → cellsOf n τ (f v) ≤ cellsOf n σ v)
sized-in-place = class-in-place _ sizes

-- 逆に、そのような関数には、それを計算する、大きさを保ち、確保しない導出がある。
-- `B` は何でもよいので、`borrow` を許しても、計算できる関数は増えない。
sized-in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  ((n : ℕ) (v : ⟦ σ ⟧) → cellsOf n τ (f v) ≤ cellsOf n σ v) → SizedInPlace B σ τ f
sized-in-place⁻ = class-in-place⁻ _ sizes

-- 大きさを保ち、確保しない導出の項は、どの割り当て器のもとでも、機械の上で確保せずに `f` を計算する。
sized-runs : {f : ⟦ σ ⟧ → ⟦ τ ⟧} (L : Allocator) → SizedInPlace B σ τ f → InPlace L σ τ f
sized-runs L (_ , d , _ , spec) = typed-in-place L d spec

-- 領域に入った機械整数を複製し、対にして一つの領域に入れる。
twice : ⟦ own u64 ⟧ → ⟦ own (prod u64 u64) ⟧
twice n = n , n

-- 大きさを問わなければ、一語の領域に対を入れ直せるので、確保しなくてよい。
twice-in-place : (L : Allocator) → InPlace L (own u64) (own (prod u64 u64)) twice
twice-in-place L = in-place⁻ L ((λ _ → var tt , var tt) , λ _ → refl) λ _ → ≤-refl

-- 大きさを保つなら、二語の領域が手元にないので、確保が要る。
twice-not-sized-in-place : ¬ SizedInPlace B (own u64) (own (prod u64 u64)) twice
twice-not-sized-in-place p = ¬-<-zero (sized-in-place p .snd 2 (fromℕ 0))

-- 内側の領域の中身に `1` を足すことは、大きさを保ち、`borrow` を使わずに、確保しないで計算できる。
addOne-sized-in-place :
  SizedInPlace ⊥ (own (own u64)) (own (own u64)) (λ n → eval add n (fromℕ 1))
addOne-sized-in-place =
  sized-in-place⁻ ((λ _ → binop add (var tt) (lit (fromℕ 1))) , λ _ → refl) λ _ _ → ≤-refl

-- 和は、枝を示す一語と、大きいほうの枝の大きさを使う。
-- だから、対を持つ二重の和は、四語の領域にちょうど入る。
tagged : ⟦ own (words 3) ⟧ → ⟦ own (sum u64 (sum (prod u64 u64) u64)) ⟧
tagged (_ , _ , p) = inr (inl p)

tagged-sized-in-place :
  SizedInPlace ⊥ (own (words 3)) (own (sum u64 (sum (prod u64 u64) u64))) tagged
tagged-sized-in-place = sized-in-place⁻
  ((λ _ → inr (inl (var (inr (inr (inl tt))) , var (inr (inr (inr tt)))))) , λ _ → refl)
  λ _ _ → ≤-refl

-- `own` の値は、指す先の大きさによらず一語である。
-- だから、外側の領域に、内側の対の一つ目を入れ直せる。
outer-fst-sized-in-place : SizedInPlace ⊥ (own (own (prod u64 u64))) (own u64) fst
outer-fst-sized-in-place =
  sized-in-place⁻ ((λ _ → var (inl tt)) , λ _ → refl) λ _ _ → ≤-k+ zero-≤
