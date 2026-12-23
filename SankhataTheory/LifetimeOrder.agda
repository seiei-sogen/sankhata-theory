-- 二つのライフタイムを終える順
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、関数の実行が残す断片の、三つの仕様を比べる。
--
-- - `short`、`long` の順に使える (`ShortFirst`)。
-- - `long`、`short` の順に使える (`LongFirst`)。
-- - 別々に使える (`Either`)。
--
-- どれも、結果の表現を除いた残りの断片についての述語である。
-- `TwoLifetimes` の `After`、`AfterRev`、`AfterAny` の中で、結果の表現の隣にある述語と、同じものである。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
open import SankhataTheory.Allocator

module SankhataTheory.LifetimeOrder (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (word64)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Machine word64 L using (M)
open import SankhataTheory.Triple L
open import SankhataTheory.BothOrders using (Room)
open import SankhataTheory.TwoLifetimes L

private variable
  σ τ : RTy

-- 結果の表現を除いた残りが、`short`、`long` の順に使える。`After` の中の、結果の表現の隣にある述語である。
ShortFirst : (σ τ : RTy) (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) →
  Back σ τ x y → HProp Val
ShortFirst σ τ x g y g' k = all λ q → Owed τ y g' short q −∗
  Owed σ x g short (k q .fst) ∗ all λ q' → Owed τ y g' long q' −∗ Owed σ x g long (k q .snd q')

-- `long`、`short` の順に使える。`AfterRev` の中の述語である。
LongFirst : (σ τ : RTy) (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) →
  BackRev σ τ x y → HProp Val
LongFirst σ τ x g y g' k = all λ q → Owed τ y g' long q −∗
  Owed σ x g long (k q .fst) ∗ all λ q' → Owed τ y g' short q' −∗ Owed σ x g short (k q .snd q')

-- 別々に使える。`AfterAny` の中の述語である。
Either : (σ τ : RTy) (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) →
  Apart σ τ x y → HProp Val
Either σ τ x g y g' k =
  (all λ q → Owed τ y g' short q −∗ Owed σ x g short (k short q)) ∗
  (all λ q → Owed τ y g' long q −∗ Owed σ x g long (k long q))

-- 二つの順の後方関数から、ライフタイムごとの後方関数を作る。
-- `short` の後方関数は、`long` を先に終える順の組から、`long` に値 `j` を渡して取る。
-- `long` の後方関数は、`short` を先に終える順の組から、`short` に値 `i` を渡して取る。
pick : {x : gives σ} {y : gives τ} → Back σ τ x y → BackRev σ τ x y →
  owes τ y short → owes τ y long → Apart σ τ x y
pick k k' i j short q = k' j .snd q
pick k k' i j long q = k i .snd q

-- 予想 8。両方の順に使える残りは、余地のある値の組 `i`、`j` が一つあれば、別々に使える。
BothEither : Type
BothEither = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (h : Heap Val)
  (i : owes τ y short) (j : owes τ y long) →
  Room (Owed τ y g' short i) (Owed τ y g' long j) h →
  ShortFirst σ τ x g y g' k h → LongFirst σ τ x g y g' k' h →
  Either σ τ x g y g' (pick {σ = σ} {τ = τ} k k' i j) h

-- 予想 9。両方の順に使える残りでは、余地のある値の組 `i`、`j` について、二つの順の後方関数が、同じ値を返す。
BothSplit : Type
BothSplit = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (h : Heap Val)
  (i : owes τ y short) (j : owes τ y long) →
  Room (Owed τ y g' short i) (Owed τ y g' long j) h →
  ShortFirst σ τ x g y g' k h → LongFirst σ τ x g y g' k' h →
  (k i .fst ≡ k' j .snd i) × (k i .snd j ≡ k' j .fst)

-- 予想 10。純粋な意味の後方関数が分かれる関数は、実行が、別々の二つの分離含意を残す。
SplitEither : Type
SplitEither = ∀ {σ τ} (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))

-- 予想 11。残りの断片が、`short`、`long` の順の仕様と、別々に使える仕様を、どちらも満たすなら、
-- 余地のある値の組 `i`、`j` について、順の仕様の後方関数は、別々の仕様の後方関数と同じ値を返す。
EitherSplit : Type
EitherSplit = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y)
  (k : Back σ τ x y) (k' : Apart σ τ x y) (h : Heap Val)
  (i : owes τ y short) (j : owes τ y long) →
  Room (Owed τ y g' short i) (Owed τ y g' long j) h →
  ShortFirst σ τ x g y g' k h → Either σ τ x g y g' k' h →
  (k i .fst ≡ k' short i) × (k i .snd j ≡ k' long j)

-- 型が、`short` の参照を含まない。
NoShort : RTy → Type
NoShort (val _) = Unit
NoShort (ref short _) = ⊥
NoShort (ref long _) = Unit
NoShort (σ ⊗ τ) = NoShort σ × NoShort τ
NoShort (σ ⊕ τ) = NoShort σ × NoShort τ
NoShort (box σ) = NoShort σ

-- 予想 12。結果の型が `short` の参照を含まなければ、どの関数も、
-- 純粋な意味の後方関数がライフタイムごとの後方関数に分かれ、実行が、別々の二つの分離含意を残す。
LongOnlyEither : Type
LongOnlyEither = ∀ {σ τ} → NoShort τ → (f : Fn σ τ) (x : gives σ) →
  Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) ×
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))

-- 予想 13。実行のあとの断片が、同じ結果の値 `w'` について、`short`、`long` の順の仕様 (`After`) と、
-- `long`、`short` の順の仕様 (`AfterRev`) を、どちらも満たすなら、別々の二つの分離含意の仕様 (`AfterAny`) を満たす。
-- 余地は、仮定しない。結果の中の参照の場所も、二つの仕様で同じだとは、仮定しない。
-- 後方関数は、二つの順の後方関数から、中身を変えずに返した場合 (`unchanged`) の値で作る。
BothAny : Type
BothAny = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (w' : Val) (h : Heap Val) →
  After σ τ x g (y , k) w' h → AfterRev σ τ x g (y , k') w' h →
  AfterAny σ τ x g
    (y , pick {σ = σ} {τ = τ} k k' (unchanged τ y short) (unchanged τ y long)) w' h

-- 予想 14。同じ仮定のもとで、中身を変えずに返した場合について、二つの順の後方関数は、同じ値を返す。
BothBack : Type
BothBack = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (w' : Val) (h : Heap Val) →
  After σ τ x g (y , k) w' h → AfterRev σ τ x g (y , k') w' h →
  (k (unchanged τ y short) .fst ≡ k' (unchanged τ y long) .snd (unchanged τ y short)) ×
  (k (unchanged τ y short) .snd (unchanged τ y long) ≡ k' (unchanged τ y long) .fst)

-- 予想 15。機械の計算 `m` が、同じ事前条件 `P` から、二つの順の仕様を、どちらも満たすなら、
-- 別々の二つの分離含意の仕様も満たす。`m` は、関数の実行でなくてもよい。
BothRuns : Type₁
BothRuns = ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (P : HProp Val) (m : M Val) (n n' : ℕ) →
  CountedTriple n P m (After σ τ x g (y , k)) →
  CountedTriple n' P m (AfterRev σ τ x g (y , k')) →
  CountedTriple n P m (AfterAny σ τ x g
    (y , pick {σ = σ} {τ = τ} k k' (unchanged τ y short) (unchanged τ y long)))
