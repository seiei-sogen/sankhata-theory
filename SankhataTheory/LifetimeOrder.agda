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
--
-- 示したこと。
-- 余地 (`BothOrders` の `Room`) とは、二つのライフタイムの終わりに返す断片を、残りの断片とも、互いにも、交わらないように取れることをいう。
--
-- - `both-either`。両方の順に使える残りは、余地のある値の組が一つあれば、別々に使える。
-- - `both-split`。そのとき、その値の組について、二つの順の後方関数は、同じ値を返す。
-- - `either-split`。`short`、`long` の順に使えて、別々にも使える残りでは、余地のある値の組について、
--   順の後方関数は、別々の後方関数と同じ値を返す。
-- - `long-only-either`。結果の型が `short` の参照を含まなければ (`NoShort`)、どの関数の実行も、
--   別々の二つの分離含意の仕様 (`AfterAny`) を満たす。
-- - `both-any`。同じ結果の値と同じ断片について、`After` と `AfterRev` がどちらも成り立てば、`AfterAny` が成り立つ。
--   余地は、結果の表現から取れるので、仮定しない。
-- - `both-back`。そのとき、中身を変えずに返した場合について、二つの順の後方関数は、同じ値を返す。
-- - `both-runs`。機械の計算が、同じ事前条件から、`After` と `AfterRev` をどちらも満たすなら、`AfterAny` も満たす。
--
-- - `split-either`。関数 `f` と引数 `x` について、純粋な意味の後方関数の組が、ライフタイムごとの関数 `k` に分かれるなら、
--   `f` の実行は、引数の表現から始めて、ちょうど `cost f x` 回だけ確保し、
--   結果の表現と、`k` についての別々の二つの分離含意を残す (`AfterAny`)。型の条件は、ない。
--   後方関数の組が分かれるなら、結果の値に、借り直した印の付いた参照は残っていない (`Reborrowed.splits-clean`)。
--   そのとき、実行は、別々の二つの分離含意を残す (`TaggedRuns.clean-either`)。
--
-- 示していないこと。
-- `split-either` の逆向き (実行が `AfterAny` を満たすなら、後方関数の組が分かれる) は、扱っていない。
open import SankhataTheory.Allocator

module SankhataTheory.LifetimeOrder (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Maybe using (nothing; just-inj)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (u64; own; word64; fromℕ)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; R-precise)
open import SankhataTheory.Machine word64 L using (M; heap; ok-inj-val; ok-inj-mem)
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L using (At; hole-root)
open import SankhataTheory.Reference L using (Around; Points)
open import SankhataTheory.FirstClass L using (place; unpath; unpath-path)
open import SankhataTheory.BothOrders
  using (Room; unsep; unemp; apart-seq-all; both-apart-all; split-disjoint; split-meet;
    resplit-room; resplit-meet)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.Reborrowed L using (Splits; clean-splits; splits-clean)
open import SankhataTheory.TaggedRuns L using (clean-either)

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
-- この仮定のもとでは、`short` の終わりに渡す値が一つしかないので、後方関数は、どれも、形の上で分かれる。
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

-- ここから、証明。

-- 場所の表現は、一つのヒープの部分の上で、最後の中身も、断片も、一つに決まる。
points-injective : ∀ {a} (l : Place) (C : Around l) {q q' : ⟦ a ⟧} {h₁ h₂ H : Heap Val} →
  Points l C a q h₁ → Points l C a q' h₂ → h₁ ⊆ H → h₂ ⊆ H → (q ≡ q') × (h₁ ≡ h₂)
points-injective {a = a} (p , o) (C , hC) {q' = q'} (w , sep d pts r) (w' , sep d' pts r') s s' =
  let (s₁ , s₂) = union-subset-inv d s
      (s₁' , s₂') = union-subset-inv d' s'
      eC = just-inj (C w) (C w') (sym (single-subset-inv {a = p} s₁) ∙ single-subset-inv s₁')
      e = cong fst (just-inj _ _ (sym (hC .filled w) ∙ cong (focusAt o) eC ∙ hC .filled w'))
      (eq , ek) = R-precise r (subst (λ u → R a q' u _) (sym e) r') s₂ s₂'
  in eq , cong₂ (λ u k → single p (C u) ∪ k) e ek

-- ライフタイムの終わりに返す断片も、同じである。返す値も、断片も、一つに決まる。
owed-injective : (σ : RTy) (x : gives σ) (g : Where σ x) (ℓ : Life) {q q' : owes σ x ℓ}
  {h₁ h₂ H : Heap Val} →
  Owed σ x g ℓ q h₁ → Owed σ x g ℓ q' h₂ → h₁ ⊆ H → h₂ ⊆ H → (q ≡ q') × (h₁ ≡ h₂)
owed-injective (val _) x g ℓ ε ε _ _ = refl , refl
owed-injective (ref short a) x (l , C) short o o' s s' = points-injective l C o o' s s'
owed-injective (ref long a) x (l , C) long o o' s s' = points-injective l C o o' s s'
owed-injective (ref short a) x (l , C) long ε ε _ _ = refl , refl
owed-injective (ref long a) x (l , C) short ε ε _ _ = refl , refl
owed-injective (σ ⊗ τ) (x , y) (g , g') ℓ (sep d o₁ o₂) (sep d' o₁' o₂') s s' =
  let (s₁ , s₂) = union-subset-inv d s
      (s₁' , s₂') = union-subset-inv d' s'
      (e₁ , k₁) = owed-injective σ x g ℓ o₁ o₁' s₁ s₁'
      (e₂ , k₂) = owed-injective τ y g' ℓ o₂ o₂' s₂ s₂'
  in cong₂ _,_ e₁ e₂ , cong₂ _∪_ k₁ k₂
owed-injective (σ ⊕ τ) (inl x) g ℓ o o' s s' = owed-injective σ x g ℓ o o' s s'
owed-injective (σ ⊕ τ) (inr y) g ℓ o o' s s' = owed-injective τ y g ℓ o o' s s'
owed-injective (box σ) x g ℓ o o' s s' = owed-injective σ x g ℓ o o' s s'

-- 予想 8 の証明。`BothOrders` の `both-apart-all` に、`Owed` を入れる。
both-either : BothEither
both-either {σ} {τ} x g y g' k k' h i j room H₁ H₂ =
  both-apart-all (Owed τ y g' short) (Owed τ y g' long)
    (λ i → Owed σ x g short (k i .fst)) (λ i j → Owed σ x g long (k i .snd j))
    (λ j → Owed σ x g long (k' j .fst)) (λ j i → Owed σ x g short (k' j .snd i))
    h i j (λ o o' s s' → owed-injective σ x g short o o' s s' .snd) room H₁ H₂

-- 予想 9 の証明。
both-split : BothSplit
both-split {σ} {τ} x g y g' k k' h i j (p₀ , r₀ , Pp , Rr , dpr , dhp , dhr) H₁ H₂ =
  let (q , r′ , dqr , e₁ , Qq , W₁) = unsep (H₁ i dhp Pp)
      (s , t , dst , e₂ , Ss , W₂) = unsep (H₂ j dhr Rr)
      (_ , q⊆ , tp⊆) = split-meet dpr dhp dhr dqr e₁ dst e₂
      (v₁ , eq) = owed-injective σ x g short Qq
        (W₂ i (split-disjoint dpr dhp dhr dqr e₁ dst e₂) Pp) q⊆ tp⊆
      (s⊆ , rr⊆) = resplit-meet dpr dhp dhr dqr e₁ dst e₂ eq
      (v₂ , _) = owed-injective σ x g long Ss
        (W₁ j (resplit-room dpr dhp dhr dqr e₁ dst e₂ eq) Rr) s⊆ rr⊆
  in v₁ , sym v₂

-- 別々に使える残りは、`long`、`short` の順にも使える。
either-long : ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y)
  (k : Apart σ τ x y) →
  Either σ τ x g y g' k ⊢ LongFirst σ τ x g y g' (λ j → k long j , k short)
either-long {σ} {τ} x g y g' k e =
  apart-seq-all {P = Owed τ y g' long} {Q = λ j → Owed σ x g long (k long j)}
    {R = Owed τ y g' short} {S = λ i → Owed σ x g short (k short i)} (sep-comm e)

-- 予想 11 の証明。
either-split : EitherSplit
either-split {σ} {τ} x g y g' k k' h i j room H₁ E =
  both-split {σ = σ} {τ = τ} x g y g' k (λ j → k' long j , k' short) h i j room H₁
    (either-long {σ = σ} {τ = τ} x g y g' k' E)

-- `short` の参照を含まない型の値は、`short` の終わりに、何も返さない。
no-short : ∀ τ → NoShort τ → (y : gives τ) → owes τ y short
no-short (val _) _ _ = tt
no-short (ref long _) _ _ = tt
no-short (σ ⊗ τ) (n , n') (x , y) = no-short σ n x , no-short τ n' y
no-short (σ ⊕ τ) (n , n') (inl x) = no-short σ n x
no-short (σ ⊕ τ) (n , n') (inr y) = no-short τ n' y
no-short (box σ) n x = no-short σ n x

no-short-unique : ∀ τ (n : NoShort τ) (y : gives τ) (q : owes τ y short) → q ≡ no-short τ n y
no-short-unique (val _) _ _ _ = refl
no-short-unique (ref long _) _ _ _ = refl
no-short-unique (σ ⊗ τ) (n , n') (x , y) (q , q') =
  cong₂ _,_ (no-short-unique σ n x q) (no-short-unique τ n' y q')
no-short-unique (σ ⊕ τ) (n , n') (inl x) q = no-short-unique σ n x q
no-short-unique (σ ⊕ τ) (n , n') (inr y) q = no-short-unique τ n' y q
no-short-unique (box σ) n x q = no-short-unique σ n x q

-- 返す断片は、空である。
no-short-owed : ∀ τ (n : NoShort τ) (y : gives τ) (g' : Where τ y) →
  Owed τ y g' short (no-short τ n y) ∅
no-short-owed (val _) _ _ _ = ε
no-short-owed (ref long _) _ _ (l , C) = ε
no-short-owed (σ ⊗ τ) (n , n') (x , y) (g , g') =
  sep (disjoint-empty-left ∅) (no-short-owed σ n x g) (no-short-owed τ n' y g')
no-short-owed (σ ⊕ τ) (n , n') (inl x) g = no-short-owed σ n x g
no-short-owed (σ ⊕ τ) (n , n') (inr y) g = no-short-owed τ n' y g
no-short-owed (box σ) n x g = no-short-owed σ n x g

no-short-empty : ∀ τ (n : NoShort τ) (y : gives τ) (g' : Where τ y) {q : owes τ y short} →
  Owed τ y g' short q ⊢ emp
no-short-empty (val _) _ _ _ o = o
no-short-empty (ref long _) _ _ (l , C) o = o
no-short-empty (σ ⊗ τ) (n , n') (x , y) (g , g') (sep d o o') =
  emp-union (no-short-empty σ n x g o) (no-short-empty τ n' y g' o')
no-short-empty (σ ⊕ τ) (n , n') (inl x) g o = no-short-empty σ n x g o
no-short-empty (σ ⊕ τ) (n , n') (inr y) g o = no-short-empty τ n' y g o
no-short-empty (box σ) n x g o = no-short-empty σ n x g o

-- 予想 12 の証明。`runs` の残す二段の分離含意の一段目に、空の断片を渡す。
long-only-either : LongOnlyEither
long-only-either {σ} {τ} n f x = k , (λ q → cong b (no-short-unique τ n y q)) ,
  λ g w → triple-conseq (λ r → r) (runs f x g w) λ _ → conv g
  where
  y : gives τ
  y = ⟦ f ⟧ᶠ x .fst
  b : Back σ τ x y
  b = ⟦ f ⟧ᶠ x .snd
  u : owes τ y short
  u = no-short τ n y
  k : Apart σ τ x y
  k short _ = b u .fst
  k long = b u .snd
  apart : (g : Where σ x) (g' : Where τ y) →
    ShortFirst σ τ x g y g' b ⊢ Either σ τ x g y g' k
  apart g g' {h} W =
    sep-mono
      (λ {h₁} o q {h'} d p → subst (Owed σ x g short (b u .fst))
        (sym (cong (h₁ ∪_) (unemp (no-short-empty τ n y g' p)) ∙ union-empty h₁)) o)
      (λ z → z)
      (subst (Owed σ x g short (b u .fst) ∗ all λ q' → Owed τ y g' long q' −∗ Owed σ x g long (b u .snd q'))
        (union-empty h) (W u (disjoint-empty-right h) (no-short-owed τ n y g')))
  conv : (g : Where σ x) {w' : Val} → After σ τ x g (y , b) w' ⊢ AfterAny σ τ x g (y , k) w'
  conv g (after {g' = g'} r) = after (sep-mono (λ z → z) (apart g g') r)

-- ここから、予想 13 から 15 の証明。

-- 場所を表す機械の値は、場所を一つに決める。
place-injective : {l l' : Place} → place l ≡ place l' → l ≡ l'
place-injective {p , o} {p' , o'} e =
  cong₂ _,_ (cong (λ { (pair (addr q) _) → q ; _ → p }) e)
    (just-inj _ _ (sym (unpath-path o) ∙
      cong (λ { (pair _ u) → unpath u ; _ → nothing }) e ∙ unpath-path o'))

-- 参照の表現から、機械の値と、場所の表現を取り出す。
unref : ∀ {ℓ a} {x : ⟦ a ⟧} {l : Place} {C : Around l} {w : Val} {h : Heap Val} →
  Rep (ref ℓ a) x (l , C) w h → (w ≡ place l) × Points l C a x h
unref (ref o) = refl , o

-- 同じアドレスと同じ道の二つの場所の表現は、一つのヒープの部分の上で、断片も、まわりの値の作り方も、同じである。
at-agree : ∀ {a} {y : ⟦ a ⟧} {p₁ p₂ : Addr} {o₁ o₂ : Offset} {C₁ C₂ : Val → Val}
  {a₁ a₂ H : Heap Val} → Hole o₁ C₁ → Hole o₂ C₂ → p₁ ≡ p₂ → o₁ ≡ o₂ →
  At p₁ C₁ a y a₁ → At p₂ C₂ a y a₂ → a₁ ⊆ H → a₂ ⊆ H → (a₁ ≡ a₂) × (C₁ ≡ C₂)
at-agree {a = a} {y = y} {p₁ = p₁} {H = H} hC₁ hC₂ ep eo
    (w₁ , sep d₁ pts r₁) (w₂ , sep {h₂ = k₂} d₂ pts r₂) s₁ s₂ =
  let (s₁a , s₁b) = union-subset-inv d₁ s₁
      (s₂a , s₂b) = union-subset-inv d₂ s₂
      eCw = just-inj _ _ (sym (single-subset-inv {a = p₁} s₁a) ∙ cong H ep ∙ single-subset-inv s₂a)
      ej = just-inj _ _ (sym (hC₁ .filled w₁) ∙ cong₂ focusAt eo eCw ∙ hC₂ .filled w₂)
      (_ , ek) = R-precise r₁ (subst (λ u → R a y u k₂) (sym (cong fst ej)) r₂) s₁b s₂b
  in (λ i → single (ep i) (eCw i) ∪ ek i) , cong snd ej

-- 同じ機械の値が、同じ値を表すなら、一つのヒープの部分の上で、表現の断片は一つに決まる。
-- 参照の場所の取り方が違っていても、ライフタイムの終わりに返す述語は同じである。
rep-agree : (τ : RTy) (y : gives τ) (g₁ g₂ : Where τ y) {w' : Val} {a₁ a₂ H : Heap Val} →
  Rep τ y g₁ w' a₁ → Rep τ y g₂ w' a₂ → a₁ ⊆ H → a₂ ⊆ H →
  (a₁ ≡ a₂) × ((ℓ : Life) → Owed τ y g₁ ℓ ≡ Owed τ y g₂ ℓ)
rep-agree (val a) y _ _ (val r₁) (val r₂) s₁ s₂ = R-precise r₁ r₂ s₁ s₂ .snd , λ _ → refl
rep-agree (ref ℓ a) y ((p₁ , o₁) , (C₁ , hC₁)) ((p₂ , o₂) , (C₂ , hC₂)) r₁ r₂ s₁ s₂ =
  let (e₁ , t₁) = unref r₁
      (e₂ , t₂) = unref r₂
      el = place-injective (sym e₁ ∙ e₂)
      (ea , eC) = at-agree hC₁ hC₂ (cong fst el) (cong snd el) t₁ t₂ s₁ s₂
  in ea , λ ℓ' → cong (atP ℓ ℓ') (λ i → At (el i .fst) (eC i) a)
rep-agree (σ ⊗ τ) (x , y) (g₁ , g₁') (g₂ , g₂') (pair (sep d₁ r₁ r₁')) (pair (sep d₂ r₂ r₂')) s₁ s₂ =
  let (s₁a , s₁b) = union-subset-inv d₁ s₁
      (s₂a , s₂b) = union-subset-inv d₂ s₂
      (ea , eo) = rep-agree σ x g₁ g₂ r₁ r₂ s₁a s₂a
      (ea' , eo') = rep-agree τ y g₁' g₂' r₁' r₂' s₁b s₂b
  in cong₂ _∪_ ea ea' , λ ℓ i q → eo ℓ i (q .fst) ∗ eo' ℓ i (q .snd)
rep-agree (σ ⊕ τ) (inl x) g₁ g₂ (inl r₁) (inl r₂) s₁ s₂ = rep-agree σ x g₁ g₂ r₁ r₂ s₁ s₂
rep-agree (σ ⊕ τ) (inr y) g₁ g₂ (inr r₁) (inr r₂) s₁ s₂ = rep-agree τ y g₁ g₂ r₁ r₂ s₁ s₂
rep-agree (box σ) x g₁ g₂ (box {p = p} (sep d₁ pts r₁)) (box (sep {h₂ = k₂} d₂ pts r₂)) s₁ s₂ =
  let (s₁a , s₁b) = union-subset-inv d₁ s₁
      (s₂a , s₂b) = union-subset-inv d₂ s₂
      e = just-inj _ _ (sym (single-subset-inv {a = p} s₁a) ∙ single-subset-inv s₂a)
      (ea , eo) = rep-agree σ x g₁ g₂ r₁ (subst (λ u → Rep σ x g₂ u k₂) (sym e) r₂) s₁b s₂b
  in cong₂ (λ u k → single p u ∪ k) e ea , eo

-- 表現の断片の中に、中身を変えずに返す断片が、ライフタイムごとに、交わらずに入っている。
rep-room : (τ : RTy) (y : gives τ) (g' : Where τ y) {w' : Val} {a : Heap Val} → Rep τ y g' w' a →
  Σ[ p ∈ Heap Val ] Σ[ r ∈ Heap Val ]
    Owed τ y g' short (unchanged τ y short) p × Owed τ y g' long (unchanged τ y long) r ×
    Disjoint p r × (p ⊆ a) × (r ⊆ a)
rep-room (val _) y _ {a = a} _ =
  ∅ , ∅ , ε , ε , disjoint-empty-left ∅ , empty-subset a , empty-subset a
rep-room (ref short _) y (l , C) {a = a} (ref o) =
  a , ∅ , o , ε , disjoint-empty-right a , subset-refl a , empty-subset a
rep-room (ref long _) y (l , C) {a = a} (ref o) =
  ∅ , a , ε , o , disjoint-empty-left a , empty-subset a , subset-refl a
rep-room (σ ⊗ τ) (x , y) (g , g') (pair (sep {h₁ = a₁} {h₂ = a₂} d r r')) =
  let (p₁ , r₁ , P₁ , R₁ , d₁ , sp₁ , sr₁) = rep-room σ x g r
      (p₂ , r₂ , P₂ , R₂ , d₂ , sp₂ , sr₂) = rep-room τ y g' r'
      sl = subset-union-left a₁ a₂
      sr = subset-union-right d
  in p₁ ∪ p₂ , r₁ ∪ r₂ ,
     sep (disjoint-subsets sp₁ sp₂ d) P₁ P₂ , sep (disjoint-subsets sr₁ sr₂ d) R₁ R₂ ,
     disjoint-union-left
       (disjoint-union-right d₁ (disjoint-subsets sp₁ sr₂ d))
       (disjoint-union-right (disjoint-sym (disjoint-subsets sr₁ sp₂ d)) d₂) ,
     union-subset (subset-trans sp₁ sl) (subset-trans sp₂ sr) ,
     union-subset (subset-trans sr₁ sl) (subset-trans sr₂ sr)
rep-room (σ ⊕ τ) (inl x) g (inl r) = rep-room σ x g r
rep-room (σ ⊕ τ) (inr y) g (inr r) = rep-room τ y g r
rep-room (box σ) x g (box (sep d pts r)) =
  let (p , q , P , Q , dpq , sp , sq) = rep-room σ x g r
      s = subset-union-right d
  in p , q , P , Q , dpq , subset-trans sp s , subset-trans sq s

-- 二つの順の仕様を満たす断片は、結果の表現と残りに、一通りに分かれる。
-- 残りは、両方の順に使え、中身を変えずに返す値の組について、余地がある。
both-rest : ∀ {σ τ} (x : gives σ) (g : Where σ x) (y : gives τ)
  (k : Back σ τ x y) (k' : BackRev σ τ x y) (w' : Val) (h : Heap Val) →
  After σ τ x g (y , k) w' h → AfterRev σ τ x g (y , k') w' h →
  Σ[ g' ∈ Where τ y ] Σ[ a ∈ Heap Val ] Σ[ b ∈ Heap Val ]
    Disjoint a b × (h ≡ a ∪ b) × Rep τ y g' w' a ×
    ShortFirst σ τ x g y g' k b × LongFirst σ τ x g y g' k' b ×
    Room (Owed τ y g' short (unchanged τ y short)) (Owed τ y g' long (unchanged τ y long)) b
both-rest {σ} {τ} x g y k k' w' _
    (after {g' = g₁} (sep {h₁ = a₁} {h₂ = b₁} d₁ r₁ S)) (after {g' = g₂} H₂) =
  let (a₂ , b₂ , d₂ , e₂ , r₂ , L₂) = unsep H₂
      (ea , eo) = rep-agree τ y g₁ g₂ r₁ r₂ (subset-union-left a₁ b₁)
        (subst (a₂ ⊆_) (sym e₂) (subset-union-left a₂ b₂))
      eb = union-cancel (subst (λ u → Disjoint u b₂) (sym ea) d₂) d₁ (cong (_∪ b₂) ea ∙ sym e₂)
      L = subst2 (λ (O : (ℓ : Life) → owes τ y ℓ → HProp Val) u →
            (all λ q → O long q −∗ Owed σ x g long (k' q .fst) ∗
              all λ q' → O short q' −∗ Owed σ x g short (k' q .snd q')) u)
          (sym (funExt eo)) eb L₂
      (p , r , P , Rr , dpr , sp , sr) = rep-room τ y g₁ r₁
  in g₁ , a₁ , b₁ , d₁ , refl , r₁ , S , L ,
     (p , r , P , Rr , dpr , disjoint-sym (disjoint-subset sp d₁) , disjoint-sym (disjoint-subset sr d₁))

-- 予想 13 の証明。残りに、予想 8 を使う。
both-any : BothAny
both-any {σ} {τ} x g y k k' w' h A B =
  let (g' , a , b , d , e , r , S , L , room) = both-rest {σ = σ} {τ = τ} x g y k k' w' h A B
  in subst (AfterAny σ τ x g
        (y , pick {σ = σ} {τ = τ} k k' (unchanged τ y short) (unchanged τ y long)) w')
      (sym e)
      (after (sep d r (both-either {σ = σ} {τ = τ} x g y g' k k' b
        (unchanged τ y short) (unchanged τ y long) room S L)))

-- 予想 14 の証明。残りに、予想 9 を使う。
both-back : BothBack
both-back {σ} {τ} x g y k k' w' h A B =
  let (g' , a , b , d , e , r , S , L , room) = both-rest {σ = σ} {τ = τ} x g y k k' w' h A B
  in both-split {σ = σ} {τ = τ} x g y g' k k' b
       (unchanged τ y short) (unchanged τ y long) room S L

-- 予想 15 の証明。同じ計算の二つの三つ組は、同じ結果の値と、同じ断片を返す。
both-runs : BothRuns
both-runs {σ} {τ} x g y k k' P m n n' T₁ T₂ .spec h f s p d v =
  let (a , h₁ , s₁ , e₁ , d₁ , v₁ , q₁ , c₁) = T₁ .spec h f s p d v
      (a' , h₂ , s₂ , e₂ , d₂ , v₂ , q₂ , _) = T₂ .spec h f s p d v
      e = sym e₁ ∙ e₂
      eh = union-cancel-right d₂ d₁ (sym (cong heap (ok-inj-mem e)))
      q₂' = subst2 (AfterRev σ τ x g (y , k')) (sym (ok-inj-val e)) eh q₂
  in a , h₁ , s₁ , e₁ , d₁ , v₁ , both-any {σ = σ} {τ = τ} x g y k k' a h₁ q₁ q₂' , c₁

-- 予想 10 の証明。
-- 後方関数の組が分かれるなら、結果の値に、借り直した印の付いた参照は残っていない (`splits-clean`)。
-- だから、`clean-either` が当たる。
split-either : SplitEither
split-either f x k e = clean-either f x (splits-clean f x (k , e)) k e

-- ここから、例。

-- 例。`overwrite` は、`lend` の外に `shorten` があるので、`plain-runs` を当てられない。
-- 結果の型が参照を含まないので、`long-only-either` が、別々の二つの分離含意の仕様を与える。確保は一度もしない。
_ : (x v : ⟦ u64 ⟧) (g : Where (ref long u64 ⊗ val u64) (x , v)) (w : Val) →
  CountedTriple 0 (Rep (ref long u64 ⊗ val u64) (x , v) g w) (exec (overwrite {a = u64}) w)
    (AfterAny (ref long u64 ⊗ val u64) (val u64) (x , v) g
      (x , long-only-either tt (overwrite {a = u64}) (x , v) .fst))
_ = λ x v → long-only-either tt overwrite (x , v) .snd .snd

-- `long` の参照が最後に返す値は、書き込んだ値である。
_ : ∀ {x v : ⟦ u64 ⟧} → long-only-either tt (overwrite {a = u64}) (x , v) .fst long tt ≡ (v , tt)
_ = refl

private
  module Example where
    σ₀ τ₀ : RTy
    σ₀ = ref short u64 ⊗ ref long u64
    τ₀ = ref long u64 ⊗ ref short u64

    -- 例。`short` の参照と `long` の参照を入れ替える関数は、二つの順の仕様を、どちらも満たす。
    -- `both-runs` は、その二つから、別々の二つの分離含意の仕様を取り出す。後方関数は、入れ替えである。
    module _ (x : ⟦ u64 ⟧ × ⟦ u64 ⟧) (g : Where σ₀ x) (w : Val) where
      y₀ : gives τ₀
      y₀ = x .snd , x .fst

      k₀ : Apart σ₀ τ₀ x y₀
      k₀ _ (q , p) = p , q

      runs-any : CountedTriple 0 (Rep σ₀ x g w)
        (exec (prim (swap {σ = ref short u64} {τ = ref long u64})) w) (AfterAny σ₀ τ₀ x g (y₀ , k₀))
      runs-any = plain-runs (prim swap) tt x .snd .snd g w

      _ : CountedTriple 0 (Rep σ₀ x g w)
        (exec (prim (swap {σ = ref short u64} {τ = ref long u64})) w) (AfterAny σ₀ τ₀ x g (y₀ , k₀))
      _ = subst (λ k → CountedTriple 0 (Rep σ₀ x g w)
            (exec (prim (swap {σ = ref short u64} {τ = ref long u64})) w)
            (AfterAny σ₀ τ₀ x g (y₀ , k)))
          (funExt λ { short → refl ; long → refl })
          (both-runs {σ = σ₀} {τ = τ₀} x g y₀ (λ q → k₀ short q , k₀ long) (λ q → k₀ long q , k₀ short)
            _ _ 0 0
            (triple-conseq (λ r → r) runs-any (λ _ → any-after))
            (triple-conseq (λ r → r) runs-any (λ _ → any-rev)))

    -- 例。番地 0 の領域を指す `long` の参照を、そのまま返したあとの断片。
    -- 結果の表現は、番地 0 の領域である。残りは空で、返された断片を、そのまま返す。
    z : ⟦ u64 ⟧
    z = fromℕ 0

    g₀ : Where (ref long u64) z
    g₀ = (0 , []) , (λ w → w) , hole-root

    cell : Points (0 , []) ((λ w → w) , hole-root) u64 z (single 0 (int z) ∪ ∅)
    cell = int z , sep (disjoint-empty-right _) pts (u64 ε)

    rest : Either (ref long u64) (ref long u64) z g₀ z g₀ (λ _ q → q) (∅ ∪ ∅)
    rest = sep (disjoint-empty-left ∅) (λ _ _ o → o) (λ _ _ o → o)

    frag : AfterAny (ref long u64) (ref long u64) z g₀ (z , λ _ q → q) (place (0 , []))
      ((single 0 (int z) ∪ ∅) ∪ (∅ ∪ ∅))
    frag = after {g' = g₀} (sep (disjoint-empty-right _) (ref cell) rest)

    -- この断片は、二つの順の仕様を、どちらも満たす。予想 13 と 14 の仮定である。
    short-first : After (ref long u64) (ref long u64) z g₀ (z , λ q → q , λ q' → q')
      (place (0 , [])) ((single 0 (int z) ∪ ∅) ∪ (∅ ∪ ∅))
    short-first = any-after frag

    long-first : AfterRev (ref long u64) (ref long u64) z g₀ (z , λ q → q , λ q' → q')
      (place (0 , [])) ((single 0 (int z) ∪ ∅) ∪ (∅ ∪ ∅))
    long-first = any-rev frag

    -- `both-any` は、別々の二つの分離含意の仕様を返す。
    _ : AfterAny (ref long u64) (ref long u64) z g₀ (z , λ { short q → q ; long q → q })
      (place (0 , [])) ((single 0 (int z) ∪ ∅) ∪ (∅ ∪ ∅))
    _ = subst (λ k → AfterAny (ref long u64) (ref long u64) z g₀ (z , k) (place (0 , []))
            ((single 0 (int z) ∪ ∅) ∪ (∅ ∪ ∅)))
          (funExt λ { short → refl ; long → refl })
          (both-any {σ = ref long u64} {τ = ref long u64} z g₀ z (λ q → q , λ q' → q')
            (λ q → q , λ q' → q') _ _ short-first long-first)

    -- `both-back` の言う等式。`long` の参照が返す値は、どちらの順でも、もとの中身である。
    _ : (tt ≡ tt) × (z ≡ z)
    _ = both-back {σ = ref long u64} {τ = ref long u64} z g₀ z (λ q → q , λ q' → q')
          (λ q → q , λ q' → q') _ _ short-first long-first

    -- 例。`short` の参照と `long` の参照を一つずつ持つ対を、そのまま返したあとの、残りの断片。
    -- `short` の参照は番地 0 の領域を、`long` の参照は番地 1 の領域を指す。残りは空で、返された断片を、そのまま返す。
    σ₁ : RTy
    σ₁ = ref short u64 ⊗ ref long u64

    x₁ : gives σ₁
    x₁ = z , z

    g₁ : Where σ₁ x₁
    g₁ = ((0 , []) , (λ w → w) , hole-root) , ((1 , []) , (λ w → w) , hole-root)

    -- ライフタイムの終わりに渡す値は、もとの中身と違う。
    i₁ j₁ : ⟦ u64 ⟧
    i₁ = fromℕ 5
    j₁ = fromℕ 7

    rest₁ : Either σ₁ σ₁ x₁ g₁ x₁ g₁ (λ _ q → q) (∅ ∪ ∅)
    rest₁ = sep (disjoint-empty-left ∅) (λ _ _ o → o) (λ _ _ o → o)

    -- 残りの断片には、余地がある。`short` の終わりに番地 0 の領域を、`long` の終わりに番地 1 の領域を返せる。
    room₁ : Room (Owed σ₁ x₁ g₁ short (i₁ , tt)) (Owed σ₁ x₁ g₁ long (tt , j₁)) (∅ ∪ ∅)
    room₁ = (single 0 (int i₁) ∪ ∅) ∪ ∅ , ∅ ∪ (single 1 (int j₁) ∪ ∅) ,
      sep (disjoint-empty-right _) (int i₁ , sep (disjoint-empty-right _) pts (u64 ε)) ε ,
      sep (disjoint-empty-left _) ε (int j₁ , sep (disjoint-empty-right _) pts (u64 ε)) ,
      disjoint-union-left
        (disjoint-union-left
          (disjoint-single-left {h = ∅ ∪ (single 1 (int j₁) ∪ ∅)} {a = 0} {w = int i₁} refl)
          (disjoint-empty-left _))
        (disjoint-empty-left _) ,
      disjoint-empty-left _ , disjoint-empty-left _

    -- 残りの断片は、どちらの順にも使える。
    short-rest : ShortFirst σ₁ σ₁ x₁ g₁ x₁ g₁ (λ q → q , λ q' → q') (∅ ∪ ∅)
    short-rest =
      apart-seq-all {P = Owed σ₁ x₁ g₁ short} {Q = λ q → Owed σ₁ x₁ g₁ short q}
        {R = Owed σ₁ x₁ g₁ long} {S = λ q → Owed σ₁ x₁ g₁ long q} rest₁

    long-rest : LongFirst σ₁ σ₁ x₁ g₁ x₁ g₁ (λ q → q , λ q' → q') (∅ ∪ ∅)
    long-rest = either-long {σ = σ₁} {τ = σ₁} x₁ g₁ x₁ g₁ (λ _ q → q) rest₁

    -- 予想 8、9、11 を、残りの断片に当てる。
    _ : Either σ₁ σ₁ x₁ g₁ x₁ g₁
      (pick {σ = σ₁} {τ = σ₁} {x = x₁} {y = x₁}
        (λ q → q , λ q' → q') (λ q → q , λ q' → q') (i₁ , tt) (tt , j₁))
      (∅ ∪ ∅)
    _ = both-either {σ = σ₁} {τ = σ₁} x₁ g₁ x₁ g₁ (λ q → q , λ q' → q')
          (λ q → q , λ q' → q') (∅ ∪ ∅) (i₁ , tt) (tt , j₁) room₁ short-rest long-rest

    _ : ((i₁ , tt) ≡ (i₁ , tt)) × ((tt , j₁) ≡ (tt , j₁))
    _ = both-split {σ = σ₁} {τ = σ₁} x₁ g₁ x₁ g₁ (λ q → q , λ q' → q')
          (λ q → q , λ q' → q') (∅ ∪ ∅) (i₁ , tt) (tt , j₁) room₁ short-rest long-rest

    _ : ((i₁ , tt) ≡ (i₁ , tt)) × ((tt , j₁) ≡ (tt , j₁))
    _ = either-split {σ = σ₁} {τ = σ₁} x₁ g₁ x₁ g₁ (λ q → q , λ q' → q')
          (λ _ q → q) (∅ ∪ ∅) (i₁ , tt) (tt , j₁) room₁ short-rest rest₁

-- 例。予想 10 の定理 `split-either` を当てる。
-- `long` の参照を借り直し、領域に入れ、取り出してから、使い終える。もとから `short` の参照を返す。
-- 参照の指す先の型は、どれも、領域を持つ `own u64` である。
module ExampleOwn where
  f : Fn (ref long (own u64) ⊗ ref short (own u64)) (ref short (own u64))
  f = first (shorten ⨾ prim new ⨾ prim take) ⨾ prim end

  -- `lend` の外に `shorten` があるので、`Plain` でない。結果の型は、`short` の参照を含む。
  -- だから、`plain-runs` と `long-only-either` は、この関数については、仮定が満たされない。
  -- ただし、下の `either` と同じ仕様は、`shorten` を外した関数についての `plain-runs` からも出る
  -- (使い捨てのファイルで確かめた。このリポジトリには入れていない)。この例は、`split-either` でなければ出ない仕様の例ではない。
  not-plain : Plain f → ⊥
  not-plain p = p .fst .fst .fst

  has-short : NoShort (ref short (own u64)) → ⊥
  has-short n = n

  -- 結果の値に、借り直した印の付いた参照は残らない。後方関数の組は分かれる。
  splits : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → Splits f v
  splits v = clean-splits f v tt

  -- 実行は、領域を一つ確保し、別々の二つの分離含意を残す。値、場所、始めの値は、何でもよい。
  either : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧)
    (g : Where (ref long (own u64) ⊗ ref short (own u64)) v) (w : Val) →
    CountedTriple 1 (Rep (ref long (own u64) ⊗ ref short (own u64)) v g w) (exec f w)
      (AfterAny (ref long (own u64) ⊗ ref short (own u64)) (ref short (own u64)) v g
        (v .snd , splits v .fst))
  either v = split-either f v (splits v .fst) (splits v .snd)

  -- 分かれた後方関数は、`short` の参照に、返された値を返し、`long` の参照に、もとの中身を返す。
  _ : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) (q : ⟦ u64 ⟧) → splits v .fst short q ≡ (tt , q)
  _ = λ _ _ → refl

  _ : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → splits v .fst long tt ≡ (v .fst , tt)
  _ = λ _ → refl

-- 例。`lend` を含む関数に、`split-either` を当てる。
-- はじめに、領域の中身を貸して、貸した先で使い終える。そのあと、`long` の参照を借り直して、使い終える。
-- もとから `short` の参照は、結果に残る。
-- この例の `either` と同じ仕様も、`shorten` を外した関数についての `plain-runs` から出る
-- (使い捨てのファイルで確かめた。このリポジトリには入れていない)。
module ExampleLend where
  A B : RTy
  A = (val (own u64) ⊗ val u64) ⊗ (ref long (own u64) ⊗ ref short (own u64))
  B = ref short (own u64) ⊗ (val (own u64) ⊗ val u64)

  f : Fn A B
  f = first (lend (prim (end {ℓ = short}))) ⨾ prim swap ⨾ first (first shorten ⨾ prim end)

  splits : (v : gives A) → Splits f v
  splits v = clean-splits f v (tt , tt , tt)

  either : (v : gives A) (g : Where A v) (w : Val) →
    CountedTriple 0 (Rep A v g w) (exec f w) (AfterAny A B v g (⟦ f ⟧ᶠ v .fst , splits v .fst))
  either v = split-either f v (splits v .fst) (splits v .snd)

  -- `long` の終わりには、`long` の参照に、もとの中身が返る。
  _ : (v : gives A) → splits v .fst long (tt , tt , tt) .snd .fst ≡ v .snd .fst
  _ = λ _ → refl
