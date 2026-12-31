-- 後方関数が分かれる関数の実行が、別々の二つの分離含意を残す場合。仮定を、ライフタイムごとの条件に弱めた形
--
-- `SplitCopy` の定理は、引数の型と結果の型の中の、参照の指す先の型が、どれも領域を持たないこと (`CopyRefs`) を仮定する。
-- ここでは、その仮定を、ライフタイムごとの条件に弱めた文を、予想として立てる。
-- 引数の型では `long` の参照、結果の型では `short` の参照の、指す先の型だけが、領域を持たないとする。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
--
-- 示したこと。
-- `owed-exact-at`。型の中の、ライフタイムが `ℓ` の参照の指す先の型が、どれも領域を持たなければ、
-- `ℓ` の終わりに返す述語を満たす断片は、あっても一つである。
-- `split-rest-at`。引数の型の `long` の参照と、結果の型の `short` の参照の、指す先の型が、どれも領域を持たないとする。
-- 結果の表現の断片と交わらない残りの断片が、入れ子の分離含意 (`ShortFirst`。`short` の終わりの分離含意を使うと、
-- `long` の終わりの分離含意が残る形) を、
-- ライフタイムごとの関数 `k` に分かれた後方関数の組について満たすなら、残りは、別々の二つの分離含意の分離積 (`Either`) を満たす。
-- `split-either-at`。同じ型の条件のもとで、関数 `f` と引数 `x` について、純粋な意味の後方関数の組が `k` に分かれるなら、
-- `f` の実行は、引数の表現から始めて、結果の表現と、別々の二つの分離含意を残す仕様 (`AfterAny`) を満たす。
-- 確保の回数は、ちょうど `cost f x` である。
--
-- 証明は、`SplitCopy` の証明の、`CopyRefs` を `CopyRefsAt` に取り替えたものである。
-- 参照一つについての補題 (`points-exact`、`points-apart`、`points-no-common`) は、`SplitCopy` のものを、そのまま使う。
--
-- `SplitCopy` の `CopyRefs` から、どちらのライフタイムの `CopyRefsAt` も出る (`copy-refs-at`)。
-- だから、`SplitCopy` の三つの予想 (`OwedExact`、`SplitRest`、`SplitEitherCopy`) は、ここの定理から出る
-- (`owed-exact-from-at`、`split-rest-from-at`、`split-either-copy-from-at`)。
--
-- 結果の型の側の条件について。
-- 結果の型の `long` の参照の指す先には、型の条件を付けていない。
-- しかし、`split-either-at` では、結果の値が、領域を持つ型を指す `long` の参照を持つ場合は、起こらない。
-- `CopyRefsAt long σ` のもとでは、どの関数と引数でも、結果の値の中に実際にある `long` の参照
-- (和では、値が選んだ枝の中のもの) の指す先の型は、領域を持たない (`result-long-copy`)。
-- だから、`split-either-at` が、結果の型の側で、`SplitCopy` の定理より広く扱うのは、
-- 和の、値が選んでいない枝の中の `long` の参照だけである。
-- 引数の型の側では、`short` の参照の指す先の型が、領域を持ってよい。モジュールの例は、どれも、こちらを使う。
--
-- 型の条件のない定理との関係。
-- 二つの条件を両方とも外した文 (`LifetimeOrder.SplitEither`) は、`LifetimeOrder.split-either` が示す。
-- 証明は、このモジュールの補題を使わない。
-- `SplitEitherAt` と `SplitCopy.SplitEitherCopy` は、`split-either` からも出る (`split-either-at-from`、`split-either-copy-from`)。
-- `LifetimeOrder.ExampleOwn` の関数の型は、`split-either-at` の型の条件を、引数の側でも、結果の側でも、満たさない (`ExampleOwnTypes`)。
--
-- 示していないこと。
-- `split-rest-at` の二つの条件の片方を外した文は、このモジュールでは、扱っていない。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopyAt (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Maybe using (Maybe; nothing; just; ¬nothing≡just)
open import Cubical.Data.Nat using (znots)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (u64; own; Copy; word64; toℕ; fromℕ)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep using (u64; own)
open import SankhataTheory.Machine word64 L using (module M)
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L using (hole-root)
open import SankhataTheory.Reference L using (Points)
open import SankhataTheory.FirstClass L using (place)
open import SankhataTheory.BothOrders using (apart-seq-all)
open import SankhataTheory.OneOrder using (Exact; NoCommon; one-apart-no-common)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either; rep-room; NoShort; split-either)
open import SankhataTheory.SplitCopy L using
  (CopyRefs; OwedExact; SplitRest; SplitEitherCopy; points-exact; points-apart; points-no-common;
   keep-left; left-nothing)

-- 型の中の、ライフタイムが `ℓ` の参照の指す先の型が、どれも領域を持たないこと。
-- ライフタイムの違う参照の指す先と、参照でない成分 (`val`) の型には、条件を付けない。
CopyRefsAt : Life → RTy → Type
CopyRefsAt _ (val _) = Unit
CopyRefsAt short (ref short a) = Copy a
CopyRefsAt long (ref long a) = Copy a
CopyRefsAt short (ref long _) = Unit
CopyRefsAt long (ref short _) = Unit
CopyRefsAt ℓ (σ ⊗ τ) = CopyRefsAt ℓ σ × CopyRefsAt ℓ τ
CopyRefsAt ℓ (σ ⊕ τ) = CopyRefsAt ℓ σ × CopyRefsAt ℓ τ
CopyRefsAt ℓ (box σ) = CopyRefsAt ℓ σ

-- 予想 1。ライフタイムが `ℓ` の参照の指す先の型が、どれも領域を持たなければ、
-- `ℓ` の終わりに返す述語を満たす断片は、あっても一つである。
OwedExactAt : Type
OwedExactAt = ∀ {σ} (ℓ : Life) → CopyRefsAt ℓ σ → (x : gives σ) (g : Where σ x) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 2。`SplitCopy.SplitRest` の仮定を、引数の型では `long`、結果の型では `short` の参照だけの条件に弱めた文。
SplitRestAt : Type
SplitRestAt = ∀ {σ τ} → CopyRefsAt long σ → CopyRefsAt short τ →
  (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) (k : Apart σ τ x y)
  (w' : Val) (a h : Heap Val) → Rep τ y g' w' a → Disjoint a h →
  ShortFirst σ τ x g y g' (λ q → k short q , k long) h → Either σ τ x g y g' k h

-- 予想 3。`SplitCopy.SplitEitherCopy` の仮定を、同じように弱めた文。
SplitEitherAt : Type
SplitEitherAt = ∀ {σ τ} → CopyRefsAt long σ → CopyRefsAt short τ →
  (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))

-- 予想 1 の証明。参照一つの場合は、`SplitCopy` の `points-exact` である。
owed-exact-at : OwedExactAt
owed-exact-at {val _} ℓ _ x g q ε ε = refl
owed-exact-at {ref short a} short c x (l , C) q o o' = points-exact c l C q o o'
owed-exact-at {ref long a} long c x (l , C) q o o' = points-exact c l C q o o'
owed-exact-at {ref short a} long c x (l , C) q ε ε = refl
owed-exact-at {ref long a} short c x (l , C) q ε ε = refl
owed-exact-at {σ ⊗ τ} ℓ (c , c') (x , y) (g , g') (q , q') (sep d o₁ o₂) (sep d' o₁' o₂') =
  cong₂ _∪_ (owed-exact-at {σ} ℓ c x g q o₁ o₁') (owed-exact-at {τ} ℓ c' y g' q' o₂ o₂')
owed-exact-at {σ ⊕ τ} ℓ (c , _) (inl x) g q o o' = owed-exact-at {σ} ℓ c x g q o o'
owed-exact-at {σ ⊕ τ} ℓ (_ , c) (inr y) g q o o' = owed-exact-at {τ} ℓ c y g q o o'
owed-exact-at {box σ} ℓ c x g q o o' = owed-exact-at {σ} ℓ c x g q o o'

-- `short` の参照の指す先の型が領域を持たなければ (`CopyRefsAt short σ`)、`short` の終わりに返す述語を満たす二つの断片
-- (返す値は、違ってよい) の片方と交わらない断片は、もう片方とも交わらない。
owed-apart-at : ∀ {σ} → CopyRefsAt short σ → (x : gives σ) (g : Where σ x) (q q' : owes σ x short)
  {p p' z : Heap Val} → Owed σ x g short q p → Owed σ x g short q' p' → Disjoint p z → Disjoint p' z
owed-apart-at {val _} _ x g q q' {z = z} ε ε _ = disjoint-empty-left z
owed-apart-at {ref short a} c x (l , C) q q' o o' dz = points-apart c l C o o' dz
owed-apart-at {ref long a} c x (l , C) q q' {z = z} ε ε _ = disjoint-empty-left z
owed-apart-at {σ ⊗ τ} (c , c') (x , y) (g , g') (q₁ , q₂) (q₁' , q₂') (sep d o₁ o₂) (sep d' o₁' o₂') dz =
  let (d₁ , d₂) = disjoint-union-left-inv dz
  in disjoint-union-left (owed-apart-at {σ} c x g q₁ q₁' o₁ o₁' d₁) (owed-apart-at {τ} c' y g' q₂ q₂' o₂ o₂' d₂)
owed-apart-at {σ ⊕ τ} (c , _) (inl x) g q q' o o' dz = owed-apart-at {σ} c x g q q' o o' dz
owed-apart-at {σ ⊕ τ} (_ , c) (inr y) g q q' o o' dz = owed-apart-at {τ} c y g q q' o o' dz
owed-apart-at {box σ} c x g q q' o o' dz = owed-apart-at {σ} c x g q q' o o' dz

-- `short` の参照の指す先の型が領域を持たず (`CopyRefsAt short τ`)、`short` の終わりに返す述語を満たす断片が、
-- どれかの返す値について一つあれば、返す断片のすべてに、同じ中身で入っている番地は、ない。
owed-no-common-at : ∀ {τ} → CopyRefsAt short τ → (y : gives τ) (g' : Where τ y) (q₀ : owes τ y short)
  {p₀ : Heap Val} → Owed τ y g' short q₀ p₀ → NoCommon (λ q → Owed τ y g' short q)
owed-no-common-at {val _} _ y g' q₀ ε ad w f = ¬nothing≡just (f tt ∅ ε)
owed-no-common-at {ref short a} c y (l , C) q₀ o ad w f = points-no-common c l C o ad w f
owed-no-common-at {ref long a} c y (l , C) q₀ ε ad w f = ¬nothing≡just (f tt ∅ ε)
owed-no-common-at {σ ⊗ τ} (c , c') (x , y) (g , g') (q₁ , q₂) (sep {h₁ = p₁} {h₂ = p₂} d o₁ o₂) ad w f =
  go (p₂ ad) refl
  where
  go : (m : Maybe Val) → p₂ ad ≡ m → ⊥
  go nothing e₂ = owed-no-common-at {σ} c x g q₁ o₁ ad w λ q p o →
    keep-left (f (q , q₂) (p ∪ p₂) (sep (owed-apart-at {σ} c x g q₁ q o₁ o d) o o₂)) e₂
  go (just v) e₂ = owed-no-common-at {τ} c' y g' q₂ o₂ ad w λ q p o →
    subst (λ m → orElse m (p ad) ≡ just w) (left-nothing (d ad) e₂)
      (f (q₁ , q) (p₁ ∪ p)
        (sep (disjoint-sym (owed-apart-at {τ} c' y g' q₂ q o₂ o (disjoint-sym d))) o₁ o))
owed-no-common-at {σ ⊕ τ} (c , _) (inl x) g q₀ o ad w f = owed-no-common-at {σ} c x g q₀ o ad w f
owed-no-common-at {σ ⊕ τ} (_ , c) (inr y) g q₀ o ad w f = owed-no-common-at {τ} c y g q₀ o ad w f
owed-no-common-at {box σ} c x g q₀ o ad w f = owed-no-common-at {σ} c x g q₀ o ad w f

-- 予想 2 の証明。言語によらない補題 `one-apart-no-common` に、上の三つを渡す。
-- `CopyRefsAt long σ` は、`long` の終わりに引数の側へ返す述語が、断片を一つに決めることにだけ使う。
-- `CopyRefsAt short τ` は、`short` の終わりに結果の側から返す断片についての、二つの補題にだけ使う。
split-rest-at : SplitRestAt
split-rest-at {σ} {τ} cσ cτ x g y g' k w' a h rep dah seq =
  let (p₀ , r₀ , P₀ , R₀ , dpr , sp , sr) = rep-room τ y g' rep
      q₀ = unchanged τ y short
      j₀ = unchanged τ y long
  in one-apart-no-common
       (λ q → Owed τ y g' short q) (λ q → Owed σ x g short (k short q))
       (λ q' → Owed τ y g' long q') (λ q' → Owed σ x g long (k long q'))
       h q₀ p₀ j₀ r₀ P₀
       (owed-no-common-at {τ} cτ y g' q₀ P₀)
       (λ q p o → disjoint-sym (owed-apart-at {τ} cτ y g' q₀ q P₀ o (disjoint-subset sp dah)) ,
                  owed-apart-at {τ} cτ y g' q₀ q P₀ o dpr)
       R₀ (disjoint-sym (disjoint-subset sr dah))
       (owed-exact-at {σ} long cσ x g (k long j₀))
       seq

-- 実行のあとの述語 (`After`) の中の、残りの断片に、`split-rest-at` を当てる。
after-any-at : ∀ {σ τ} → CopyRefsAt long σ → CopyRefsAt short τ → (x : gives σ) (g : Where σ x)
  (y : gives τ) (k : Apart σ τ x y) (w' : Val) →
  After σ τ x g (y , λ q → k short q , k long) w' ⊢ AfterAny σ τ x g (y , k) w'
after-any-at {σ} {τ} cσ cτ x g y k w' (after {g' = g'} (sep d rep seq)) =
  after (sep d rep (split-rest-at {σ} {τ} cσ cτ x g y g' k w' _ _ rep d seq))

-- 予想 3 の証明。前からある定理 `runs` の事後条件を、上の補題で言い換える。
split-either-at : SplitEitherAt
split-either-at {σ} {τ} cσ cτ f x k e g w =
  triple-conseq (λ r → r) (runs f x g w) λ w' m →
    after-any-at {σ} {τ} cσ cτ x g (⟦ f ⟧ᶠ x .fst) k w'
      (subst (λ b → After σ τ x g b w' _) (λ i → ⟦ f ⟧ᶠ x .fst , λ q → e q i) m)

-- `SplitCopy` の条件から、どちらのライフタイムの条件も出る。
copy-refs-at : ∀ {σ} (ℓ : Life) → CopyRefs σ → CopyRefsAt ℓ σ
copy-refs-at {val _} ℓ _ = tt
copy-refs-at {ref short a} short c = c
copy-refs-at {ref long a} long c = c
copy-refs-at {ref long a} short c = tt
copy-refs-at {ref short a} long c = tt
copy-refs-at {σ ⊗ τ} ℓ (c , c') = copy-refs-at {σ} ℓ c , copy-refs-at {τ} ℓ c'
copy-refs-at {σ ⊕ τ} ℓ (c , c') = copy-refs-at {σ} ℓ c , copy-refs-at {τ} ℓ c'
copy-refs-at {box σ} ℓ c = copy-refs-at {σ} ℓ c

-- だから、`SplitCopy` の三つの予想は、このモジュールの定理から出る。
owed-exact-from-at : OwedExact
owed-exact-from-at {σ} c x g ℓ q = owed-exact-at {σ} ℓ (copy-refs-at {σ} ℓ c) x g q

split-rest-from-at : SplitRest
split-rest-from-at {σ} {τ} cσ cτ =
  split-rest-at {σ} {τ} (copy-refs-at {σ} long cσ) (copy-refs-at {τ} short cτ)

split-either-copy-from-at : SplitEitherCopy
split-either-copy-from-at {σ} {τ} cσ cτ =
  split-either-at {σ} {τ} (copy-refs-at {σ} long cσ) (copy-refs-at {τ} short cτ)

-- 結果の型の側の条件について。
-- 値の中に実際にある `long` の参照の指す先の型が、どれも領域を持たないこと。
-- 和では、値が選んだ枝だけを見る。`CopyRefsAt long` は、値が選んでいない枝にも、条件を課す。
LongCopy : (σ : RTy) → gives σ → Type
LongCopy (val _) _ = Unit
LongCopy (ref short _) _ = Unit
LongCopy (ref long a) _ = Copy a
LongCopy (σ ⊗ τ) (x , y) = LongCopy σ x × LongCopy τ y
LongCopy (σ ⊕ τ) (inl x) = LongCopy σ x
LongCopy (σ ⊕ τ) (inr y) = LongCopy τ y
LongCopy (box σ) x = LongCopy σ x

-- `CopyRefsAt long σ` なら、`σ` のどの値も、これを満たす。
long-copy : ∀ σ → CopyRefsAt long σ → (x : gives σ) → LongCopy σ x
long-copy (val _) _ _ = tt
long-copy (ref short _) _ _ = tt
long-copy (ref long _) c _ = c
long-copy (σ ⊗ τ) (c , c') (x , y) = long-copy σ c x , long-copy τ c' y
long-copy (σ ⊕ τ) (c , _) (inl x) = long-copy σ c x
long-copy (σ ⊕ τ) (_ , c) (inr y) = long-copy τ c y
long-copy (box σ) c x = long-copy σ c x

-- 関数の純粋な意味は、これを保つ。はじめに、部品 (`Prim`) の場合。
keeps-long-copyᵖ : ∀ {σ τ} (p : Prim σ τ) (x : gives σ) → LongCopy σ x → LongCopy τ (⟦ p ⟧ᵖ x .fst)
keeps-long-copyᵖ (tm _ _) _ _ = tt
keeps-long-copyᵖ idf _ c = c
keeps-long-copyᵖ swap (_ , _) (c , c') = c' , c
keeps-long-copyᵖ assoc ((_ , _) , _) ((c , c') , c'') = c , c' , c''
keeps-long-copyᵖ join _ _ = tt
keeps-long-copyᵖ split _ _ = tt , tt
keeps-long-copyᵖ left _ c = c
keeps-long-copyᵖ right _ c = c
keeps-long-copyᵖ dist (inl _ , _) c = c
keeps-long-copyᵖ dist (inr _ , _) c = c
keeps-long-copyᵖ test (inl _) _ = tt
keeps-long-copyᵖ test (inr _) _ = tt
keeps-long-copyᵖ (drop _) (_ , _) (_ , c) = c
keeps-long-copyᵖ new _ c = c
keeps-long-copyᵖ take _ c = c
keeps-long-copyᵖ (exchange {ℓ = short}) (_ , _) _ = tt , tt
keeps-long-copyᵖ (exchange {ℓ = long}) (_ , _) (c , _) = c , tt
keeps-long-copyᵖ end (_ , _) (_ , c) = c
keeps-long-copyᵖ (toFst {ℓ = short}) (_ , _) _ = tt
keeps-long-copyᵖ (toFst {ℓ = long}) (_ , _) c = c .fst
keeps-long-copyᵖ (toSnd {ℓ = short}) (_ , _) _ = tt
keeps-long-copyᵖ (toSnd {ℓ = long}) (_ , _) c = c .snd
keeps-long-copyᵖ (toOwn {ℓ = short}) _ _ = tt
keeps-long-copyᵖ (toOwn {ℓ = long}) _ c = ⊥.rec c
keeps-long-copyᵖ (toSum {ℓ = short}) (inl _) _ = tt
keeps-long-copyᵖ (toSum {ℓ = short}) (inr _) _ = tt
keeps-long-copyᵖ (toSum {ℓ = long}) (inl _) c = c .fst
keeps-long-copyᵖ (toSum {ℓ = long}) (inr _) c = c .snd
keeps-long-copyᵖ (both {ℓ = short}) _ _ = tt , tt
keeps-long-copyᵖ (both {ℓ = long}) _ c = ⊥.rec (c .fst)

keeps-long-copy : ∀ {σ τ} (f : Fn σ τ) (x : gives σ) → LongCopy σ x → LongCopy τ (⟦ f ⟧ᶠ x .fst)
keeps-long-copy (prim p) x c = keeps-long-copyᵖ p x c
keeps-long-copy (f ⨾ f') x c = keeps-long-copy f' (⟦ f ⟧ᶠ x .fst) (keeps-long-copy f x c)
keeps-long-copy (first f) (x , _) (c , c') = keeps-long-copy f x c , c'
keeps-long-copy (branch f _) (inl x) c = keeps-long-copy f x c
keeps-long-copy (branch _ f) (inr y) c = keeps-long-copy f y c
keeps-long-copy shorten _ _ = tt
keeps-long-copy (lend _) (_ , _) _ = tt , tt

-- だから、`split-either-at` の一つ目の型の条件のもとでは、どの関数と引数でも、
-- 結果の値の中に実際にある `long` の参照の指す先の型は、領域を持たない。
-- 結果の型の `long` の参照の指す先には、型の条件を付けていないが、
-- 領域を持つ型を指す `long` の参照が、結果の値の中にある場合は、`split-either-at` の範囲に入らない。
result-long-copy : ∀ {σ τ} → CopyRefsAt long σ → (f : Fn σ τ) (x : gives σ) → LongCopy τ (⟦ f ⟧ᶠ x .fst)
result-long-copy {σ} c f x = keeps-long-copy f x (long-copy σ c x)

-- 例。引数の型 `ref long u64 ⊗ (ref short (own u64) ⊗ ref short u64)` は、`short` の参照の指す先の型が領域を持つので、
-- `SplitCopy` の `CopyRefs` を満たさない。`CopyRefsAt long` は、満たす。
-- 関数 `f₀` は、`long` の参照を `short` として借り直して、すぐに終え (`ended`)、次に、領域を指す `short` の参照を終えて、
-- 残った `short` の参照を返す。
-- 値、場所、始めの値は、何でもよい。
module ExampleAt (x : ⟦ u64 ⟧) (y : ⟦ own u64 ⟧) (z : ⟦ u64 ⟧)
    (g : Where (ref long u64 ⊗ (ref short (own u64) ⊗ ref short u64)) (x , y , z)) (w : Val) where
  σ₀ : RTy
  σ₀ = ref long u64 ⊗ (ref short (own u64) ⊗ ref short u64)

  not-copy : CopyRefs σ₀ → ⊥
  not-copy c = c .snd .fst

  -- `owed-exact-at` を当てる。`long` の終わりに返す述語を満たす断片は、あっても一つである。
  exact-long : (q : owes σ₀ (x , y , z) long) → Exact (Owed σ₀ (x , y , z) g long q)
  exact-long q = owed-exact-at {σ = σ₀} long (tt , tt , tt) (x , y , z) g q

  f₀ : Fn σ₀ (ref short u64)
  f₀ = ended {a = u64} {σ = ref short (own u64) ⊗ ref short u64} ⨾
    prim (end {ℓ = short} {a = own u64} {σ = ref short u64})

  -- `split-either-at` を当てる。`f₀` の実行は、結果の表現と、別々の二つの分離含意を残す仕様 (`AfterAny`) を満たす。
  -- ただし、この仕様は、下の `either-old` のとおり、前からある定理からも出る。
  either : CountedTriple 0 (Rep σ₀ (x , y , z) g w) (exec f₀ w)
    (AfterAny σ₀ (ref short u64) (x , y , z) g (z , λ ℓ q → keep long ℓ x , keep short ℓ y , q))
  either = split-either-at {σ = σ₀} {τ = ref short u64} (tt , tt , tt) tt f₀ (x , y , z)
    (λ ℓ q → keep long ℓ x , keep short ℓ y , q) (λ _ → refl) g w

  -- `f₀` の実行は、二つの参照を、`shorten` なしで順に終える関数 `f₁` の実行と同じである (`ended-exec`)。
  -- `f₁` には、前からある定理 `plain-runs` が当たる。だから、`either` の仕様は、`split-either-at` を使わずに出る。
  f₁ : Fn σ₀ (ref short u64)
  f₁ = prim (end {ℓ = long} {a = u64} {σ = ref short (own u64) ⊗ ref short u64}) ⨾
    prim (end {ℓ = short} {a = own u64} {σ = ref short u64})

  either-old : CountedTriple 0 (Rep σ₀ (x , y , z) g w) (exec f₀ w)
    (AfterAny σ₀ (ref short u64) (x , y , z) g (z , λ ℓ q → keep long ℓ x , keep short ℓ y , q))
  either-old =
    subst (λ m → CountedTriple 0 (Rep σ₀ (x , y , z) g w)
        (M._>>=_ m (exec (prim (end {ℓ = short} {a = own u64} {σ = ref short u64}))))
        (AfterAny σ₀ (ref short u64) (x , y , z) g (z , λ ℓ q → keep long ℓ x , keep short ℓ y , q)))
      (sym (ended-exec {a = u64} {σ = ref short (own u64) ⊗ ref short u64} w))
      (plain-runs f₁ (tt , tt) (x , y , z) .snd .snd g w)

-- 例。前からある四つの定理が、そのままでは当たらない関数に、`split-either-at` を当てる。
-- 関数 `f₂` は、和の左の枝では `long` の参照を `short` に借り直し (`shorten`)、右の枝では何もせず、
-- そのあと、領域を指す `short` の参照を終えて、残った `short` の参照を返す。
-- `f₂` は `Plain` でなく (`not-plain`)、結果の型は `short` の参照を含み (`has-short`)、
-- 引数の型は `SplitCopy` の `CopyRefs` を満たさない (`not-copy`)。
-- だから、`plain-runs`、`long-only-either`、`split-either-copy` は、`f₂` については、仮定が満たされない。
-- `ended-any` は、別の関数 `ended` についての文である。
-- 右の枝 (`inr`) の引数については、後方関数の組が分かれ、`split-either-at` が当たる (`either`)。
-- ただし、同じ仕様は、`split-either-at` を使わずに出る (`either-old`)。
-- 引数の表現を開くと、実行は、右の枝だけを取り出した関数 `f₃` の実行と同じになる。
-- `f₃` には、前からある定理 `plain-runs` が当たる。
-- 左の枝 (`inl`) の引数では、`shorten` が動く。そこでは、等式を満たす `k` は、ない (`no-split-inl`)。
-- 後方関数の組が分かれるかどうかは、関数だけでは決まらず、引数にも依る。
module ExampleBranch where
  σ₂ : RTy
  σ₂ = (ref long u64 ⊕ ref short u64) ⊗ ref short (own u64)

  f₂ : Fn σ₂ (ref short u64)
  f₂ = first (branch (shorten {a = u64}) (prim idf)) ⨾ prim swap ⨾
    prim (end {ℓ = short} {a = own u64} {σ = ref short u64})

  not-plain : Plain f₂ → ⊥
  not-plain p = p .fst .fst .fst

  has-short : NoShort (ref short u64) → ⊥
  has-short n = n

  not-copy : CopyRefs σ₂ → ⊥
  not-copy c = c .snd

  -- 値、場所、始めの値は、何でもよい。
  either : (y : ⟦ own u64 ⟧) (z : ⟦ u64 ⟧) (g : Where σ₂ (inr z , y)) (w : Val) →
    CountedTriple 0 (Rep σ₂ (inr z , y) g w) (exec f₂ w)
      (AfterAny σ₂ (ref short u64) (inr z , y) g (z , λ ℓ q → q , keep short ℓ y))
  either y z g w = split-either-at {σ = σ₂} {τ = ref short u64} ((tt , tt) , tt) tt f₂ (inr z , y)
    (λ ℓ q → q , keep short ℓ y) (λ _ → refl) g w

  -- 右の枝だけを取り出した関数。引数の型から、和を外してある。`shorten` は、ない。
  f₃ : Fn (ref short u64 ⊗ ref short (own u64)) (ref short u64)
  f₃ = prim (swap {σ = ref short u64} {τ = ref short (own u64)}) ⨾
    prim (end {ℓ = short} {a = own u64} {σ = ref short u64})

  -- `either` と同じ仕様を、`split-either-at` を使わずに導く。
  either-old : (y : ⟦ own u64 ⟧) (z : ⟦ u64 ⟧) (g : Where σ₂ (inr z , y)) (w : Val) →
    CountedTriple 0 (Rep σ₂ (inr z , y) g w) (exec f₂ w)
      (AfterAny σ₂ (ref short u64) (inr z , y) g (z , λ ℓ q → q , keep short ℓ y))
  either-old y z g _ = counted λ where
    h fr s (pair (sep d (inr r) r')) →
      triple-conseq (λ p → p) (plain-runs f₃ (tt , tt) (z , y) .snd .snd g _)
        (λ _ → λ { (after t) → after t }) .spec h fr s (pair (sep d r r'))

  -- 同じ関数の、左の枝の引数 `inl x`。`long` の後方関数が、`short` の終わりに渡された値をそのまま返すので、
  -- 等式を満たす `k` は、ない。
  no-split-inl : (y : ⟦ own u64 ⟧) (x : ⟦ u64 ⟧) (k : Apart σ₂ (ref short u64) (inl x , y) x) →
    ((q : ⟦ u64 ⟧) → ⟦ f₂ ⟧ᶠ (inl x , y) .snd q ≡ (k short q , k long)) → ⊥
  no-split-inl y x k e =
    znots (cong toℕ (cong (λ b → b .snd tt .fst) (e (fromℕ 0)) ∙ sym (cong (λ b → b .snd tt .fst) (e (fromℕ 1)))))

-- 例。`split-rest-at` の仮定は、二つの分離含意の両方が、空でない断片を持つ形で、同時に満たせる。
-- 引数の型は、`u64` を指す `long` の参照と、領域を指す `short` の参照の組で、`SplitCopy` の `CopyRefs` を満たさない。
-- 結果は、`u64` を指す `short` の参照で、番地 2 の領域を指す。結果の表現の断片は、番地 2 の領域である。
-- 残りは、二つの部分からなる。
-- 一つ目 (`h₁`) は、領域を指す参照の指す先 (番地 1 の領域) である。中身は、番地 2 を指す。
-- 番地 2 の領域を受け取ると、引数が `short` の終わりに返す断片になる (`short-wand`)。
-- 二つ目 (`h₂`) は、`long` の参照の指す先 (番地 3 の領域) である。
-- そのままで、引数が `long` の終わりに返す断片である (`long-wand`)。
-- 入れ子の分離含意 (`seq`) は、この二つの分離積 (`either₀`) から、前からある補題 `apart-seq-all` で作る。
-- だから、結論 (`apart`) は、`either₀` と同じ文である。この例は、定理が新しいことを導く例ではない。
module ExampleRestAt (x y : ⟦ u64 ⟧) where
  σ₁ : RTy
  σ₁ = ref long u64 ⊗ ref short (own u64)

  not-copy : CopyRefs σ₁ → ⊥
  not-copy c = c .snd

  g₁ : Where σ₁ (x , y)
  g₁ = ((3 , []) , (λ w → w) , hole-root) , ((1 , []) , (λ w → w) , hole-root)

  g₂ : Where (ref short u64) y
  g₂ = (2 , []) , (λ w → w) , hole-root

  k₁ : Apart σ₁ (ref short u64) (x , y) y
  k₁ short q = tt , q
  k₁ long _ = x , tt

  h₁ h₂ rest : Heap Val
  h₁ = single 1 (addr 2)
  h₂ = single 3 (int x) ∪ ∅
  rest = h₁ ∪ h₂

  short-wand : (all λ q → Owed (ref short u64) y g₂ short q −∗ Owed σ₁ (x , y) g₁ short (k₁ short q)) h₁
  short-wand q d (_ , sep d' pts (u64 ε)) =
    emp-sep⁻ (addr 2 , sep d pts (own (sep d' pts (u64 ε))))

  long-wand : (all λ q' → Owed (ref short u64) y g₂ long q' −∗ Owed σ₁ (x , y) g₁ long (k₁ long q')) h₂
  long-wand _ _ ε =
    sep (disjoint-empty-right h₂) (int x , sep (disjoint-empty-right _) pts (u64 ε)) ε

  either₀ : Either σ₁ (ref short u64) (x , y) g₁ y g₂ k₁ rest
  either₀ = sep (disjoint-single-left {h = h₂} {a = 1} {w = addr 2} refl) short-wand long-wand

  seq : ShortFirst σ₁ (ref short u64) (x , y) g₁ y g₂ (λ q → k₁ short q , k₁ long) rest
  seq = apart-seq-all {P = Owed (ref short u64) y g₂ short} {Q = λ q → Owed σ₁ (x , y) g₁ short (k₁ short q)}
    {R = Owed (ref short u64) y g₂ long} {S = λ j → Owed σ₁ (x , y) g₁ long (k₁ long j)} either₀

  cell : Heap Val
  cell = single 2 (int y) ∪ ∅

  holds : Points (2 , []) ((λ w → w) , hole-root) u64 y cell
  holds = int y , sep (disjoint-empty-right _) pts (u64 ε)

  cell-apart : Disjoint cell rest
  cell-apart = disjoint-union-left (disjoint-single-left {h = rest} {a = 2} {w = int y} refl)
    (disjoint-empty-left rest)

  apart : Either σ₁ (ref short u64) (x , y) g₁ y g₂ k₁ rest
  apart = split-rest-at {σ = σ₁} {τ = ref short u64} (tt , tt) tt (x , y) g₁ y g₂ k₁
    (place (2 , [])) cell rest (ref holds) cell-apart seq

-- 型の条件のない定理 `LifetimeOrder.split-either` との関係。
-- 型の条件を付けた二つの予想の型は、`split-either` からも出る。型の条件は、使わない。
split-either-at-from : SplitEitherAt
split-either-at-from _ _ = split-either

split-either-copy-from : SplitEitherCopy
split-either-copy-from _ _ = split-either

-- `LifetimeOrder.ExampleOwn` の関数の型は、`split-either-at` の型の条件を、引数の側でも、結果の側でも、満たさない。
module ExampleOwnTypes where
  not-copy-long : CopyRefsAt long (ref long (own u64) ⊗ ref short (own u64)) → ⊥
  not-copy-long c = c .fst

  not-copy-short : CopyRefsAt short (ref short (own u64)) → ⊥
  not-copy-short c = c
