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
-- 示していないこと。
-- 二つの条件の片方を外した文は、このモジュールでは、扱っていない。
-- 二つの条件を両方とも外した文 (`LifetimeOrder.SplitEither`) も、扱っていない。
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
open import SankhataTheory.FirstClass L using (place)
open import SankhataTheory.OneOrder using (Exact; NoCommon; one-apart-no-common)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either; rep-room; NoShort)
open import SankhataTheory.SplitCopy L using
  (CopyRefs; OwedExact; SplitRest; SplitEitherCopy; points-exact; points-apart; points-no-common;
   keep-left; left-nothing; module ExampleExact)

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
-- 引数は、右の枝 (`inr`) の値である。後方関数の組は、この引数については、分かれる。
-- `f₂` は `Plain` でなく (`not-plain`)、結果の型は `short` の参照を含み (`has-short`)、
-- 引数の型は `SplitCopy` の `CopyRefs` を満たさない (`not-copy`)。
-- だから、`plain-runs`、`long-only-either`、`split-either-copy` は、仮定が満たされない。
-- `ended-any` は、別の関数 `ended` についての文である。
-- この仕様が、別の導き方 (たとえば、右の枝だけを取り出した関数に書き換える導き方) で出るかどうかは、確かめていない。
-- 左の枝 (`inl`) の引数では、`shorten` が動く。そこでは、等式を満たす `k` は、ない (`no-split-inl`)。
-- 後方関数の組が分かれるかどうかは、関数だけでは決まらず、引数にも依る。
module ExampleBranch (y : ⟦ own u64 ⟧) (z : ⟦ u64 ⟧)
    (g : Where ((ref long u64 ⊕ ref short u64) ⊗ ref short (own u64)) (inr z , y)) (w : Val) where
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

  either : CountedTriple 0 (Rep σ₂ (inr z , y) g w) (exec f₂ w)
    (AfterAny σ₂ (ref short u64) (inr z , y) g (z , λ ℓ q → q , keep short ℓ y))
  either = split-either-at {σ = σ₂} {τ = ref short u64} ((tt , tt) , tt) tt f₂ (inr z , y)
    (λ ℓ q → q , keep short ℓ y) (λ _ → refl) g w

  -- 同じ関数の、左の枝の引数 `inl x`。`long` の後方関数が、`short` の終わりに渡された値をそのまま返すので、
  -- 等式を満たす `k` は、ない。
  no-split-inl : (x : ⟦ u64 ⟧) (k : Apart σ₂ (ref short u64) (inl x , y) x) →
    ((q : ⟦ u64 ⟧) → ⟦ f₂ ⟧ᶠ (inl x , y) .snd q ≡ (k short q , k long)) → ⊥
  no-split-inl x k e =
    znots (cong toℕ (cong (λ b → b .snd tt .fst) (e (fromℕ 0)) ∙ sym (cong (λ b → b .snd tt .fst) (e (fromℕ 1)))))

-- 例。`split-rest-at` を、空でない残りに当てる。仮定は、どれも満たされている。
-- 引数の型は、領域を指す `short` の参照と、`u64` を指す `short` の参照の組で、`SplitCopy` の `CopyRefs` を満たさない。
-- 結果は、`u64` を指す `short` の参照で、番地 0 の領域を指す。結果の表現の断片は、番地 0 の領域である。
-- 残りは、領域を指す参照の指す先 (番地 1 の領域) と、その中身の指す領域 (番地 2) である。
-- 残りは、番地 0 の領域を受け取ると、引数の二つの参照が `short` の終わりに返す断片になる (`seq`)。
-- `long` の終わりに返すものは、どちらの型にもないので、`long` の側の分離含意は、空の断片で成り立つ (`long-wand`)。
module ExampleRestAt (y z : ⟦ u64 ⟧) where
  open ExampleExact z z using (g₀; cell; holds)

  σ₁ : RTy
  σ₁ = ref short (own u64) ⊗ ref short u64

  not-copy : CopyRefs σ₁ → ⊥
  not-copy c = c .fst

  g₁ : Where σ₁ (y , z)
  g₁ = ((1 , []) , (λ w → w) , hole-root) , g₀

  k₁ : Apart σ₁ (ref short u64) (y , z) z
  k₁ short q = y , q
  k₁ long _ = tt , tt

  rest : Heap Val
  rest = single 1 (addr 2) ∪ (single 2 (int y) ∪ ∅)

  owned : Owed (ref short (own u64)) y (g₁ .fst) short y rest
  owned = addr 2 , sep (disjoint-single-left {h = single 2 (int y) ∪ ∅} {a = 1} {w = addr 2} refl) pts
    (own (sep (disjoint-empty-right (single 2 (int y))) pts (u64 ε)))

  long-wand : (all λ q' → Owed (ref short u64) z g₀ long q' −∗ Owed σ₁ (y , z) g₁ long (k₁ long q')) ∅
  long-wand _ _ ε = sep (disjoint-empty-left ∅) ε ε

  seq : ShortFirst σ₁ (ref short u64) (y , z) g₁ z g₀ (λ q → k₁ short q , k₁ long) rest
  seq q {h'} d o =
    subst (Owed σ₁ (y , z) g₁ short (y , q) ∗
        (all λ q' → Owed (ref short u64) z g₀ long q' −∗ Owed σ₁ (y , z) g₁ long (k₁ long q')))
      (union-empty (rest ∪ h'))
      (sep (disjoint-empty-right (rest ∪ h')) (sep d owned o) long-wand)

  cell-apart : Disjoint cell rest
  cell-apart = disjoint-union-left (disjoint-single-left {h = rest} {a = 0} {w = int z} refl)
    (disjoint-empty-left rest)

  apart : Either σ₁ (ref short u64) (y , z) g₁ z g₀ k₁ rest
  apart = split-rest-at {σ = σ₁} {τ = ref short u64} (tt , tt) tt (y , z) g₁ z g₀ k₁
    (place (0 , [])) cell rest (ref holds) cell-apart seq
