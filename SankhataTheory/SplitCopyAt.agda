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
-- `f` の実行は、結果の表現と、別々の二つの分離含意を残す仕様 (`AfterAny`) を満たす。
--
-- 証明は、`SplitCopy` の証明の、`CopyRefs` を `CopyRefsAt` に取り替えたものである。
-- 参照一つについての補題 (`points-exact`、`points-apart`、`points-no-common`) は、`SplitCopy` のものを、そのまま使う。
--
-- 示していないこと。
-- 二つの条件の片方を外した文は、このモジュールでは、扱っていない。
-- `SplitCopy` の `CopyRefs` から `CopyRefsAt` が出ること (`SplitCopy` の定理が、ここの定理の特別な場合であること) も、ここでは示していない。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopyAt (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Maybe using (Maybe; nothing; just; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (u64; own; Copy)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Triple L
open import SankhataTheory.OneOrder using (Exact; NoCommon; one-apart-no-common)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either; rep-room)
open import SankhataTheory.SplitCopy L using (CopyRefs; points-exact; points-apart; points-no-common)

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

private
  keep-left : {x y : Maybe Val} {w : Val} → orElse x y ≡ just w → y ≡ nothing → x ≡ just w
  keep-left {x} {y} e en with orElse≡just x y e
  ... | inl e₁ = e₁
  ... | inr e₂ = ⊥.rec (¬nothing≡just (sym en ∙ e₂))

  left-nothing : {x y : Maybe Val} {v : Val} → (x ≡ nothing) ⊎ (y ≡ nothing) → y ≡ just v → x ≡ nothing
  left-nothing (inl e) _ = e
  left-nothing (inr e) ej = ⊥.rec (¬just≡nothing (sym ej ∙ e))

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

-- 例。引数の型 `ref long u64 ⊗ (ref short (own u64) ⊗ ref short u64)` は、`short` の参照の指す先の型が領域を持つので、
-- `SplitCopy` の `CopyRefs` を満たさない。`CopyRefsAt long` は、満たす。
-- 関数 `f₀` は、`long` の参照を終え、次に、領域を指す `short` の参照を終えて、残った `short` の参照を返す。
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
  -- この仕様が、前からある定理 (`plain-runs`、`ended-any`) から出るかどうかは、確かめていない。
  either : CountedTriple 0 (Rep σ₀ (x , y , z) g w) (exec f₀ w)
    (AfterAny σ₀ (ref short u64) (x , y , z) g (z , λ ℓ q → keep long ℓ x , keep short ℓ y , q))
  either = split-either-at {σ = σ₀} {τ = ref short u64} (tt , tt , tt) tt f₀ (x , y , z)
    (λ ℓ q → keep long ℓ x , keep short ℓ y , q) (λ _ → refl) g w
