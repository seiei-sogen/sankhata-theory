-- 中身の分からない関数をつないだプログラムが、矛盾しないための条件
--
-- プログラムを、値が決まる出来事の集まりと読む。
-- 出来事は、関数の呼び出しと、そこで終わるライフタイムの組である。
-- 出来事 `e` の値が、出来事 `d` の値を使って決まりうるとき、`d ≺ e` と書く。
-- どの値をどれに使うかは、値を見ずに決めておく。
-- それぞれの出来事で使う関数は、型だけが分かっていて、中身は分からない。
--
-- 値の型と関数をどう選んでも値の組が一つに決まることは、`≺` が整礎であることと同値である
-- (`wellFounded→determined`、`determined→wellFounded`)。
--
-- 時刻の割り当てとは、`d ≺ e` ならいつも `d` が `e` より前になるように、出来事に自然数を付けることである。
-- 時刻の割り当てがあれば、値の組は一つに決まる (`scheduled→determined`)。
-- 出来事が有限個で、`≺` が決定できるなら、逆に、自然数を返す関数だけを調べれば、
-- 時刻の割り当てがあるかどうかが分かる (`clocked→scheduled`)。
module SankhataTheory.Dependency where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
  using (hProp; isSetHProp; isPropΠ; isPropΠ2)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.FinData using (Fin; zero; suc)
open import Cubical.Data.Nat using (ℕ; suc; max)
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; <-wellfounded; ≤-trans; suc-≤-suc; left-≤-max; right-≤-max)
open import Cubical.Data.Sigma using (Σ-syntax; _,_; fst; snd; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Functions.Logic using (⇔toPath)
open import Cubical.Induction.WellFounded
  using (Acc; acc; WellFounded; isPropAcc; module WFI)
open import Cubical.Relation.Nullary using (Dec; yes; no; decRec)

private variable
  ℓ : Level

module _ {E : Type} (_≺_ : E → E → Type) where

  -- 出来事ごとの関数。前の出来事の値を受け取って、値を決める。
  Boxes : (E → Type ℓ) → Type ℓ
  Boxes V = (e : E) → ((d : E) → d ≺ e → V d) → V e

  -- 関数の言うとおりになっている、値の組。
  Values : {V : E → Type ℓ} → Boxes V → Type ℓ
  Values {V = V} f = Σ[ v ∈ ((e : E) → V e) ] ((e : E) → v e ≡ f e λ d _ → v d)

  wellFounded→determined : WellFounded _≺_ →
    {V : E → Type ℓ} → ((e : E) → isSet (V e)) → (f : Boxes V) → isContr (Values f)
  wellFounded→determined wf {V} sV f = (v , WFI.induction-compute wf f) , λ (w , q) →
    Σ≡Prop (λ v → isPropΠ λ e → sV e _ _) (funExt (WFI.induction wf λ e same →
      WFI.induction-compute wf f e ∙ cong (f e) (funExt λ d → funExt (same d)) ∙ sym (q e)))
    where
    v : (e : E) → V e
    v = WFI.induction wf f

  -- どの関数も、「前の値がどれも正しければ正しい」という命題を返すものにする。
  -- すべて正しいとしても、そこから先に下れない出来事だけが正しいとしても、値の組になる。
  -- 値の組が一つなら、どの出来事からも限りなくは下れない。
  determined→wellFounded :
    ({V : E → Type₁} → ((e : E) → isSet (V e)) → (f : Boxes V) → isProp (Values f)) →
    WellFounded _≺_
  determined→wellFounded unique e =
    transport (λ i → unique (λ _ → isSetHProp) all always reached i .fst e .fst) tt
    where
    all : Boxes λ _ → hProp ℓ-zero
    all e v = ((d : E) (p : d ≺ e) → v d p .fst) , isPropΠ2 λ d p → v d p .snd
    always reached : Values all
    always = (λ _ → Unit , isPropUnit) , λ _ → ⇔toPath (λ _ _ _ → tt) (λ _ → tt)
    below : ∀ {e} → Acc _≺_ e → (d : E) → d ≺ e → Acc _≺_ d
    below (acc r) = r
    reached = (λ e → Acc _≺_ e , isPropAcc e) , λ _ → ⇔toPath below acc

  -- 時刻の割り当てがあれば、値の組は一つに決まる。
  scheduled→determined : (time : E → ℕ) → ((d e : E) → d ≺ e → time d < time e) →
    {V : E → Type ℓ} → ((e : E) → isSet (V e)) → (f : Boxes V) → isContr (Values f)
  scheduled→determined time later = wellFounded→determined λ e → go e (<-wellfounded (time e))
    where
    go : (e : E) → Acc _<_ (time e) → Acc _≺_ e
    go e (acc r) = acc λ d p → go d (r (time d) (later d e p))

  -- 出来事が有限個で、`≺` が決定できるとする。
  -- 自然数を返すどんな関数を入れても値の組があるなら、時刻の割り当てがある。
  -- 使う値のどれよりも大きい値を返す関数を入れると、その値の組が時刻になる。
  module _ (_≺?_ : (d e : E) → Dec (d ≺ e))
    {n : ℕ} (event : Fin n → E) (number : (e : E) → Σ[ k ∈ Fin n ] event k ≡ e) where

    private
      latest : ∀ {n} → (Fin n → ℕ) → ℕ
      latest {ℕ.zero} _ = 0
      latest {suc _} t = max (t zero) (latest λ k → t (suc k))

      ≤-latest : ∀ {n} (t : Fin n → ℕ) (k : Fin n) → t k ≤ latest t
      ≤-latest t zero = left-≤-max
      ≤-latest t (suc k) = ≤-trans (≤-latest (λ k → t (suc k)) k) right-≤-max

      clock : Boxes λ _ → ℕ
      clock e v = suc (latest λ k → decRec (v (event k)) (λ _ → 0) (event k ≺? e))

    clocked→scheduled : ((f : Boxes λ _ → ℕ) → Values f) →
      Σ[ time ∈ (E → ℕ) ] ((d e : E) → d ≺ e → time d < time e)
    clocked→scheduled values = time , λ d e p →
      subst (time d <_) (sym (values clock .snd e))
        (suc-≤-suc (subst (_≤ latest (used e)) (same p) (≤-latest (used e) (number d .fst))))
      where
      time = values clock .fst
      used : E → Fin n → ℕ
      used e k = decRec (λ _ → time (event k)) (λ _ → 0) (event k ≺? e)
      same : ∀ {d e} → d ≺ e → used e (number d .fst) ≡ time d
      same {d} {e} p with event (number d .fst) ≺? e
      ... | yes _ = cong time (number d .snd)
      ... | no ¬q = ⊥.rec (¬q (subst (_≺ e) (sym (number d .snd)) p))
