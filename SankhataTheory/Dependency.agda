-- 中身の分からない関数をつないだプログラムが、矛盾しないための条件
--
-- プログラムを、値が決まる出来事の集まりと読む。
-- 出来事は、関数の呼び出しと、そこで終わるライフタイムの組である。
-- 出来事 `e` の値が、出来事 `d` の値を使って決まりうるとき、`d ≺ e` と書く。
-- それぞれの出来事で使う関数は、型だけが分かっていて、中身は分からない。
--
-- どんな関数を入れても値の組が一つに決まることは、`≺` が整礎であることと同値である。
-- 出来事に時刻を割り当てて、`d ≺ e` なら `d` を `e` より前にできれば、`≺` は整礎である。
module SankhataTheory.Dependency where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
  using (hProp; isSetHProp; isPropΠ; isPropΠ2)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_; <-wellfounded)
open import Cubical.Data.Sigma using (Σ-syntax; _,_; fst; snd; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Functions.Logic using (⇔toPath)
open import Cubical.Induction.WellFounded
  using (Acc; acc; WellFounded; isPropAcc; module WFI)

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
