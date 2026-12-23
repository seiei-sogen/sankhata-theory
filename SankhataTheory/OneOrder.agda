-- 片方の順に使える二つの分離含意が、別々に分かれる条件
--
-- ヒープの断片の上の述語の族 `P i`、`Q i`、`R j`、`S j` を考える。言語にも、機械にも、依らない。
-- 断片が「片方の順に使える」とは、どの `i` についても、`P i` を満たす断片を受け取ると、
-- `Q i` を満たす断片を返し、残りが、どの `j` についても、`R j` を満たす断片を受け取って、
-- `S j` を満たす断片を返すことである (`SeqAll`)。
-- 二段目が返す述語 `S j` は、一段目の添字 `i` に依らない。
-- 「別々に使える」とは、断片が、交わらない二つの部分に分かれ、片方が `P i` から `Q i` を、
-- もう片方が `R j` から `S j` を返すことである (`ApartAll`)。
-- 別々に使える断片が、片方の順に使えることは、`BothOrders.apart-seq-all` が示している。
-- このモジュールは、逆向きを扱う。
--
-- 予想の型だけを置いてある。証明は、まだ付けていない。
module SankhataTheory.OneOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.BothOrders using (Precise)

private variable
  A X Y : Type

-- 片方の順に使う。二段目が返す述語は、一段目の添字に依らない。
SeqAll : (P Q : X → HProp A) (R S : Y → HProp A) → HProp A
SeqAll P Q R S = all λ i → P i −∗ (Q i ∗ all λ j → R j −∗ S j)

-- 別々に使う。
ApartAll : (P Q : X → HProp A) (R S : Y → HProp A) → HProp A
ApartAll P Q R S = (all λ i → P i −∗ Q i) ∗ (all λ j → R j −∗ S j)

-- 述語は、ただ一つの断片でしか成り立たない。
Exact : HProp A → Type
Exact {A = A} S = {h₁ h₂ : Heap A} → S h₁ → S h₂ → h₁ ≡ h₂

-- 二つの断片は、どの番地でも、中身が同じにならない。
Clash : Heap A → Heap A → Type
Clash {A = A} p p' = (a : Addr) (w : A) → p a ≡ just w → p' a ≡ just w → ⊥

-- 族 `P` を満たす断片は、どれも、`h` とも `r` とも交わらない。
Clear : (P : X → HProp A) (h r : Heap A) → Type
Clear {X = X} {A = A} P h r = (i : X) (p : Heap A) → P i p → Disjoint h p × Disjoint p r

-- 予想 1。片方の順に使える断片は、次の仮定のもとで、別々に使える。
-- 一段目に渡せる断片は、どれも、`h` とも `r₀` とも交わらない。そのうちの二つ `p₀`、`p₁` は、どの番地でも中身が違う。
-- 二段目に渡せる断片 `r₀` が一つあり、`h` と交わらない。二段目が返す述語の一つ `S j₀` は、ただ一つの断片でしか成り立たない。
OneApart : Type₁
OneApart = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 2。予想 1 から、中身の違う二つの断片があることを外す。一段目に渡せる断片は、一つあればよいとする。
OneApartNoClash : Type₁
OneApartNoClash = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ : X) (p₀ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 3。予想 1 で、`h` とも `r₀` とも交わらないことを、選んだ二つの断片 `p₀`、`p₁` についてだけ仮定する。
OneApartTwoClear : Type₁
OneApartTwoClear = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ →
  Disjoint h p₀ × Disjoint p₀ r₀ → Disjoint h p₁ × Disjoint p₁ r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 4。予想 1 で、`S j₀` が、ただ一つの断片でしか成り立たないことを、精密であることに弱める。
OneApartPrecise : Type₁
OneApartPrecise = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Precise (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 5。予想 1 から、二段目に渡せる断片 `r₀` があることを外す。
OneApartNoSecond : Type₁
OneApartNoSecond = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ → ((i : X) (p : Heap A) → P i p → Disjoint h p) →
  Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 族 `P` を満たす断片のすべてに、同じ中身で入っている番地は、ない。
NoCommon : (P : X → HProp A) → Type
NoCommon {X = X} {A = A} P =
  (a : Addr) (w : A) → ((i : X) (p : Heap A) → P i p → p a ≡ just w) → ⊥

-- 予想 6。予想 1 の「中身の違う二つの断片がある」を、弱める。
-- 一段目に渡せる断片が一つあり、渡せる断片のすべてに同じ中身で入っている番地がなければよい、とする。
OneApartNoCommon : Type₁
OneApartNoCommon = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ : X) (p₀ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → NoCommon P → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 7。予想 6 の `NoCommon` は、族 `P` についての条件としては、これより弱められない。
-- 渡せる断片のすべてに、同じ中身 `w` で入っている番地 `a` があれば、返す述語 `Q` と `S` をうまく選ぶと、
-- 空の断片が、片方の順に使えるのに、別々には使えない。
-- 二段目に渡す述語は、空の断片だけで成り立つ `emp` で、`S` は、ただ一つの断片でしか成り立たない。
CommonFails : Type₁
CommonFails = {A X : Type} (P : X → HProp A) (a : Addr) (w : A) →
  ((i : X) (p : Heap A) → P i p → p a ≡ just w) →
  Σ[ Q ∈ (X → HProp A) ] Σ[ S ∈ HProp A ]
    Exact S × Clear P ∅ ∅ × SeqAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅ ×
    (¬ ApartAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅)
