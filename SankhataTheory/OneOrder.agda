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
-- 主な定理は `one-apart-no-common` である。片方の順に使える断片 `h` は、次の仮定のもとで、別々に使える。
-- 一段目に渡せる断片 (どれかの `i` で `P i` を満たす断片) が、一つはある。
-- 渡せる断片のすべてに、同じ中身で入っている番地は、ない (`NoCommon`)。
-- 渡せる断片は、どれも、`h` とも `r₀` とも交わらない (`Clear`)。
-- `r₀` は、ある添字 `j₀` で `R j₀` を満たす断片で、`h` と交わらない。
-- 同じ `j₀` について、`S j₀` を満たす断片は、あっても一つである (`Exact`)。
-- 最後の仮定は、二段目の含意と合わせると、`R j₀` についての条件にもなる。
-- 残りが二段目の含意を満たすなら、`R j₀` を満たして残りと交わらない断片は、あっても一つである。これは、定理にはしていない。
-- `one-apart` は、その特別な場合で、渡せる断片 `p₀` と `p₁` が、同じ番地に同じ中身を持たないとする (`Clash`)。
--
-- `common-fails` は、逆の場合を言う。
-- 渡せる断片のすべてに、同じ中身で入っている番地があれば、返す述語 `Q` と `S` をうまく選ぶと、
-- 空の断片が、片方の順に使えるのに、別々には使えない。
-- これと `one-apart-no-common` から、渡せる断片が一つある族では、`NoCommon` が、族 `P` についての条件としては、
-- これより弱められないことが出る。これは、このモジュールでは、定理にしていない。
--
-- 名前が `one-apart-` で始まり `-fails` で終わる四つの定理は、`one-apart` から仮定を外すか弱めた文の、反例である。
-- 予想の型は、偽だと分かったものも、消さずに残してある。
module SankhataTheory.OneOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.BothOrders using (Precise; unsep; unemp; unpts)

private variable
  A X Y : Type

-- 片方の順に使う。二段目が返す述語は、一段目の添字に依らない。
SeqAll : (P Q : X → HProp A) (R S : Y → HProp A) → HProp A
SeqAll P Q R S = all λ i → P i −∗ (Q i ∗ all λ j → R j −∗ S j)

-- 別々に使う。
ApartAll : (P Q : X → HProp A) (R S : Y → HProp A) → HProp A
ApartAll P Q R S = (all λ i → P i −∗ Q i) ∗ (all λ j → R j −∗ S j)

-- 述語を満たす断片は、あっても一つである。
Exact : HProp A → Type
Exact {A = A} S = {h₁ h₂ : Heap A} → S h₁ → S h₂ → h₁ ≡ h₂

-- 二つの断片が、同じ番地に同じ中身を持つことはない。番地の重ならない二つの断片も、これを満たす。
Clash : Heap A → Heap A → Type
Clash {A = A} p p' = (a : Addr) (w : A) → p a ≡ just w → p' a ≡ just w → ⊥

-- 族 `P` を満たす断片は、どれも、`h` とも `r` とも交わらない。
Clear : (P : X → HProp A) (h r : Heap A) → Type
Clear {X = X} {A = A} P h r = (i : X) (p : Heap A) → P i p → Disjoint h p × Disjoint p r

-- 予想 1。片方の順に使える断片は、次の仮定のもとで、別々に使える。
-- 一段目に渡せる断片は、どれも、`h` とも `r₀` とも交わらない。渡せる断片 `p₀`、`p₁` は、同じ番地に同じ中身を持たない。
-- 二段目に渡せる断片 `r₀` が一つあり (ある添字 `j₀` で `R j₀` を満たす)、`h` と交わらない。
-- 同じ `j₀` について、`S j₀` を満たす断片は、あっても一つである。
OneApart : Type₁
OneApart = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 2。予想 1 から、`p₁` と `Clash` の仮定を外す。一段目に渡せる断片は、一つあればよいとする。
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

-- 予想 4。予想 1 で、`S j₀` を満たす断片が、あっても一つであることを、精密であることに弱める。
OneApartPrecise : Type₁
OneApartPrecise = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ i₁ : X) (p₀ p₁ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → P i₁ p₁ → Clash p₀ p₁ → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Precise (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 5。予想 1 から、二段目に渡せる断片 `r₀` と、`r₀` についての仮定を外す。渡せる断片が `h` と交わらないことは、残す。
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

-- 予想 6。予想 1 の、`p₁` と `Clash` の仮定を、弱める。
-- 一段目に渡せる断片が一つあり、渡せる断片のすべてに同じ中身で入っている番地がなければよい、とする。
OneApartNoCommon : Type₁
OneApartNoCommon = {A X Y : Type} (P Q : X → HProp A) (R S : Y → HProp A) (h : Heap A)
  (i₀ : X) (p₀ : Heap A) (j₀ : Y) (r₀ : Heap A) →
  P i₀ p₀ → NoCommon P → Clear P h r₀ →
  R j₀ r₀ → Disjoint h r₀ → Exact (S j₀) →
  SeqAll P Q R S h → ApartAll P Q R S h

-- 予想 7。予想 6 の `NoCommon` が成り立たない場合である。
-- 渡せる断片のすべてに、同じ中身 `w` で入っている番地 `a` があれば、返す述語 `Q` と `S` をうまく選ぶと、
-- 空の断片が、片方の順に使えるのに、別々には使えない。
-- 二段目に渡す述語は、空の断片だけで成り立つ `emp` で、`S` を満たす断片は、あっても一つである。
-- 渡せる断片が一つあることは、仮定していない。
CommonFails : Type₁
CommonFails = {A X : Type} (P : X → HProp A) (a : Addr) (w : A) →
  ((i : X) (p : Heap A) → P i p → p a ≡ just w) →
  Σ[ Q ∈ (X → HProp A) ] Σ[ S ∈ HProp A ]
    Exact S × Clear P ∅ ∅ × SeqAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅ ×
    (¬ ApartAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅)

private
  -- 断片の差。`h ∖ t` は、`h` から、`t` の占める番地を除いたものである。
  cut : Maybe A → Maybe A → Maybe A
  cut x nothing = x
  cut x (just _) = nothing

  _∖_ : Heap A → Heap A → Heap A
  (h ∖ t) a = cut (h a) (t a)

  cut-disjoint : (x y : Maybe A) → (cut x y ≡ nothing) ⊎ (y ≡ nothing)
  cut-disjoint x nothing = inr refl
  cut-disjoint x (just _) = inl refl

  cut-join : (x y : Maybe A) → ((v : A) → y ≡ just v → x ≡ just v) → x ≡ orElse (cut x y) y
  cut-join x nothing f = sym (orElse-nothing x)
  cut-join x (just v) f = f v refl

  diff-disjoint : (h t : Heap A) → Disjoint (h ∖ t) t
  diff-disjoint h t a = cut-disjoint (h a) (t a)

  diff-union : (h t : Heap A) → t ⊆ h → h ≡ (h ∖ t) ∪ t
  diff-union h t s = funExt λ a → cut-join (h a) (t a) (s a)

-- 予想 6 の証明。
-- どの断片を渡しても、残りは同じ断片 `t₀` になる。`S j₀` を満たす断片が、あっても一つだからである。
-- `t₀` は、`h` の部分である。`h` にない番地が `t₀` にあれば、その番地は、渡せる断片のすべてに、同じ中身で入っている。
-- `h` を、`h ∖ t₀` と `t₀` に分ける。
one-apart-no-common : OneApartNoCommon
one-apart-no-common {A} {X} {Y} P Q R S h i₀ p₀ j₀ r₀ Pp₀ nc clear Rr dhr exact seq =
  subst (ApartAll P Q R S) (sym (diff-union h t₀ t₀⊆h)) (sep (diff-disjoint h t₀) give T₀)
  where
  T : HProp A
  T = all λ j → R j −∗ S j

  -- `P i` を満たす断片 `p` を渡すと、`Q i` を満たす `q` と、`T` を満たす残り `t` に分かれる。
  use : (i : X) (p : Heap A) → P i p →
    Σ[ q ∈ Heap A ] Σ[ t ∈ Heap A ] Disjoint q t × (h ∪ p ≡ q ∪ t) × Q i q × T t
  use i p Pp = unsep (seq i (clear i p Pp .fst) Pp)

  rem : (i : X) (p : Heap A) → P i p → Heap A
  rem i p Pp = use i p Pp .snd .fst

  -- 残りは、`h ∪ p` の部分である。
  rem-sub : (i : X) (p : Heap A) (Pp : P i p) → rem i p Pp ⊆ h ∪ p
  rem-sub i p Pp = let (q , t , dqt , e , _ , _) = use i p Pp in
    subst (t ⊆_) (sym e) (subset-union-right dqt)

  -- だから、`r₀` と交わらない。
  rem-room : (i : X) (p : Heap A) (Pp : P i p) → Disjoint (rem i p Pp) r₀
  rem-room i p Pp =
    disjoint-subset (rem-sub i p Pp) (disjoint-union-left dhr (clear i p Pp .snd))

  -- 残りは、どの断片を渡しても同じである。
  rem-eq : (i : X) (p : Heap A) (Pp : P i p) (i' : X) (p' : Heap A) (Pp' : P i' p') →
    rem i p Pp ≡ rem i' p' Pp'
  rem-eq i p Pp i' p' Pp' =
    union-cancel-right (rem-room i p Pp) (rem-room i' p' Pp')
      (exact (use i p Pp .snd .snd .snd .snd .snd j₀ (rem-room i p Pp) Rr)
             (use i' p' Pp' .snd .snd .snd .snd .snd j₀ (rem-room i' p' Pp') Rr))

  t₀ : Heap A
  t₀ = rem i₀ p₀ Pp₀

  T₀ : T t₀
  T₀ = use i₀ p₀ Pp₀ .snd .snd .snd .snd .snd

  t₀⊆h : t₀ ⊆ h
  t₀⊆h a v e = go (h a) refl
    where
    go : (m : Maybe A) → h a ≡ m → h a ≡ just v
    go (just u) eh = eh ∙ sym (cong (λ x → orElse x (p₀ a)) eh) ∙ rem-sub i₀ p₀ Pp₀ a v e
    go nothing eh = ⊥.rec (nc a v λ i p Pp →
      sym (cong (λ x → orElse x (p a)) eh)
      ∙ rem-sub i p Pp a v (sym (λ k → rem-eq i₀ p₀ Pp₀ i p Pp k a) ∙ e))

  give : (all λ i → P i −∗ Q i) (h ∖ t₀)
  give i {p} _ Pp =
    let (q , t , dqt , e , Qq , _) = use i p Pp
        et : t ≡ t₀
        et = rem-eq i p Pp i₀ p₀ Pp₀
        dpt : Disjoint p t₀
        dpt = disjoint-sym (disjoint-subset t₀⊆h (clear i p Pp .fst))
        eq : (h ∖ t₀) ∪ p ≡ q
        eq = union-cancel-right (disjoint-union-left (diff-disjoint h t₀) dpt)
          (subst (Disjoint q) et dqt)
          (union-assoc (h ∖ t₀) p t₀ ∙ cong ((h ∖ t₀) ∪_) (union-comm dpt)
            ∙ sym (union-assoc (h ∖ t₀) t₀ p) ∙ cong (_∪ p) (sym (diff-union h t₀ t₀⊆h))
            ∙ e ∙ cong (q ∪_) et)
    in subst (Q i) (sym eq) Qq

-- 予想 1 の証明。同じ番地に同じ中身を持たない二つの断片があれば、渡せる断片のすべてに同じ中身で入っている番地は、ない。
one-apart : OneApart
one-apart P Q R S h i₀ i₁ p₀ p₁ j₀ r₀ Pp₀ Pp₁ clash =
  one-apart-no-common P Q R S h i₀ p₀ j₀ r₀ Pp₀
    (λ a w f → clash a w (f i₀ p₀ Pp₀) (f i₁ p₁ Pp₁))

-- 予想 7 の証明。
-- `Q i` は、`P i` を満たす断片から、共通の領域を除いたもので成り立つ。`S` は、共通の領域で成り立つ。
-- 空の断片は、受け取った断片から共通の領域を取って残りに入れ、二段目で返す。
-- 別々に使うには、空の断片の一部が、はじめから共通の領域を持っていなければならない。
-- 別々に使えないこと (`not-apart`) は、`S` の形だけから出て、族 `P` にも `Q` にも依らない。
-- 共通の番地の仮定を使うのは、片方の順に使えること (`seq`) である。
-- 結論の `Clear P ∅ ∅` は、どの族でも成り立つ。
common-fails : CommonFails
common-fails {A} {X} P a w com = Q , S , exact , clear , seq , not-apart
  where
  Q : X → HProp A
  Q i q = Σ[ p ∈ Heap A ] P i p × (q ≡ erase p a)

  S : HProp A
  S = a ↦ w

  T : HProp A
  T = all λ (_ : Unit) → emp −∗ S

  exact : Exact S
  exact s₁ s₂ = unpts s₁ ∙ sym (unpts s₂)

  clear : Clear P ∅ ∅
  clear i p _ = disjoint-empty-left p , disjoint-empty-right p

  keep : T (single a w)
  keep _ _ ε = subst S (sym (union-empty (single a w))) pts

  seq : SeqAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅
  seq i {p} _ Pp =
    sep-comm {P = T} {Q = Q i}
      (subst (T ∗ Q i)
        (sym (take-cell {h = p} {k = erase p a} (com i p Pp) (λ b ne → erase-diff p ne)))
        (sep (disjoint-single-left {h = erase p a} {a = a} {w = w} (erase-same p a)) keep
          (p , Pp , refl)))

  not-apart : ¬ ApartAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅
  not-apart x = let (u , t , _ , e , _ , Tt) = unsep x in
    ¬just≡nothing
      (sym (single-same a w)
        ∙ sym (λ k → unpts (Tt tt (disjoint-empty-right t) ε) k a)
        ∙ cong (λ o → orElse o nothing) (orElse≡nothing (u a) (t a) (sym (λ k → e k a)) .snd))

private
  -- 空の断片は、領域を一つ受け取って、何も返さずにいることが、別々に使う形では、できない。
  no-swallow : {P Q : X → HProp A} {T : HProp A} (i : X) (a : Addr) (w : A) →
    P i (single a w) → (Q i ⊢ emp) → ¬ ((all λ i → P i −∗ Q i) ∗ T) ∅
  no-swallow i a w Pp f x = let (u , t , _ , e , W , _) = unsep x in
    ¬just≡nothing
      (sym (single-same a w)
        ∙ orElse≡nothing (u a) (single a w a)
            (λ k → unemp (f (W i {h' = single a w}
              (λ b → inl (orElse≡nothing (u b) (t b) (sym (λ l → e l b)) .fst)) Pp)) k a) .snd)

-- 予想 2 の反例。受け取った領域を持ち続け、二段目でそのまま返す。
-- `common-fails` の作り方を、領域一つだけの族に当てたものである。
one-apart-no-clash-fails : ¬ OneApartNoClash
one-apart-no-clash-fails H =
  let (Q , S , exact , clear , seq , not-apart) = common-fails P 0 tt com in
  not-apart (H P Q (λ (_ : Unit) → emp) (λ _ → S) ∅ tt (single 0 tt) tt ∅
    pts clear ε (disjoint-empty-left ∅) exact seq)
  where
  P : Unit → HProp Unit
  P _ = 0 ↦ tt

  com : (i : Unit) (p : Heap Unit) → P i p → p 0 ≡ just tt
  com _ _ pts = refl

-- 予想 3 の反例。どの番地の領域も渡せる。番地 1 の領域だけは、受け取っても返さない。
-- `r₀` も番地 1 の領域なので、残りが番地 1 を持つと、二段目に渡せる断片がなくなり、
-- 二段目の分離含意は、中身なしに成り立つ。選んだ二つの断片 (番地 0 と 2) は、`r₀` と交わらない。
one-apart-two-clear-fails : ¬ OneApartTwoClear
one-apart-two-clear-fails H = no-swallow {P = P} {Q = Q} 1 1 tt pts (λ x → x)
  (H P Q R S ∅ 0 2 (single 0 tt) (single 2 tt) tt (single 1 tt) pts pts clash
    (disjoint-empty-left _ , disjoint-single-left {h = single 1 tt} {a = 0} {w = tt} refl)
    (disjoint-empty-left _ , disjoint-single-left {h = single 1 tt} {a = 2} {w = tt} refl)
    pts (disjoint-empty-left _) exact seq)
  where
  P Q : ℕ → HProp Unit
  P i = i ↦ tt
  Q 1 = emp
  Q i = i ↦ tt

  R S : Unit → HProp Unit
  R _ = 1 ↦ tt
  S _ = 1 ↦ tt

  clash : Clash (single 0 tt) (single 2 tt)
  clash zero w e₀ e₁ = ¬nothing≡just e₁
  clash (suc a) w e₀ e₁ = ¬nothing≡just e₀

  exact : Exact (S tt)
  exact pts pts = refl

  keep : (all λ j → R j −∗ S j) ∅
  keep _ _ r = r

  seq : SeqAll P Q R S ∅
  seq zero _ pts = sep-comm (sep (disjoint-empty-left _) keep pts)
  seq (suc zero) _ pts = sep (disjoint-empty-left _) ε
    (λ { _ d pts → ⊥.rec (disjoint-absurd {a = 1} d (single-same 1 tt) (single-same 1 tt)) })
  seq (suc (suc i)) _ pts = sep-comm (sep (disjoint-empty-left _) keep pts)

-- 予想 4 の反例。番地 0 の領域を、中身がどちらでも受け取り、持ち続け、二段目で、番地 1 の領域と一緒に返す。
-- `S` は精密だが、番地 0 の中身の違う二つの断片で成り立つ。
one-apart-precise-fails : ¬ OneApartPrecise
one-apart-precise-fails H = no-swallow {P = P} {Q = Q} true 0 true pts (λ x → x)
  (H P Q R S ∅ true false (single 0 true) (single 0 false) tt (single 1 true) pts pts clash clear
    pts (disjoint-empty-left _) precise seq)
  where
  P Q : Bool → HProp Bool
  P b = 0 ↦ b
  Q _ = emp

  R S : Unit → HProp Bool
  R _ = 1 ↦ true
  S _ h = Σ[ b ∈ Bool ] (h ≡ single 0 b ∪ single 1 true)

  clash : Clash (single 0 true) (single 0 false)
  clash zero w e₀ e₁ = true≢false (just-inj true false (e₀ ∙ sym e₁))
  clash (suc a) w e₀ e₁ = ¬nothing≡just e₀

  clear : Clear P ∅ (single 1 true)
  clear b _ pts =
    disjoint-empty-left _ , disjoint-single-left {h = single 1 true} {a = 0} {w = b} refl

  precise : Precise (S tt)
  precise (b , e₁) (b' , e₂) s₁ s₂ =
    e₁ ∙ cong (λ c → single 0 c ∪ single 1 true)
           (just-inj b b' (sym (s₁ 0 b (λ k → e₁ k 0)) ∙ s₂ 0 b' (λ k → e₂ k 0))) ∙ sym e₂

  seq : SeqAll P Q R S ∅
  seq b _ pts = sep (disjoint-empty-left _) ε (λ { _ _ pts → b , refl })

-- 予想 5 の反例。二段目に渡せる断片がないので、二段目の分離含意は、どの残りでも成り立つ。
-- 受け取った領域を、残りに入れたままにできる。
one-apart-no-second-fails : ¬ OneApartNoSecond
one-apart-no-second-fails H = no-swallow {P = P} {Q = Q} 0 0 tt pts (λ x → x)
  (H P Q R S ∅ 0 1 (single 0 tt) (single 1 tt) tt pts pts clash
    (λ _ _ _ → disjoint-empty-left _) exact seq)
  where
  P Q : ℕ → HProp Unit
  P i = i ↦ tt
  Q _ = emp

  R S : Unit → HProp Unit
  R _ _ = ⊥
  S _ = emp

  clash : Clash (single 0 tt) (single 1 tt)
  clash zero w e₀ e₁ = ¬nothing≡just e₁
  clash (suc a) w e₀ e₁ = ¬nothing≡just e₀

  exact : Exact (S tt)
  exact ε ε = refl

  seq : SeqAll P Q R S ∅
  seq i _ pts = sep (disjoint-empty-left _) ε (λ _ _ ())

-- 例。仮定をすべて満たす断片に、`one-apart` を当てる。
-- `h` は、番地 0 と 2 の領域を持つ。
-- 番地 1 の領域を、中身がどちらでも受け取り、番地 0 の領域と一緒に返す。
-- 残りは、番地 2 の領域である。番地 3 の領域を受け取ると、番地 2 と 3 の領域を返す。
-- `h` は、番地 0 の領域と、番地 2 の領域に分かれる。どちらの部分も、空でない。
-- どう分かれるかは、このモジュールでは、定理にしていない。
module Example where
  P Q : Bool → HProp Bool
  P b = 1 ↦ b
  Q b q = q ≡ single 0 true ∪ single 1 b

  R S : Unit → HProp Bool
  R _ = 3 ↦ true
  S _ s = s ≡ single 2 true ∪ single 3 true

  h : Heap Bool
  h = single 0 true ∪ single 2 true

  clash : Clash (single 1 true) (single 1 false)
  clash zero w e₀ e₁ = ¬nothing≡just e₀
  clash (suc zero) w e₀ e₁ = true≢false (just-inj true false (e₀ ∙ sym e₁))
  clash (suc (suc a)) w e₀ e₁ = ¬nothing≡just e₀

  clear : Clear P h (single 3 true)
  clear b _ pts =
    disjoint-sym (disjoint-single-left {h = h} {a = 1} {w = b} refl) ,
    disjoint-single-left {h = single 3 true} {a = 1} {w = b} refl

  seq : SeqAll P Q R S h
  seq b _ pts =
    subst (Q b ∗ (all λ j → R j −∗ S j)) eq
      (sep (disjoint-sym
             (disjoint-single-left {h = single 0 true ∪ single 1 b} {a = 2} {w = true} refl))
        refl (λ { _ _ pts → refl }))
    where
    eq : (single 0 true ∪ single 1 b) ∪ single 2 true ≡ h ∪ single 1 b
    eq = union-assoc (single 0 true) (single 1 b) (single 2 true)
      ∙ cong (single 0 true ∪_)
          (union-comm (disjoint-single-left {h = single 2 true} {a = 1} {w = b} refl))
      ∙ sym (union-assoc (single 0 true) (single 2 true) (single 1 b))

  apart : ApartAll P Q R S h
  apart = one-apart P Q R S h true false (single 1 true) (single 1 false) tt (single 3 true)
    pts pts clash clear pts
    (disjoint-sym (disjoint-single-left {h = h} {a = 3} {w = true} refl))
    (λ e₁ e₂ → e₁ ∙ sym e₂) seq

-- 例。`common-fails` を、番地 0 の領域を共通に持つ族に当てる。
-- 族の断片は、番地 0 と 1 の領域を持ち、番地 1 の中身は、どちらでもよい。
-- 型には、`S` を満たす断片が、あっても一つであることを残す。これを外した型の値は、`NoCommon` を満たす族でも作れる (その値は、このモジュールには入れていない)。
module ExampleCommon where
  P : Bool → HProp Bool
  P b p = p ≡ single 0 true ∪ single 1 b

  fails : Σ[ Q ∈ (Bool → HProp Bool) ] Σ[ S ∈ HProp Bool ]
    Exact S × SeqAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅ ×
    (¬ ApartAll P Q (λ (_ : Unit) → emp) (λ _ → S) ∅)
  fails = let (Q , S , exact , _ , seq , not-apart) = common-fails P 0 true (λ b p e k → e k 0) in
    Q , S , exact , seq , not-apart
