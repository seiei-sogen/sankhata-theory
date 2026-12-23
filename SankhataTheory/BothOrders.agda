-- どちらの順でも使える断片は、別々に使えるか
--
-- ヒープ述語 `P`、`Q`、`R`、`S` について、断片の三つの使い方を比べる。
--
-- - 別々に使う (`Apart`)。断片は、二つの分離含意 `P −∗ Q` と `R −∗ S` に分かれる。
-- - 順に使う (`Seq`)。`P` を渡すと `Q` が返り、その残りに `R` を渡すと `S` が返る。
-- - 櫛の形で使う (`Comb`)。`P` を渡し、`Q` から `R` を作る断片を渡すと、`S` が返る。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
-- 言語も機械も出てこない。断片の中身の型 `A` は、何でもよい。
--
-- 示したこと。
--
-- - `apart-both`。別々に使える断片は、どちらの順でも、順に使える。述語には、何も仮定しない。
-- - `both-apart`。返す述語の片方 `Q` が精密 (`Precise`) で、余地 (`Room`) があれば、どちらの順でも順に使える断片は、別々に使える。
-- - `both-apart-all`。それを、渡す断片と返る断片が添字を持つ形に広げたもの。
--   一組の添字について、二つの順が返す述語が食い違わないこと (`Agree`) と、余地を仮定する。
-- - `seq-comb`。順に使える断片は、櫛の形でも使える。述語には、何も仮定しない。
-- - `both-apart-any-fails`。述語に何も仮定しないと、余地があっても、どちらの順でも順に使える断片が、別々に使えるとは限らない。
-- - `both-apart-own-room-fails`。余地のうち、渡す二つの断片が互いに交わらないことを落とすと、返す述語が二つとも精密でも、同じく限らない。
-- - `comb-both-apart-fails`。順に使う形を櫛の形に替えると、返す述語が二つとも精密で、余地があっても、同じく限らない。
--   この反例の余地は、空の断片二つである。櫛の形に渡せるのも、空の断片だけである。
module SankhataTheory.BothOrders where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Maybe using (nothing; just; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Heap
open import SankhataTheory.HProp

private variable
  A : Type

-- 順に使う。`P` を渡すと `Q` が返り、その残りに `R` を渡すと `S` が返る。
Seq : (P Q R S : HProp A) → HProp A
Seq P Q R S = P −∗ (Q ∗ (R −∗ S))

-- 別々に使う。
Apart : (P Q R S : HProp A) → HProp A
Apart P Q R S = (P −∗ Q) ∗ (R −∗ S)

-- 二つの述語が、断片について食い違わない。一つのヒープの部分のうち、`Q` を満たすものと `Q'` を満たすものは、等しい。
Agree : (Q Q' : HProp A) → Type
Agree {A = A} Q Q' = ∀ {h₁ h₂ H : Heap A} → Q h₁ → Q' h₂ → h₁ ⊆ H → h₂ ⊆ H → h₁ ≡ h₂

-- 精密である。一つのヒープの部分のうち、`Q` を満たすものは、高々一つである。
Precise : HProp A → Type
Precise Q = Agree Q Q

-- 余地がある。`P` を満たす断片と `R` を満たす断片を、`h` とも、互いにも、交わらないように取れる。
Room : (P R : HProp A) → Heap A → Type
Room {A = A} P R h =
  Σ[ p ∈ Heap A ] Σ[ r ∈ Heap A ] P p × R r × Disjoint p r × Disjoint h p × Disjoint h r

-- 予想 1。別々に使えるなら、どちらの順でも使える。
ApartBoth : Type₁
ApartBoth = {A : Type} (P Q R S : HProp A) (h : Heap A) →
  Apart P Q R S h → Seq P Q R S h × Seq R S P Q h

-- 予想 2。余地があれば、どちらの順でも使える断片は、別々に使える。述語には、何も仮定しない。
BothApartAny : Type₁
BothApartAny = {A : Type} (P Q R S : HProp A) (h : Heap A) → Room P R h →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 3。返す述語が二つとも精密で、`P` を満たす断片と `R` を満たす断片を、それぞれ `h` と交わらないように取れるなら、
-- どちらの順でも使える断片は、別々に使える。二つの断片が互いに交わらないことは、仮定しない。
BothApartOwnRoom : Type₁
BothApartOwnRoom = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Precise S →
  (Σ[ p ∈ Heap A ] P p × Disjoint h p) → (Σ[ r ∈ Heap A ] R r × Disjoint h r) →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 4。返す述語の片方が精密で、余地があれば、どちらの順でも使える断片は、別々に使える。
BothApart : Type₁
BothApart = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Room P R h →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 5。予想 4 を、渡す断片と返る断片が添字を持ち、返る断片が順によって違ってよい形に広げる。
-- 先に `P i` を渡す順では `Q i` と `S i j` が返り、先に `R j` を渡す順では `S' j` と `Q' j i` が返る。
-- 一組の添字 `i`、`j` について、`Q i` と `Q' j i` が食い違わず、余地があれば、断片は、別々の二つの分離含意に分かれる。
BothApartAll : Type₁
BothApartAll = {A I J : Type} (P : I → HProp A) (R : J → HProp A)
  (Q : I → HProp A) (S : I → J → HProp A) (S' : J → HProp A) (Q' : J → I → HProp A)
  (h : Heap A) (i : I) (j : J) → Agree (Q i) (Q' j i) → Room (P i) (R j) h →
  (all λ i → P i −∗ (Q i ∗ all λ j → R j −∗ S i j)) h →
  (all λ j → R j −∗ (S' j ∗ all λ i → P i −∗ Q' j i)) h →
  ((all λ i → P i −∗ Q' j i) ∗ (all λ j → R j −∗ S i j)) h

-- 櫛の形。`P` を渡し、`Q` から `R` を作る断片を渡すと、`S` が返る。
-- Kissinger & Uijlen (2019) が、片方向にだけ信号を送れる過程に付ける型 `A ⊸ (A' ⊸ B) ⊸ B'` を、分離論理の結合子で写したものである。
Comb : (P Q R S : HProp A) → HProp A
Comb P Q R S = P −∗ ((Q −∗ R) −∗ S)

-- 予想 6。順に使える断片は、櫛の形でも使える。
SeqComb : Type₁
SeqComb = {A : Type} (P Q R S : HProp A) (h : Heap A) → Seq P Q R S h → Comb P Q R S h

-- 予想 7。返す述語が二つとも精密で、余地があれば、どちらの順の櫛の形でも使える断片は、別々に使える。
CombBothApart : Type₁
CombBothApart = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Precise S → Room P R h →
  Comb P Q R S h → Comb R S P Q h → Apart P Q R S h

-- ここから、証明。

private variable
  P Q R S : HProp A
  h : Heap A

-- 分離積を満たす断片は、二つの交わらない断片の合併である。
unsep : (P ∗ Q) h →
  Σ[ h₁ ∈ Heap _ ] Σ[ h₂ ∈ Heap _ ] Disjoint h₁ h₂ × (h ≡ h₁ ∪ h₂) × P h₁ × Q h₂
unsep (sep d p q) = _ , _ , d , refl , p , q

unemp : emp h → h ≡ ∅
unemp ε = refl

unpts : ∀ {a} {w : A} → (a ↦ w) h → h ≡ single a w
unpts pts = refl

-- 予想 1 の証明。別々の二つの分離含意は、どちらの順にも使える。
apart-seq : Apart P Q R S ⊢ Seq P Q R S
apart-seq {P = P} {Q = Q} ap d p =
  sep-mono (wand-elim {P = P} {Q = Q}) (λ z → z)
    (sep-assoc⁻ (sep-mono (λ z → z) sep-comm (sep-assoc (sep d ap p))))

-- 添字のある形。
apart-seq-all : {I J : Type} {P Q : I → HProp A} {R S : J → HProp A} →
  (all λ i → P i −∗ Q i) ∗ (all λ j → R j −∗ S j) ⊢ all λ i → P i −∗ (Q i ∗ all λ j → R j −∗ S j)
apart-seq-all {P = P} {Q = Q} ap i d p =
  sep-mono (λ u → wand-elim {P = P i} {Q = Q i} (sep-mono (λ t → t i) (λ o → o) u)) (λ z → z)
    (sep-assoc⁻ (sep-mono (λ z → z) sep-comm (sep-assoc (sep d ap p))))

apart-both : ApartBoth
apart-both P Q R S h ap =
  (λ d p → apart-seq {P = P} {Q = Q} {R = R} {S = S} ap d p) ,
  (λ d r → apart-seq {P = R} {Q = S} {R = P} {S = Q} (sep-comm ap) d r)

-- 予想 6 の証明。順に使える断片は、櫛の形でも使える。
seq-comb : SeqComb
seq-comb P Q R S h s d p d' f =
  wand-elim {P = R} {Q = S}
    (sep-mono (λ z → z) (wand-elim {P = Q} {Q = R}) (sep-assoc (sep-comm (sep-assoc (sep d' (s d p) f)))))

-- 断片のやりくり。
-- 断片 `h` に `p₀` を足すと `q` と `r′` に分かれ、`r₀` を足すと `s` と `t` に分かれるとする。
module _ {A : Type} {h p₀ r₀ q r′ s t : Heap A}
  (dpr : Disjoint p₀ r₀) (dhp : Disjoint h p₀) (dhr : Disjoint h r₀)
  (dqr : Disjoint q r′) (e₁ : h ∪ p₀ ≡ q ∪ r′)
  (dst : Disjoint s t) (e₂ : h ∪ r₀ ≡ s ∪ t) where

  -- `t` は `h` と `r₀` の中にあるので、`p₀` と交わらない。
  split-disjoint : Disjoint t p₀
  split-disjoint = disjoint-union-left-inv
    (subst (λ k → Disjoint k p₀) e₂ (disjoint-union-left dhp (disjoint-sym dpr))) .snd

  -- `q` と、`t` に `p₀` を足したものは、一つのヒープの部分である。
  split-meet : Σ[ H ∈ Heap A ] (q ⊆ H) × (t ∪ p₀ ⊆ H)
  split-meet = (h ∪ p₀) ∪ r₀ ,
    subset-trans (subst (q ⊆_) (sym e₁) (subset-union-left q r′)) (subset-union-left (h ∪ p₀) r₀) ,
    union-subset
      (subset-trans (subst (t ⊆_) (sym e₂) (subset-union-right dst))
        (union-subset (subset-trans (subset-union-left h p₀) (subset-union-left (h ∪ p₀) r₀))
          (subset-union-right (disjoint-union-left dhr dpr))))
      (subset-trans (subset-union-right dhp) (subset-union-left (h ∪ p₀) r₀))

  -- その二つが等しければ、`h` は `t` と `r′` に分かれる。
  module _ (eq : q ≡ t ∪ p₀) where
    private
      dtpr : Disjoint (t ∪ p₀) r′
      dtpr = subst (λ k → Disjoint k r′) eq dqr

    resplit-disjoint : Disjoint t r′
    resplit-disjoint = disjoint-union-left-inv dtpr .fst

    resplit : h ≡ t ∪ r′
    resplit = union-cancel-right dhp
      (disjoint-union-left split-disjoint (disjoint-sym (disjoint-union-left-inv dtpr .snd)))
      (e₁ ∙ cong (_∪ r′) eq ∙ union-assoc t p₀ r′ ∙
        cong (t ∪_) (union-comm (disjoint-union-left-inv dtpr .snd)) ∙ sym (union-assoc t r′ p₀))

    -- `s` と、`r′` に `r₀` を足したものも、一つのヒープの部分である。
    resplit-room : Disjoint r′ r₀
    resplit-room = disjoint-union-left-inv (subst (λ k → Disjoint k r₀) resplit dhr) .snd

    resplit-meet : (s ⊆ h ∪ r₀) × (r′ ∪ r₀ ⊆ h ∪ r₀)
    resplit-meet = subst (s ⊆_) (sym e₂) (subset-union-left s t) ,
      union-subset
        (subset-trans (subst (r′ ⊆_) (sym resplit) (subset-union-right resplit-disjoint))
          (subset-union-left h r₀))
        (subset-union-right dhr)

-- 予想 5 の証明。
both-apart-all : BothApartAll
both-apart-all P R Q S S' Q' h i j agree (p₀ , r₀ , Pp , Rr , dpr , dhp , dhr) H₁ H₂ =
  let (q , r′ , dqr , e₁ , Qq , W₁) = unsep (H₁ i dhp Pp)
      (s , t , dst , e₂ , Ss , W₂) = unsep (H₂ j dhr Rr)
      (_ , q⊆ , tp⊆) = split-meet dpr dhp dhr dqr e₁ dst e₂
      eq = agree Qq (W₂ i (split-disjoint dpr dhp dhr dqr e₁ dst e₂) Pp) q⊆ tp⊆
  in subst ((all λ i → P i −∗ Q' j i) ∗ (all λ j → R j −∗ S i j))
       (sym (resplit dpr dhp dhr dqr e₁ dst e₂ eq))
       (sep (resplit-disjoint dpr dhp dhr dqr e₁ dst e₂ eq) W₂ W₁)

-- 予想 4 の証明。予想 5 の、添字のない場合である。
private
  to-all : P ⊢ all {X = Unit} (λ _ → P)
  to-all p _ = p

  from-all : all {X = Unit} (λ _ → P) ⊢ P
  from-all w = w tt

both-apart : BothApart
both-apart P Q R S h prec room s₁ s₂ =
  sep-mono (from-all {P = P −∗ Q}) (from-all {P = R −∗ S})
    (both-apart-all (λ _ → P) (λ _ → R) (λ _ → Q) (λ _ _ → S) (λ _ → S) (λ _ _ → Q) h tt tt prec room
      (λ _ d p → sep-mono (λ z → z) (to-all {P = R −∗ S}) (s₁ d p))
      (λ _ d r → sep-mono (λ z → z) (to-all {P = P −∗ Q}) (s₂ d r)))

-- ここから、反例。断片の中身の型は `Unit` で、領域は、番地 0 と番地 1 の二つまでしか使わない。

private
  empty-left : {h₁ h₂ : Heap A} → ∅ ≡ h₁ ∪ h₂ → ∀ a → h₁ a ≡ nothing
  empty-left {h₁ = h₁} {h₂} e a = orElse≡nothing (h₁ a) (h₂ a) (sym (λ i → e i a)) .fst

  cell : HProp Unit
  cell = 0 ↦ tt

  cell-precise : Precise cell
  cell-precise pts pts _ _ = refl

  emp-precise : Precise (emp {A = Unit})
  emp-precise ε ε _ _ = refl

  d01 : Disjoint (single 0 tt) (single 1 tt)
  d01 = disjoint-single-left {h = single 1 tt} {a = 0} {w = tt} refl

-- 予想 3 の反例。渡す述語は、二つとも、番地 0 の領域である。返す述語は、二つとも、空である。断片 `h` は空である。
-- 番地 0 の領域を一度受け取ると、二度目は受け取れないので、どちらの順でも、二つ目の分離含意は、中身なしに成り立つ。
-- 別々に使うには、空の断片が、番地 0 の領域を空にしなければならない。
private
  full-wand : {Q : HProp Unit} → (cell −∗ Q) (single 0 tt)
  full-wand d pts = ⊥.rec (disjoint-absurd {a = 0} d (single-same 0 tt) (single-same 0 tt))

  seq-own : Seq cell emp cell emp ∅
  seq-own _ pts = sep (disjoint-empty-left _) ε (λ d p → full-wand {Q = emp} d p)

  not-apart-own : ¬ Apart cell emp cell emp ∅
  not-apart-own x = let (h₁ , h₂ , d , e , w₁ , w₂) = unsep x in
    ¬just≡nothing (orElse≡nothing (h₁ 0) (just tt)
      (λ i → unemp (w₁ {h' = single 0 tt}
        (λ a → inl (empty-left {h₁ = h₁} {h₂ = h₂} e a)) pts) i 0) .snd)

both-apart-own-room-fails : ¬ BothApartOwnRoom
both-apart-own-room-fails H = not-apart-own
  (H cell emp cell emp ∅ emp-precise emp-precise
    (single 0 tt , pts , disjoint-empty-left _) (single 0 tt , pts , disjoint-empty-left _)
    seq-own seq-own)

-- 予想 2 の反例。返す述語 `Whole` は、空の断片と、番地 0 と 1 の両方の領域を持つ断片の、二つだけで成り立つ。精密でない。
-- 断片 `h` は空である。番地 0 の領域を受け取ると、空を返して領域を持ち続け、番地 1 の領域を受け取ったときに、両方を返す。
-- 逆の順でも、同じである。別々に使うには、番地 0 の領域だけで `Whole` が成り立たなければならない。
data Whole : HProp Unit where
  none : Whole ∅
  both : Whole (single 0 tt ∪ single 1 tt)

private
  unwhole : ∀ {h} → Whole h → (h ≡ ∅) ⊎ (h ≡ single 0 tt ∪ single 1 tt)
  unwhole none = inl refl
  unwhole both = inr refl

  seq01 : Seq (0 ↦ tt) Whole (1 ↦ tt) Whole ∅
  seq01 _ pts = sep (disjoint-empty-left _) none (λ { _ pts → both })

  seq10 : Seq (1 ↦ tt) Whole (0 ↦ tt) Whole ∅
  seq10 _ pts = sep (disjoint-empty-left _) none (λ { _ pts → subst Whole (union-comm d01) both })

  not-whole : {h₁ : Heap Unit} → (∀ a → h₁ a ≡ nothing) →
    (h₁ ∪ single 0 tt ≡ ∅) ⊎ (h₁ ∪ single 0 tt ≡ single 0 tt ∪ single 1 tt) → ⊥
  not-whole {h₁ = h₁} z (inl e0) =
    ¬just≡nothing (orElse≡nothing (h₁ 0) (just tt) (λ i → e0 i 0) .snd)
  not-whole {h₁ = h₁} z (inr e1) =
    ¬nothing≡just (sym (cong (λ o → orElse o nothing) (z 1)) ∙ (λ i → e1 i 1))

  not-apart01 : ¬ Apart (0 ↦ tt) Whole (1 ↦ tt) Whole ∅
  not-apart01 x = let (h₁ , h₂ , d , e , w₁ , w₂) = unsep x in
    not-whole (empty-left {h₁ = h₁} {h₂ = h₂} e)
      (unwhole (w₁ {h' = single 0 tt} (λ a → inl (empty-left {h₁ = h₁} {h₂ = h₂} e a)) pts))

both-apart-any-fails : ¬ BothApartAny
both-apart-any-fails H = not-apart01
  (H (0 ↦ tt) Whole (1 ↦ tt) Whole ∅
    (single 0 tt , single 1 tt , pts , pts , d01 , disjoint-empty-left _ , disjoint-empty-left _)
    seq01 seq10)

-- 予想 7 の反例。断片 `h` は、番地 0 の領域である。渡す述語 `Opt` は、空の断片と、番地 0 の領域で成り立つ。
-- 返す述語は、二つとも、番地 0 の領域である。
-- 櫛の形では、空を渡し、番地 0 の領域から `Opt` を作る断片として空を渡すと、`h` がそのまま返る (`comb-live`)。
-- どちらの順でも、返るのは同じ領域なので、別々には使えない。
-- 余地を満たすのは、空の断片二つだけである。`h` と交わらずに `Opt` を満たす断片が、空の断片だけだからである。
Opt : HProp Unit
Opt h = (h ≡ ∅) ⊎ (h ≡ single 0 tt)

private
  -- 番地 0 の領域から `Opt` を作る断片で、番地 0 の領域と交わらないものは、空である。
  opt-empty : {f : Heap Unit} → Disjoint (single 0 tt) f → Opt (f ∪ single 0 tt) → f ≡ ∅
  opt-empty {f} df (inl e) =
    ⊥.rec (¬just≡nothing (orElse≡nothing (f 0) (just tt) (λ i → e i 0) .snd))
  opt-empty {f} df (inr e) = funExt go
    where
    go : ∀ a → f a ≡ nothing
    go a with df a
    ... | inr x = x
    ... | inl x = orElse≡nothing (f a) (single 0 tt a) ((λ i → e i a) ∙ x) .fst

  comb-cell : Comb Opt cell Opt cell (single 0 tt)
  comb-cell dp (inr e) d w = ⊥.rec (disjoint-absurd {a = 0} dp refl (λ i → e i 0))
  comb-cell {h' = p} dp (inl e) {h' = f} d w =
    subst cell (sym (cong₂ (λ p f → (single 0 tt ∪ p) ∪ f) e fe ∙
      union-empty (single 0 tt ∪ ∅) ∙ union-empty (single 0 tt))) pts
    where
    df : Disjoint (single 0 tt) f
    df = disjoint-union-left-inv {h₁ = single 0 tt} {h₂ = p} {f = f} d .fst
    fe : f ≡ ∅
    fe = opt-empty df (w {h' = single 0 tt} (disjoint-sym df) pts)

  cell-held : {k : Heap Unit} → (Opt −∗ cell) k → k 0 ≡ just tt
  cell-held {k} f = sym (orElse-nothing (k 0)) ∙
    (λ i → unpts (f {h' = ∅} (disjoint-empty-right k) (inl refl)) i 0)

  not-apart-cell : {h : Heap Unit} → ¬ Apart Opt cell Opt cell h
  not-apart-cell (sep d f g) = disjoint-absurd {a = 0} d (cell-held f) (cell-held g)

-- 櫛の形の二つの仮定は、中身なしに成り立つのではない。空と、空の断片が、仮定を満たす。
comb-live : Opt ∅ × (cell −∗ Opt) ∅
comb-live = inl refl , λ { _ pts → inr refl }

comb-both-apart-fails : ¬ CombBothApart
comb-both-apart-fails H = not-apart-cell
  (H Opt cell Opt cell (single 0 tt) cell-precise cell-precise
    (∅ , ∅ , inl refl , inl refl , disjoint-empty-left _ , disjoint-empty-right _ ,
      disjoint-empty-right _)
    comb-cell comb-cell)

-- 例。断片は、番地 2 と番地 3 の領域を持つ。
-- 番地 0 の領域を受け取ると、番地 2 の領域と一緒に返す。番地 1 の領域を受け取ると、番地 3 の領域と一緒に返す。
private
  module Example where
    Q₀ S₀ : HProp Unit
    Q₀ = 2 ↦ tt ∗ 0 ↦ tt
    S₀ = 3 ↦ tt ∗ 1 ↦ tt

    h₀ : Heap Unit
    h₀ = single 2 tt ∪ single 3 tt

    apart : Apart (0 ↦ tt) Q₀ (1 ↦ tt) S₀ h₀
    apart = sep (disjoint-single-left {h = single 3 tt} {a = 2} {w = tt} refl)
      (λ { d pts → sep d pts pts }) (λ { d pts → sep d pts pts })

    -- 予想 4 の仮定は、どれも成り立つ。
    precise : Precise Q₀
    precise (sep _ pts pts) (sep _ pts pts) _ _ = refl

    room : Room (0 ↦ tt) (1 ↦ tt) h₀
    room = single 0 tt , single 1 tt , pts , pts , d01 ,
      disjoint-union-left (disjoint-single-left {h = single 0 tt} {a = 2} {w = tt} refl)
        (disjoint-single-left {h = single 0 tt} {a = 3} {w = tt} refl) ,
      disjoint-union-left (disjoint-single-left {h = single 1 tt} {a = 2} {w = tt} refl)
        (disjoint-single-left {h = single 1 tt} {a = 3} {w = tt} refl)

    orders : Seq (0 ↦ tt) Q₀ (1 ↦ tt) S₀ h₀ × Seq (1 ↦ tt) S₀ (0 ↦ tt) Q₀ h₀
    orders = apart-both (0 ↦ tt) Q₀ (1 ↦ tt) S₀ h₀ apart

    -- 二つの順の使い方から、別々の使い方が戻る。
    _ : Apart (0 ↦ tt) Q₀ (1 ↦ tt) S₀ h₀
    _ = both-apart (0 ↦ tt) Q₀ (1 ↦ tt) S₀ h₀ precise room (orders .fst) (orders .snd)

    -- 順に使える断片を、櫛の形で使う。
    -- 上の断片 `h₀` では、櫛の形に渡せる断片がないので、櫛の形の文は、中身なしに成り立つ。
    -- だから、別の断片で確かめる。空の断片は、番地 0 の領域を受け取って、そのまま返す。
    -- そこへ、番地 0 の領域から、番地 1 と番地 0 の領域を作る断片 (番地 1 の領域) を渡すと、二つの領域が返る。
    Q₁ : HProp Unit
    Q₁ = 1 ↦ tt ∗ 0 ↦ tt

    seq-live : Seq (0 ↦ tt) (0 ↦ tt) Q₁ Q₁ ∅
    seq-live d p = sep-comm (sep (disjoint-empty-left _) (λ _ r → r) p)

    _ : Q₁ ((∅ ∪ single 0 tt) ∪ single 1 tt)
    _ = seq-comb (0 ↦ tt) (0 ↦ tt) Q₁ Q₁ ∅ seq-live (disjoint-empty-left _) pts
          (disjoint-sym (disjoint-single-left {h = single 0 tt} {a = 1} {w = tt} refl))
          (λ { d pts → sep d pts pts })
