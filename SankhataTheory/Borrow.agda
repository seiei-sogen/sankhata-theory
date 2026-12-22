-- 借用
--
-- 借りた場所の表現と、持ち主の表現を二つに割る補題を置く。
-- 持ち主の表現は、焦点の表現と、焦点を書き換えたあとに持ち主の表現へ戻す分離含意とに分かれる
-- (`lend-fst`、`lend-snd`、`lend-inl`、`lend-inr`、`lend-own`)。
--
-- 貸し出しの間、分離含意はフレームに入る。
-- 返すときは、事後条件の中で分離含意に焦点を渡すだけである (`triple-lend`)。
-- 機械の命令は要らず、分離含意を表す機械の値もない。
open import SankhataTheory.Allocator

module SankhataTheory.Borrow (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (just; nothing; map-Maybe)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L

private variable
  B X : Type
  a b : Ty
  k : ℕ
  p q : Addr
  o : Offset
  C : Val → Val
  w w₁ w₂ : Val
  P E : HProp Val
  F G : X → HProp Val
  Q : B → HProp Val
  m : M B

-- 場所にある値が、純粋な値 `x` を表す。
-- 場所は、アドレス `p` の領域のうち、`C` の穴の部分である。
At : Addr → (Val → Val) → (a : Ty) → ⟦ a ⟧ → HProp Val
At p C a x = ex λ w → p ↦ C w ∗ R a x w

-- `own` の値の表現は、領域全体を占める場所の表現である。
own-at : ∀ {x} → At p (λ w → w) a x ⊢ R (own a) x (addr p)
own-at (_ , r) = own r

-- 領域全体を占める穴。
hole-root : Hole [] (λ w → w)
hole-root .filled _ = refl

-- 穴の中の値の成分 `δ` も、位置を一つ進めた穴である。
hole-part : (C : Val → Val) (δ : Dir) (K : Val → Val) → (∀ w → focus (K w) δ ≡ just (w , K)) →
  Hole o C → Hole (δ ∷ o) (λ w → C (K w))
hole-part C δ K e hC .filled w =
  cong (Maybe.rec nothing λ (v , k) → map-Maybe (λ (v' , k') → v' , λ x → k (k' x)) (focus v δ))
    (hC .filled (K w)) ∙
  cong (map-Maybe λ (v , k) → v , λ x → C (k x)) (e w)

-- 場所の表現を、焦点の表現 `F x` と、焦点を書き換えたあとに場所の表現へ戻す分離含意とに分ける。

lend-fst : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x y} → p ↦ C (pair w₁ w₂) ∗ (R a x w₁ ∗ R b y w₂) ⊢
  At p (λ w → C (pair w w₂)) a x ∗
    all λ x' → At p (λ w → C (pair w w₂)) a x' −∗ At p C (prod a b) (x' , y)
lend-fst C w₁ w₂ r = sep-mono (λ s → w₁ , s)
  (λ r₂ x' d (w , s) → pair w w₂ ,
    sep-mono (λ z → z) (λ z → prod (sep-comm z)) (sep-left-comm (sep d r₂ s)))
  (sep-assoc⁻ r)

lend-snd : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x y} → p ↦ C (pair w₁ w₂) ∗ (R a x w₁ ∗ R b y w₂) ⊢
  At p (λ w → C (pair w₁ w)) b y ∗
    all λ y' → At p (λ w → C (pair w₁ w)) b y' −∗ At p C (prod a b) (x , y')
lend-snd C w₁ w₂ r = sep-mono (λ s → w₂ , s)
  (λ r₁ y' d (w , s) → pair w₁ w , sep-mono (λ z → z) prod (sep-left-comm (sep d r₁ s)))
  (sep-assoc⁻ (sep-mono (λ z → z) sep-comm r))

lend-inl : (C : Val → Val) (w : Val) → ∀ {x} → p ↦ C (inl w) ∗ R a x w ⊢
  At p (λ w → C (inl w)) a x ∗ all λ x' → At p (λ w → C (inl w)) a x' −∗ At p C (sum a b) (inl x')
lend-inl C w r = sep-comm
  (sep (disjoint-empty-left _) (λ x' d (w , s) → inl w , sep-mono (λ z → z) inl s) (w , r))

lend-inr : (C : Val → Val) (w : Val) → ∀ {y} → p ↦ C (inr w) ∗ R b y w ⊢
  At p (λ w → C (inr w)) b y ∗ all λ y' → At p (λ w → C (inr w)) b y' −∗ At p C (sum a b) (inr y')
lend-inr C w r = sep-comm
  (sep (disjoint-empty-left _) (λ y' d (w , s) → inr w , sep-mono (λ z → z) inr s) (w , r))

lend-own : (C : Val → Val) (q : Addr) (w : Val) → ∀ {x} →
  p ↦ C (addr q) ∗ (q ↦ w ∗ R a x w) ⊢
  At q (λ w → w) a x ∗ all λ x' → At q (λ w → w) a x' −∗ At p C (own a) x'
lend-own C q w r = sep-comm (sep-mono (λ z x' d (_ , s) → addr q , sep d z (own s)) (λ s → w , s) r)

-- 借用の規則。`P` を焦点 `F x` と分離含意に分け、`m` に焦点だけを貸す。
-- `m` が焦点を `F x'` にして終わると、その断片はそのまま `G x'` を満たす。
triple-lend : ∀ {x x' : X} → P ⊢ F x ∗ all (λ x → F x −∗ G x) →
  CountedTriple k (F x ∗ E) m (λ r → F x' ∗ Q r) → CountedTriple k (P ∗ E) m (λ r → G x' ∗ Q r)
triple-lend {F = F} {G = G} {x' = x'} hP hm =
  triple-conseq
    (λ r → sep-assoc⁻ (sep-mono (λ z → z) sep-comm (sep-assoc (sep-mono hP (λ z → z) r))))
    (triple-frame (all λ x → F x −∗ G x) hm)
    (λ _ r → sep-mono {P' = G x'} (λ s → wand-elim {Q = G x'} (sep-mono (λ g → g x') (λ z → z) s))
      (λ z → z)
      (sep-assoc⁻ (sep-comm r)))
