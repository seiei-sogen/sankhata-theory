-- ヒープ述語
--
-- ヒープの断片についての述語と、分離積 `∗` を定義する。
-- 述語は断片で添字付けた帰納的な型の族にしてあるので、パターンで分解すると断片の形が決まる。
--
-- `∗` は結合的かつ可換で、`emp` を単位元に持つ。分離含意 `−∗` は `∗` の右随伴である。
-- 述語どうしの等しさは使わず、含意 `⊢` で述べる。
module SankhataTheory.HProp where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_)
open import SankhataTheory.Heap

private variable
  A X : Type

-- ヒープ述語。ヒープの断片についての命題を、型として表す。
HProp : Type → Type₁
HProp A = Heap A → Type

infix 2 _⊢_

-- 含意。`P` を満たす断片は、どれも `Q` を満たす。
_⊢_ : HProp A → HProp A → Type
P ⊢ Q = ∀ {h} → P h → Q h

-- 空の断片だけが満たす。
data emp {A : Type} : HProp A where
  ε : emp ∅

-- 命題 `p` が成り立ち、断片は空である。
data ⌜_⌝ {A : Type} (p : Type) : HProp A where
  lift : p → ⌜ p ⌝ ∅

infix 7 _↦_

-- アドレス `a` の領域だけを持ち、その中身が `w` である。
data _↦_ {A : Type} (a : Addr) (w : A) : HProp A where
  pts : (a ↦ w) (single a w)

infixr 6 _∗_

-- 分離積。断片を交わらない二つに分け、`P` と `Q` に一つずつ渡す。
data _∗_ {A : Type} (P Q : HProp A) : HProp A where
  sep : ∀ {h₁ h₂} → Disjoint h₁ h₂ → P h₁ → Q h₂ → (P ∗ Q) (h₁ ∪ h₂)

infixr 5 _−∗_

-- 分離含意。`P` を満たす断片を、交わらないように足すと、合わせて `Q` を満たす。
_−∗_ : HProp A → HProp A → HProp A
(P −∗ Q) h = ∀ {h'} → Disjoint h h' → P h' → Q (h ∪ h')

-- ヒープ述語の存在量化と全称量化。
ex all : (X → HProp A) → HProp A
ex {X = X} P h = Σ[ x ∈ X ] P x h
all {X = X} P h = (x : X) → P x h

private variable
  P P' Q Q' S T : HProp A
  h h₁ h₂ : Heap A

emp-union : emp h₁ → emp h₂ → emp (h₁ ∪ h₂)
emp-union ε ε = ε

sep-comm : P ∗ Q ⊢ Q ∗ P
sep-comm {P = P} {Q = Q} (sep d p q) =
  subst (Q ∗ P) (union-comm (disjoint-sym d)) (sep (disjoint-sym d) q p)

sep-assoc : (P ∗ Q) ∗ S ⊢ P ∗ (Q ∗ S)
sep-assoc {P = P} {Q = Q} {S = S} (sep {h₂ = h₃} d (sep {h₁ = h₁} {h₂ = h₂} d₁₂ p q) s) =
  let (d₁ , d₂) = disjoint-union-left-inv d in
  subst (P ∗ (Q ∗ S)) (sym (union-assoc h₁ h₂ h₃))
    (sep (disjoint-union-right d₁₂ d₁) p (sep d₂ q s))

sep-assoc⁻ : P ∗ (Q ∗ S) ⊢ (P ∗ Q) ∗ S
sep-assoc⁻ {P = P} {Q = Q} {S = S} (sep {h₁ = h₁} d p (sep {h₁ = h₂} {h₂ = h₃} d₂₃ q s)) =
  let (d₂ , d₃) = disjoint-union-right-inv d in
  subst ((P ∗ Q) ∗ S) (union-assoc h₁ h₂ h₃)
    (sep (disjoint-union-left d₃ d₂₃) (sep d₂ p q) s)

emp-sep : emp ∗ P ⊢ P
emp-sep (sep _ ε p) = p

emp-sep⁻ : P ⊢ emp ∗ P
emp-sep⁻ p = sep (disjoint-empty-left _) ε p

sep-emp : P ∗ emp ⊢ P
sep-emp {P = P} (sep _ p ε) = subst P (sym (union-empty _)) p

sep-emp⁻ : P ⊢ P ∗ emp
sep-emp⁻ {P = P} p = subst (P ∗ emp) (union-empty _) (sep (disjoint-empty-right _) p ε)

-- `∗` は両側について単調である。
sep-mono : P ⊢ P' → Q ⊢ Q' → P ∗ Q ⊢ P' ∗ Q'
sep-mono f g (sep d p q) = sep d (f p) (g q)

sep-left-comm : P ∗ (Q ∗ S) ⊢ Q ∗ (P ∗ S)
sep-left-comm x = sep-assoc (sep-mono sep-comm (λ s → s) (sep-assoc⁻ x))

-- 分離含意に `P` を渡すと、`Q` が残る。
wand-elim : (P −∗ Q) ∗ P ⊢ Q
wand-elim (sep d f p) = f d p

-- 分離含意は合成できる。
wand-trans : (P −∗ Q) ∗ (Q −∗ S) ⊢ P −∗ S
wand-trans {P = P} {Q = Q} {S = S} t d p = wand-elim {P = Q} {Q = S}
  (sep-mono (λ g → g) (wand-elim {P = P} {Q = Q})
    (sep-assoc (sep-mono sep-comm (λ p → p) (sep d t p))))

sep-interchange : (P ∗ Q) ∗ (S ∗ T) ⊢ (P ∗ S) ∗ (Q ∗ T)
sep-interchange x = sep-assoc⁻ (sep-mono (λ p → p) sep-left-comm (sep-assoc x))

lift-sep : {p : Type} → (⌜ p ⌝ ∗ P) h → p × P h
lift-sep (sep _ (lift x) q) = x , q

lift-sep⁻ : {p : Type} → p → P h → (⌜ p ⌝ ∗ P) h
lift-sep⁻ x q = sep (disjoint-empty-left _) (lift x) q

-- 空の断片の上の述語は複製できる。
emp-dup : emp h → P h → (P ∗ P) h
emp-dup ε p = sep (disjoint-empty-left _) p p
