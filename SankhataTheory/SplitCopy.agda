-- 後方関数が分かれる関数の実行が、別々の二つの分離含意を残す場合
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、`LifetimeOrder.SplitEither` を、
-- 参照の指す先の型が領域を持たない (`Copy`) 場合に限って調べる。
-- 使う道具は、言語によらない補題 `OneOrder.one-apart-no-common` である。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
--
-- `CopyRefs σ` は、型 `σ` の中の参照の指す先の型が、どれも領域を持たないことをいう。
-- 参照でない成分 (`val`) の型と、`box` の指す先は、領域を持ってよい。
--
-- 示したこと。
--
-- - `owed-exact`。`CopyRefs σ` なら、ライフタイムの終わりに返す述語 (`Owed`) を満たす断片は、あっても一つである。
-- - `owed-exact-any-fails`。`owed-exact` から `CopyRefs σ` を外した文は、成り立たない。
--   指す先の型が `own u64` の参照では、指す先の領域の番地が違う二つの断片が、同じ値を返す述語を満たす。
--
-- 示していないこと。
-- 予想 3、4 は、まだ証明していない。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopy (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Nat using (znots; discreteℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import SankhataTheory.Syntax using (Ty; u64; prod; sum; own; Copy; Word64; toℕ; fromℕ)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; prod; inl; inr; own; R-copy)
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L using (At; hole-root)
open import SankhataTheory.Reference L using (Around; Points)
open import SankhataTheory.BothOrders using (unemp)
open import SankhataTheory.OneOrder using (Exact; NoCommon; one-apart-no-common)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either; rep-room)

-- 型の中の参照の指す先の型が、どれも、領域を持たない (`Copy`)。
CopyRefs : RTy → Type
CopyRefs (val _) = Unit
CopyRefs (ref _ a) = Copy a
CopyRefs (σ ⊗ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (σ ⊕ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (box σ) = CopyRefs σ

-- 予想 1。参照の指す先の型が領域を持たなければ、ライフタイムの終わりに返す述語を満たす断片は、あっても一つである。
OwedExact : Type
OwedExact = ∀ {σ} → CopyRefs σ → (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 2。予想 1 から、指す先の型が領域を持たないことを外した文。
OwedExactAny : Type
OwedExactAny = ∀ {σ} (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 3。結果の表現と交わらない残りの断片が、`short`、`long` の順に使え、後方関数の組が、
-- ライフタイムごとの関数 `k` に分かれた形をしているなら、残りは、別々に使える。
-- 引数の型と結果の型の、参照の指す先の型は、どれも、領域を持たないとする。
SplitRest : Type
SplitRest = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) (k : Apart σ τ x y)
  (w' : Val) (a h : Heap Val) → Rep τ y g' w' a → Disjoint a h →
  ShortFirst σ τ x g y g' (λ q → k short q , k long) h → Either σ τ x g y g' k h

-- 予想 4。`LifetimeOrder.SplitEither` を、参照の指す先の型が領域を持たない場合に限った文。
-- 純粋な意味の後方関数の組が、ライフタイムごとの関数 `k` に分かれる関数の実行は、別々の二つの分離含意を残す。
SplitEitherCopy : Type
SplitEitherCopy = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))

-- ここから、予想 1 と 2 の証明。

private
  inlᵛ inrᵛ : Val → Val
  inlᵛ = inl
  inrᵛ = inr

-- `Copy` の型の値を表す機械の値は、一つに決まる。
R-fun : ∀ {a v w w'} {h₁ h₂ : Heap Val} → Copy a → R a v w h₁ → R a v w' h₂ → w ≡ w'
R-fun _ (u64 _) (u64 _) = refl
R-fun (c₁ , c₂) (prod (sep _ r₁ r₂)) (prod (sep _ r₁' r₂')) = cong₂ pair (R-fun c₁ r₁ r₁') (R-fun c₂ r₂ r₂')
R-fun (c , _) (inl r) (inl r') = cong inlᵛ (R-fun c r r')
R-fun (_ , c) (inr r) (inr r') = cong inrᵛ (R-fun c r r')

-- 指す先の型が領域を持たなければ、場所の表現を満たす断片は、あっても一つである。
points-exact : ∀ {a} → Copy a → (l : Place) (C : Around l) (q : ⟦ a ⟧) → Exact (Points l C a q)
points-exact c (p , o) (C , hC) q (w , sep d pts r) (w' , sep d' pts r') =
  cong₂ (λ u k → single p (C u) ∪ k) (R-fun c r r') (unemp (R-copy c r) ∙ sym (unemp (R-copy c r')))

-- 予想 1 の証明。
owed-exact : OwedExact
owed-exact {val _} _ x g ℓ q ε ε = refl
owed-exact {ref short a} c x (l , C) short q o o' = points-exact c l C q o o'
owed-exact {ref long a} c x (l , C) long q o o' = points-exact c l C q o o'
owed-exact {ref short a} c x (l , C) long q ε ε = refl
owed-exact {ref long a} c x (l , C) short q ε ε = refl
owed-exact {σ ⊗ τ} (c , c') (x , y) (g , g') ℓ (q , q') (sep d o₁ o₂) (sep d' o₁' o₂') =
  cong₂ _∪_ (owed-exact {σ} c x g ℓ q o₁ o₁') (owed-exact {τ} c' y g' ℓ q' o₂ o₂')
owed-exact {σ ⊕ τ} (c , _) (inl x) g ℓ q o o' = owed-exact {σ} c x g ℓ q o o'
owed-exact {σ ⊕ τ} (_ , c) (inr y) g ℓ q o o' = owed-exact {τ} c y g ℓ q o o'
owed-exact {box σ} c x g ℓ q o o' = owed-exact {σ} c x g ℓ q o o'

-- 予想 2 の反例。指す先が `own u64` の参照は、指す先の領域の番地が違う二つの断片で、同じ値を返せる。
owed-exact-any-fails : ¬ OwedExactAny
owed-exact-any-fails H =
  ¬just≡nothing (λ i → H {σ = ref short (own u64)} n ((0 , []) , (λ w → w) , hole-root) short n
    (frag 1 (disjoint-single-left {h = single 1 (int n) ∪ ∅} {a = 0} {w = addr 1} refl))
    (frag 2 (disjoint-single-left {h = single 2 (int n) ∪ ∅} {a = 0} {w = addr 2} refl)) i 1)
  where
  n = fromℕ 0

  frag : (p : Addr) → Disjoint (single 0 (addr p)) (single p (int n) ∪ ∅) →
    At 0 (λ w → w) (own u64) n (single 0 (addr p) ∪ (single p (int n) ∪ ∅))
  frag p d = addr p , sep d pts (own (sep (disjoint-empty-right (single p (int n))) pts (u64 ε)))
