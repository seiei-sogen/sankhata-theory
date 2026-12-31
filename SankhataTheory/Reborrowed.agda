-- 借り直した参照の印と、後方関数の組が分かれる関数と引数の組
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、関数 `f` と引数 `x` の組について、
-- 純粋な意味 `⟦ f ⟧ᶠ x` の後方関数の組が、ライフタイムごとの関数に分かれること (`Splits`) を、
-- 値の中の参照に付けた印で言い直す。機械は、出てこない。
--
-- 印 (`Tag`) は、値の中の `short` の参照ごとに、`long` の参照を借り直したものかどうかを書く。
-- `shorten` が作った参照には、借り直した印を付ける。
-- 部品は、印を、もとの参照から、そこから作った参照へ、そのまま運ぶ (`tagᵖ`)。
-- 引数の参照は、どれも、借り直したものでないとして始める (`fresh`)。
-- `CleanResult f x` は、`f` を `x` に使った結果の値に、借り直した印の付いた参照が、一つも残っていないことをいう。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
--
-- - `CleanSplits`。結果の値に、借り直した印の付いた参照が残っていなければ、後方関数の組は分かれる。
-- - `SplitsClean`。逆向き。後方関数の組が分かれるなら、結果の値に、借り直した印の付いた参照は残っていない。
open import SankhataTheory.Allocator

module SankhataTheory.Reborrowed (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.TwoLifetimes L

private variable
  σ τ : RTy

-- 参照一つの印。`short` の参照には、`long` の参照を借り直したものか (`true`)、そうでないか (`false`) を書く。
-- `long` の参照には、書くことがない。
RefTag : Life → Type
RefTag short = Bool
RefTag long = Unit

-- 値 `x` の中の参照ごとの印。和では、値が選んだ枝の中の参照にだけ、印がある。
Tag : (σ : RTy) → gives σ → Type
Tag (val _) _ = Unit
Tag (ref ℓ _) _ = RefTag ℓ
Tag (σ ⊗ τ) (x , y) = Tag σ x × Tag τ y
Tag (σ ⊕ τ) (inl x) = Tag σ x
Tag (σ ⊕ τ) (inr y) = Tag τ y
Tag (box σ) x = Tag σ x

-- どの参照も、借り直したものでない、という印。
ref-fresh : (ℓ : Life) → RefTag ℓ
ref-fresh short = false
ref-fresh long = tt

fresh : (σ : RTy) (x : gives σ) → Tag σ x
fresh (val _) _ = tt
fresh (ref ℓ _) _ = ref-fresh ℓ
fresh (σ ⊗ τ) (x , y) = fresh σ x , fresh τ y
fresh (σ ⊕ τ) (inl x) = fresh σ x
fresh (σ ⊕ τ) (inr y) = fresh τ y
fresh (box σ) x = fresh σ x

-- 借り直した印の付いた参照が、一つもない。
RefClean : (ℓ : Life) → RefTag ℓ → Type
RefClean short false = Unit
RefClean short true = ⊥
RefClean long _ = Unit

Clean : (σ : RTy) (x : gives σ) → Tag σ x → Type
Clean (val _) _ _ = Unit
Clean (ref ℓ _) _ t = RefClean ℓ t
Clean (σ ⊗ τ) (x , y) (t , t') = Clean σ x t × Clean τ y t'
Clean (σ ⊕ τ) (inl x) t = Clean σ x t
Clean (σ ⊕ τ) (inr y) t = Clean τ y t
Clean (box σ) x t = Clean σ x t

-- 部品が、印をどう運ぶか。参照から作った参照は、もとの参照の印を持つ。使い終えた参照の印は、消える。
tagᵖ : (p : Prim σ τ) (x : gives σ) → Tag σ x → Tag τ (⟦ p ⟧ᵖ x .fst)
tagᵖ (tm _ _) _ _ = tt
tagᵖ idf _ t = t
tagᵖ swap (x , y) (t , t') = t' , t
tagᵖ assoc ((x , y) , z) ((t , t') , t'') = t , t' , t''
tagᵖ join _ _ = tt
tagᵖ split _ _ = tt , tt
tagᵖ left _ t = t
tagᵖ right _ t = t
tagᵖ dist (inl x , z) t = t
tagᵖ dist (inr y , z) t = t
tagᵖ test (inl x) _ = tt
tagᵖ test (inr y) _ = tt
tagᵖ (drop _) (_ , z) (_ , t) = t
tagᵖ new _ t = t
tagᵖ take _ t = t
tagᵖ exchange (x , v) t = t
tagᵖ end (x , z) (_ , t) = t
tagᵖ toFst (x , y) t = t
tagᵖ toSnd (x , y) t = t
tagᵖ toOwn x t = t
tagᵖ toSum (inl x) t = t
tagᵖ toSum (inr y) t = t
tagᵖ both v t = t , t

-- 関数が、印をどう運ぶか。`shorten` の結果には、借り直した印を付ける。
-- `lend` の結果は、参照を含まない。貸した先の関数の中の印は、外に出ない。
tagᶠ : (f : Fn σ τ) (x : gives σ) → Tag σ x → Tag τ (⟦ f ⟧ᶠ x .fst)
tagᶠ (prim p) x t = tagᵖ p x t
tagᶠ (f ⨾ g) x t = tagᶠ g (⟦ f ⟧ᶠ x .fst) (tagᶠ f x t)
tagᶠ (first f) (x , z) (t , s) = tagᶠ f x t , s
tagᶠ (branch f _) (inl x) t = tagᶠ f x t
tagᶠ (branch _ g) (inr y) t = tagᶠ g y t
tagᶠ shorten _ _ = true
tagᶠ (lend _) _ _ = tt , tt

-- 関数 `f` と引数 `x` について、純粋な意味の後方関数の組が、ライフタイムごとの関数に分かれる。
-- `long` の後方関数が、`short` の終わりに渡された値に依らない。`LifetimeOrder.SplitEither` の仮定と同じ形である。
Splits : (f : Fn σ τ) (x : gives σ) → Type
Splits {σ} {τ} f x = Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long))

-- 関数 `f` を引数 `x` に使った結果の値に、借り直した印の付いた参照が、一つも残っていない。
-- 引数の参照は、どれも、借り直したものでないとして始める。
CleanResult : (f : Fn σ τ) (x : gives σ) → Type
CleanResult {σ} {τ} f x = Clean τ (⟦ f ⟧ᶠ x .fst) (tagᶠ f x (fresh σ x))

-- 予想 1。結果の値に、借り直した印の付いた参照が残っていなければ、後方関数の組は分かれる。
CleanSplits : Type
CleanSplits = ∀ {σ τ} (f : Fn σ τ) (x : gives σ) → CleanResult f x → Splits f x

-- 予想 2。予想 1 の逆向き。後方関数の組が分かれるなら、結果の値に、借り直した印の付いた参照は残っていない。
SplitsClean : Type
SplitsClean = ∀ {σ τ} (f : Fn σ τ) (x : gives σ) → Splits f x → CleanResult f x
