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
-- 示したこと。どちらも、どの関数 `f` と、どの引数 `x` についても成り立つ。
--
-- - `clean-splits` (予想 `CleanSplits` の証明)。`CleanResult f x` なら、`Splits f x` である。
--   分かれた後方関数は、`splitting f x` である。
-- - `splits-clean` (予想 `SplitsClean` の証明)。逆向き。`Splits f x` なら、`CleanResult f x` である。
--
-- 証明について。
-- 後方関数の組を、`short` と `long` に返された値の組を、引数の側の組に写す、一つの関数とみる。
-- 二つの組が「合う」とは、借り直した印の付いた `short` の参照の値と、`long` の値が、どれも等しいことをいう。
-- どの関数についても、この関数は、合う組を合う組に写し、写した先が合うなら、もとの組も合う。
-- 使うのは、関数の形についての帰納法と、部品ごとの場合分けと、型の構造についての帰納法と、関数の外延性と、
-- 足場のどの型にも違う値が二つあることである。
--
-- 示していないこと。
-- 機械の実行については、このモジュールでは、何も言わない (`TaggedRuns` が扱う)。
-- `CleanResult` は、引数の値に依る。型だけで決まる条件には、していない。
open import SankhataTheory.Allocator

module SankhataTheory.Reborrowed (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (znots)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax using (Ty; u64; prod; sum; own; toℕ; fromℕ)
open import SankhataTheory.Pure using (⟦_⟧)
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

-- ここから、証明。
--
-- 後方関数の組を、`short` と `long` に返された値の組を、引数の側の組に写す、一つの関数とみる (`total`)。
-- 関数の合成は、この関数の合成になる。
-- 二つの組が「合う」(`Agree`) とは、借り直した印の付いた `short` の参照の値と、`long` の値が、どれも等しいことをいう。
-- 借り直した印のない `short` の参照の値は、違っていてよい。
-- どの関数の `total` も、合う組を合う組に写し (`keeps`)、写した先が合うなら、もとも合う (`reflects`)。
private
  variable
    A B : Type

  -- 参照一つについての「合う」。借り直した印の付いた `short` の参照だけが、等しい値を返す。
  Same : (ℓ : Life) → RefTag ℓ → at ℓ short A → at ℓ short A → Type
  Same short false _ _ = Unit
  Same short true q q̃ = q ≡ q̃
  Same long _ _ _ = Unit

  same-refl : (ℓ : Life) (t : RefTag ℓ) (q : at ℓ short A) → Same ℓ t q q
  same-refl short false _ = tt
  same-refl short true _ = refl
  same-refl long _ _ = tt

  same-map : (ℓ : Life) (t : RefTag ℓ) (f : A → B) {q q̃ : at ℓ short A} →
    Same ℓ t q q̃ → Same ℓ t (map-at ℓ short f q) (map-at ℓ short f q̃)
  same-map short false _ _ = tt
  same-map short true f e = cong f e
  same-map long _ _ _ = tt

  same-unmap : (ℓ : Life) (t : RefTag ℓ) (f : A → B) → (∀ a a' → f a ≡ f a' → a ≡ a') →
    {q q̃ : at ℓ short A} → Same ℓ t (map-at ℓ short f q) (map-at ℓ short f q̃) → Same ℓ t q q̃
  same-unmap short false _ _ _ = tt
  same-unmap short true _ inj e = inj _ _ e
  same-unmap long _ _ _ _ = tt

  same-zip : (ℓ : Life) (t : RefTag ℓ) {q q̃ : at ℓ short A} {r r̃ : at ℓ short B} →
    Same ℓ t q q̃ → Same ℓ t r r̃ → Same ℓ t (zip-at ℓ short (q , r)) (zip-at ℓ short (q̃ , r̃))
  same-zip short false _ _ = tt
  same-zip short true e e' = cong₂ _,_ e e'
  same-zip long _ _ _ = tt

  same-unzip : (ℓ : Life) (t : RefTag ℓ) {q q̃ : at ℓ short A} {r r̃ : at ℓ short B} →
    Same ℓ t (zip-at ℓ short (q , r)) (zip-at ℓ short (q̃ , r̃)) → Same ℓ t q q̃ × Same ℓ t r r̃
  same-unzip short false _ = tt , tt
  same-unzip short true e = cong fst e , cong snd e
  same-unzip long _ _ = tt , tt

  -- 写す関数が単射なら、`long` に返す値を写したものも、単射である。
  unmap : (ℓ : Life) (f : A → B) → (∀ a a' → f a ≡ f a' → a ≡ a') →
    {q q̃ : at ℓ long A} → map-at ℓ long f q ≡ map-at ℓ long f q̃ → q ≡ q̃
  unmap short _ _ _ = refl
  unmap long _ inj e = inj _ _ e

  unzip : (ℓ : Life) {v ṽ : at ℓ long A × at ℓ long B} → zip-at ℓ long v ≡ zip-at ℓ long ṽ → v ≡ ṽ
  unzip short _ = refl
  unzip long e = e

  from-inl : A → A ⊎ B → A
  from-inl _ (inl a) = a
  from-inl d (inr _) = d

  from-inr : B → A ⊎ B → B
  from-inr d (inl _) = d
  from-inr _ (inr b) = b

  -- `short` に返された二つの値が、借り直した印の付いた参照のところで、どれも等しい。
  AgreeS : (σ : RTy) (x : gives σ) → Tag σ x → owes σ x short → owes σ x short → Type
  AgreeS (val _) _ _ _ _ = Unit
  AgreeS (ref ℓ _) _ t q q̃ = Same ℓ t q q̃
  AgreeS (σ ⊗ τ) (x , y) (t , t') (q , q') (q̃ , q̃') = AgreeS σ x t q q̃ × AgreeS τ y t' q' q̃'
  AgreeS (σ ⊕ τ) (inl x) t q q̃ = AgreeS σ x t q q̃
  AgreeS (σ ⊕ τ) (inr y) t q q̃ = AgreeS τ y t q q̃
  AgreeS (box σ) x t q q̃ = AgreeS σ x t q q̃

  -- `short` と `long` に返された値の組が、合う。
  Agree : (σ : RTy) (x : gives σ) → Tag σ x → (v ṽ : owes σ x short × owes σ x long) → Type
  Agree σ x t (q , q') (q̃ , q̃') = AgreeS σ x t q q̃ × (q' ≡ q̃')

  -- 後方関数の組を、一つの関数とみたもの。
  total : (f : Fn σ τ) (x : gives σ) →
    owes τ (⟦ f ⟧ᶠ x .fst) short × owes τ (⟦ f ⟧ᶠ x .fst) long → owes σ x short × owes σ x long
  total f x (q , q') = ⟦ f ⟧ᶠ x .snd q .fst , ⟦ f ⟧ᶠ x .snd q .snd q'

  -- 部品の `short` の後方関数は、合う値を合う値に写す。
  keepsᵖ : (p : Prim σ τ) (x : gives σ) (t : Tag σ x) (q q̃ : owes τ (⟦ p ⟧ᵖ x .fst) short) →
    AgreeS τ (⟦ p ⟧ᵖ x .fst) (tagᵖ p x t) q q̃ →
    AgreeS σ x t (⟦ p ⟧ᵖ x .snd short q) (⟦ p ⟧ᵖ x .snd short q̃)
  keepsᵖ (tm _ _) _ _ _ _ _ = tt
  keepsᵖ idf _ _ _ _ e = e
  keepsᵖ swap _ _ _ _ (e , e') = e' , e
  keepsᵖ assoc _ _ _ _ (e , e' , e'') = (e , e') , e''
  keepsᵖ join _ _ _ _ _ = tt , tt
  keepsᵖ split _ _ _ _ _ = tt
  keepsᵖ left _ _ _ _ e = e
  keepsᵖ right _ _ _ _ e = e
  keepsᵖ dist (inl _ , _) _ _ _ e = e
  keepsᵖ dist (inr _ , _) _ _ _ e = e
  keepsᵖ test (inl _) _ _ _ _ = tt
  keepsᵖ test (inr _) _ _ _ _ = tt
  keepsᵖ (drop _) _ _ _ _ e = tt , e
  keepsᵖ new _ _ _ _ e = e
  keepsᵖ take _ _ _ _ e = e
  keepsᵖ exchange _ _ _ _ e = e
  keepsᵖ (end {ℓ = ℓ}) (x , _) (t , _) _ _ e = same-refl ℓ t (keep ℓ short x) , e
  keepsᵖ (toFst {ℓ = ℓ}) (_ , y) t _ _ e = same-map ℓ t (_, y) e
  keepsᵖ (toSnd {ℓ = ℓ}) (x , _) t _ _ e = same-map ℓ t (x ,_) e
  keepsᵖ toOwn _ _ _ _ e = e
  keepsᵖ (toSum {ℓ = ℓ}) (inl _) t _ _ e = same-map ℓ t inl e
  keepsᵖ (toSum {ℓ = ℓ}) (inr _) t _ _ e = same-map ℓ t inr e
  keepsᵖ (both {ℓ = ℓ}) _ t _ _ (e , e') = same-zip ℓ t e e'

  -- 逆向き。写した先が合うなら、もとも合う。部品は、参照が返した値を、捨てずに、単射に運ぶからである。
  reflectsᵖ : (p : Prim σ τ) (x : gives σ) (t : Tag σ x) (q q̃ : owes τ (⟦ p ⟧ᵖ x .fst) short) →
    AgreeS σ x t (⟦ p ⟧ᵖ x .snd short q) (⟦ p ⟧ᵖ x .snd short q̃) →
    AgreeS τ (⟦ p ⟧ᵖ x .fst) (tagᵖ p x t) q q̃
  reflectsᵖ (tm _ _) _ _ _ _ _ = tt
  reflectsᵖ idf _ _ _ _ e = e
  reflectsᵖ swap _ _ _ _ (e , e') = e' , e
  reflectsᵖ assoc _ _ _ _ ((e , e') , e'') = e , e' , e''
  reflectsᵖ join _ _ _ _ _ = tt
  reflectsᵖ split _ _ _ _ _ = tt , tt
  reflectsᵖ left _ _ _ _ e = e
  reflectsᵖ right _ _ _ _ e = e
  reflectsᵖ dist (inl _ , _) _ _ _ e = e
  reflectsᵖ dist (inr _ , _) _ _ _ e = e
  reflectsᵖ test (inl _) _ _ _ _ = tt
  reflectsᵖ test (inr _) _ _ _ _ = tt
  reflectsᵖ (drop _) _ _ _ _ (_ , e) = e
  reflectsᵖ new _ _ _ _ e = e
  reflectsᵖ take _ _ _ _ e = e
  reflectsᵖ exchange _ _ _ _ e = e
  reflectsᵖ end _ _ _ _ (_ , e) = e
  reflectsᵖ (toFst {ℓ = ℓ}) (_ , y) t _ _ e = same-unmap ℓ t (_, y) (λ _ _ → cong fst) e
  reflectsᵖ (toSnd {ℓ = ℓ}) (x , _) t _ _ e = same-unmap ℓ t (x ,_) (λ _ _ → cong snd) e
  reflectsᵖ toOwn _ _ _ _ e = e
  reflectsᵖ (toSum {ℓ = ℓ}) (inl _) t _ _ e = same-unmap ℓ t inl (λ a _ → cong (from-inl a)) e
  reflectsᵖ (toSum {ℓ = ℓ}) (inr _) t _ _ e = same-unmap ℓ t inr (λ b _ → cong (from-inr b)) e
  reflectsᵖ (both {ℓ = ℓ}) _ t _ _ e = same-unzip ℓ t e

  -- 部品の `long` の後方関数は、単射である。
  injᵖ : (p : Prim σ τ) (x : gives σ) (q q̃ : owes τ (⟦ p ⟧ᵖ x .fst) long) →
    ⟦ p ⟧ᵖ x .snd long q ≡ ⟦ p ⟧ᵖ x .snd long q̃ → q ≡ q̃
  injᵖ (tm _ _) _ _ _ _ = refl
  injᵖ idf _ _ _ e = e
  injᵖ swap _ _ _ e = cong (λ v → v .snd , v .fst) e
  injᵖ assoc _ _ _ e = cong (λ v → v .fst .fst , v .fst .snd , v .snd) e
  injᵖ join _ _ _ _ = refl
  injᵖ split _ _ _ _ = refl
  injᵖ left _ _ _ e = e
  injᵖ right _ _ _ e = e
  injᵖ dist (inl _ , _) _ _ e = e
  injᵖ dist (inr _ , _) _ _ e = e
  injᵖ test (inl _) _ _ _ = refl
  injᵖ test (inr _) _ _ _ = refl
  injᵖ (drop _) _ _ _ e = cong snd e
  injᵖ new _ _ _ e = e
  injᵖ take _ _ _ e = e
  injᵖ exchange _ _ _ e = e
  injᵖ end _ _ _ e = cong snd e
  injᵖ (toFst {ℓ = ℓ}) (_ , y) _ _ e = unmap ℓ (_, y) (λ _ _ → cong fst) e
  injᵖ (toSnd {ℓ = ℓ}) (x , _) _ _ e = unmap ℓ (x ,_) (λ _ _ → cong snd) e
  injᵖ toOwn _ _ _ e = e
  injᵖ (toSum {ℓ = ℓ}) (inl _) _ _ e = unmap ℓ inl (λ a _ → cong (from-inl a)) e
  injᵖ (toSum {ℓ = ℓ}) (inr _) _ _ e = unmap ℓ inr (λ b _ → cong (from-inr b)) e
  injᵖ (both {ℓ = ℓ}) _ _ _ e = unzip ℓ e

  -- 関数の `total` は、合う組を合う組に写す。
  -- `shorten` では、借り直した参照が `short` に返した値が、`long` の参照の値になる。
  keeps : (f : Fn σ τ) (x : gives σ) (t : Tag σ x)
    (v ṽ : owes τ (⟦ f ⟧ᶠ x .fst) short × owes τ (⟦ f ⟧ᶠ x .fst) long) →
    Agree τ (⟦ f ⟧ᶠ x .fst) (tagᶠ f x t) v ṽ → Agree σ x t (total f x v) (total f x ṽ)
  keeps (prim p) x t (q , q') (q̃ , q̃') (e , e') = keepsᵖ p x t q q̃ e , cong (⟦ p ⟧ᵖ x .snd long) e'
  keeps (f ⨾ g) x t v ṽ e =
    keeps f x t (total g (⟦ f ⟧ᶠ x .fst) v) (total g (⟦ f ⟧ᶠ x .fst) ṽ)
      (keeps g (⟦ f ⟧ᶠ x .fst) (tagᶠ f x t) v ṽ e)
  keeps (first f) (x , z) (t , s) ((q , r) , (q' , r')) ((q̃ , r̃) , (q̃' , r̃')) ((e , d) , e') =
    let (u , u') = keeps f x t (q , q') (q̃ , q̃') (e , cong fst e') in (u , d) , cong₂ _,_ u' (cong snd e')
  keeps (branch f _) (inl x) t v ṽ e = keeps f x t v ṽ e
  keeps (branch _ g) (inr y) t v ṽ e = keeps g y t v ṽ e
  keeps shorten _ _ _ _ (e , _) = tt , e
  keeps (lend _) _ _ _ _ _ = (tt , tt) , refl

  -- 逆向き。`total` で写した先が合うなら、もとの組も合う。
  reflects : (f : Fn σ τ) (x : gives σ) (t : Tag σ x)
    (v ṽ : owes τ (⟦ f ⟧ᶠ x .fst) short × owes τ (⟦ f ⟧ᶠ x .fst) long) →
    Agree σ x t (total f x v) (total f x ṽ) → Agree τ (⟦ f ⟧ᶠ x .fst) (tagᶠ f x t) v ṽ
  reflects (prim p) x t (q , q') (q̃ , q̃') (e , e') = reflectsᵖ p x t q q̃ e , injᵖ p x q' q̃' e'
  reflects (f ⨾ g) x t v ṽ e =
    reflects g (⟦ f ⟧ᶠ x .fst) (tagᶠ f x t) v ṽ
      (reflects f x t (total g (⟦ f ⟧ᶠ x .fst) v) (total g (⟦ f ⟧ᶠ x .fst) ṽ) e)
  reflects (first f) (x , z) (t , s) ((q , r) , (q' , r')) ((q̃ , r̃) , (q̃' , r̃')) ((e , d) , e') =
    let (u , u') = reflects f x t (q , q') (q̃ , q̃') (e , cong fst e') in (u , d) , cong₂ _,_ u' (cong snd e')
  reflects (branch f _) (inl x) t v ṽ e = reflects f x t v ṽ e
  reflects (branch _ g) (inr y) t v ṽ e = reflects g y t v ṽ e
  reflects shorten _ _ _ _ (_ , e) = e , refl
  reflects (lend _) _ _ _ _ _ = (tt , tt) , refl

  -- 借り直した印の付いた参照がなければ、`short` に返されたどの二つの値も、合う。
  same-clean : (ℓ : Life) (t : RefTag ℓ) → RefClean ℓ t → (q q̃ : at ℓ short A) → Same ℓ t q q̃
  same-clean short false _ _ _ = tt
  same-clean long _ _ _ _ = tt

  agree-clean : (σ : RTy) (x : gives σ) (t : Tag σ x) → Clean σ x t →
    (q q̃ : owes σ x short) → AgreeS σ x t q q̃
  agree-clean (val _) _ _ _ _ _ = tt
  agree-clean (ref ℓ _) _ t c q q̃ = same-clean ℓ t c q q̃
  agree-clean (σ ⊗ τ) (x , y) (t , t') (c , c') (q , q') (q̃ , q̃') =
    agree-clean σ x t c q q̃ , agree-clean τ y t' c' q' q̃'
  agree-clean (σ ⊕ τ) (inl x) t c q q̃ = agree-clean σ x t c q q̃
  agree-clean (σ ⊕ τ) (inr y) t c q q̃ = agree-clean τ y t c q q̃
  agree-clean (box σ) x t c q q̃ = agree-clean σ x t c q q̃

  ref-clean-fresh : (ℓ : Life) → RefClean ℓ (ref-fresh ℓ)
  ref-clean-fresh short = tt
  ref-clean-fresh long = tt

  clean-fresh : (σ : RTy) (x : gives σ) → Clean σ x (fresh σ x)
  clean-fresh (val _) _ = tt
  clean-fresh (ref ℓ _) _ = ref-clean-fresh ℓ
  clean-fresh (σ ⊗ τ) (x , y) = clean-fresh σ x , clean-fresh τ y
  clean-fresh (σ ⊕ τ) (inl x) = clean-fresh σ x
  clean-fresh (σ ⊕ τ) (inr y) = clean-fresh τ y
  clean-fresh (box σ) x = clean-fresh σ x

  -- 足場のどの型にも、違う値が二つある。
  two : (a : Ty) → Σ[ v ∈ ⟦ a ⟧ ] Σ[ v' ∈ ⟦ a ⟧ ] (v ≡ v' → ⊥)
  two u64 = fromℕ 0 , fromℕ 1 , λ e → znots (cong toℕ e)
  two (prod a b) =
    let (v , v' , ne) = two a ; (w , _) = two b in (v , w) , (v' , w) , λ e → ne (cong fst e)
  two (sum a b) = let (v , v' , ne) = two a in inl v , inl v' , λ e → ne (cong (from-inl v) e)
  two (own a) = two a

  -- 逆向き。`short` に返されたどの二つの値も合うなら、借り直した印の付いた参照はない。
  -- 印の付いた参照があれば、その参照に違う値を返す二つの値が、合わない。
  same-all : (ℓ : Life) (t : RefTag ℓ) (v v' : A) → (v ≡ v' → ⊥) →
    ((q q̃ : at ℓ short A) → Same ℓ t q q̃) → RefClean ℓ t
  same-all short false _ _ _ _ = tt
  same-all short true v v' ne h = ne (h v v')
  same-all long _ _ _ _ _ = tt

  all-agree-clean : (σ : RTy) (x : gives σ) (t : Tag σ x) →
    ((q q̃ : owes σ x short) → AgreeS σ x t q q̃) → Clean σ x t
  all-agree-clean (val _) _ _ _ = tt
  all-agree-clean (ref ℓ a) _ t h = let (v , v' , ne) = two a in same-all ℓ t v v' ne h
  all-agree-clean (σ ⊗ τ) (x , y) (t , t') h =
    all-agree-clean σ x t (λ q q̃ → h (q , unchanged τ y short) (q̃ , unchanged τ y short) .fst) ,
    all-agree-clean τ y t' (λ q q̃ → h (unchanged σ x short , q) (unchanged σ x short , q̃) .snd)
  all-agree-clean (σ ⊕ τ) (inl x) t h = all-agree-clean σ x t h
  all-agree-clean (σ ⊕ τ) (inr y) t h = all-agree-clean τ y t h
  all-agree-clean (box σ) x t h = all-agree-clean σ x t h

-- 分かれた後方関数。`long` の後方関数は、`short` に、中身を変えずに返したときのものを取る。
splitting : (f : Fn σ τ) (x : gives σ) → Apart σ τ x (⟦ f ⟧ᶠ x .fst)
splitting f x short q = ⟦ f ⟧ᶠ x .snd q .fst
splitting {τ = τ} f x long = ⟦ f ⟧ᶠ x .snd (unchanged τ (⟦ f ⟧ᶠ x .fst) short) .snd

-- 予想 1 の証明。
-- 結果の値に、借り直した印の付いた参照がなければ、`short` に返されたどの二つの値も合う。
-- `total` は、合う組を合う組に写すので、`long` の後方関数は、`short` に返された値に依らない。
clean-splits : CleanSplits
clean-splits {σ} {τ} f x c = splitting f x , λ q →
  cong (⟦ f ⟧ᶠ x .snd q .fst ,_) (funExt λ q' →
    keeps f x (fresh σ x) (q , q') (unchanged τ (⟦ f ⟧ᶠ x .fst) short , q')
      (agree-clean τ (⟦ f ⟧ᶠ x .fst) (tagᶠ f x (fresh σ x)) c q (unchanged τ (⟦ f ⟧ᶠ x .fst) short) , refl)
      .snd)

-- 予想 2 の証明。
-- 後方関数の組が分かれるなら、`short` に返されたどの二つの値についても、`total` で写した先が合う。
-- 引数の参照には、借り直した印がないからである。
-- `total` は「合う」を逆向きにも運ぶので、`short` に返されたどの二つの値も合う。
-- だから、結果の値に、借り直した印の付いた参照はない。
splits-clean : SplitsClean
splits-clean {σ} {τ} f x (k , e) =
  all-agree-clean τ (⟦ f ⟧ᶠ x .fst) (tagᶠ f x (fresh σ x)) λ q q̃ →
    reflects f x (fresh σ x) (q , u) (q̃ , u)
      (agree-clean σ x (fresh σ x) (clean-fresh σ x) (⟦ f ⟧ᶠ x .snd q .fst) (⟦ f ⟧ᶠ x .snd q̃ .fst) ,
       cong (λ b → b .snd u) (e q) ∙ sym (cong (λ b → b .snd u) (e q̃))) .fst
  where
  u : owes τ (⟦ f ⟧ᶠ x .fst) long
  u = unchanged τ (⟦ f ⟧ᶠ x .fst) long

-- 例。二つの定理を、具体的な関数に当てる。
module Example where
  -- `shorten` だけの関数。結果は、借り直した参照である。後方関数の組は分かれない。
  shorten-no-split : ∀ {a} (x : ⟦ a ⟧) → Splits {ref long a} {ref short a} shorten x → ⊥
  shorten-no-split {a} x s = splits-clean {ref long a} {ref short a} shorten x s

  -- 借り直して、すぐ使い終える関数 `ended`。借り直した参照は残らない。後方関数の組は分かれる。
  ended-splits : ∀ {a σ} (x : ⟦ a ⟧) (z : gives σ) → Splits {ref long a ⊗ σ} {σ} ended (x , z)
  ended-splits {a} {σ} x z = clean-splits {ref long a ⊗ σ} {σ} ended (x , z) (clean-fresh σ z)

  -- `long` の参照と `short` の参照を受け取り、`long` のほうを借り直す。
  -- 借り直したほうを使い終えて、もとから `short` のほうを返す。後方関数の組は分かれる。
  keep-native : Fn (ref long u64 ⊗ ref short u64) (ref short u64)
  keep-native = first shorten ⨾ prim end

  keep-native-splits : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → Splits keep-native v
  keep-native-splits v = clean-splits keep-native v tt

  -- 分かれた `long` の後方関数は、`long` の参照に、もとの中身を返す。
  _ : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → keep-native-splits v .fst long tt ≡ (v .fst , tt)
  _ = λ _ → refl

  -- 逆向きの定理 `splits-clean` を、成り立つ向きに当てる。この型は、定義を開くと `Unit` になるので、
  -- `splits-clean` の中身を確かめる例ではない。中身を通るのは、`⊥` を導く例 (`shorten-no-split` など) である。
  _ : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → CleanResult keep-native v
  _ = λ v → splits-clean keep-native v (keep-native-splits v)

  -- もとから `short` のほうを使い終えて、借り直したほうを返す。後方関数の組は分かれない。
  keep-borrowed : Fn (ref long u64 ⊗ ref short u64) (ref short u64)
  keep-borrowed = first shorten ⨾ prim swap ⨾ prim end

  keep-borrowed-no-split : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → Splits keep-borrowed v → ⊥
  keep-borrowed-no-split v s = splits-clean keep-borrowed v s

  -- 和の左の枝でだけ借り直す。分かれるかどうかは、引数の値で決まる。
  by-branch : Fn ((ref long u64 ⊕ ref short u64) ⊗ ref short u64) (ref short u64)
  by-branch = first (branch shorten (prim idf)) ⨾ prim swap ⨾ prim end

  by-branch-inr : (x y : ⟦ u64 ⟧) → Splits by-branch (inr x , y)
  by-branch-inr x y = clean-splits by-branch (inr x , y) tt

  by-branch-inl : (x y : ⟦ u64 ⟧) → Splits by-branch (inl x , y) → ⊥
  by-branch-inl x y s = splits-clean by-branch (inl x , y) s

  -- 借り直した参照から、中への参照を二つ作り、片方だけを使い終える。もう片方が残るので、分かれない。
  keep-half : Fn (ref long (prod (own u64) (own u64))) (ref short u64)
  keep-half = shorten ⨾ prim both ⨾ prim end

  keep-half-no-split : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → Splits keep-half v → ⊥
  keep-half-no-split v s = splits-clean keep-half v s

  -- 借り直した参照を、領域に入れ、取り出してから、使い終える。印は領域の中でも運ばれる。分かれる。
  through-box : Fn (ref long u64 ⊗ ref short u64) (ref short u64)
  through-box = first (shorten ⨾ prim new ⨾ prim take) ⨾ prim end

  through-box-splits : (v : ⟦ u64 ⟧ × ⟦ u64 ⟧) → Splits through-box v
  through-box-splits v = clean-splits through-box v tt
