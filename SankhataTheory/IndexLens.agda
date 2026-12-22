-- 依存する対の添字へのレンズ
--
-- 対 `Σ X B` から添字 `X` へのレンズを、`get` を `fst` として、三つの法則とともに定義する
-- (`IndexLens`)。依存する対の添字を貸して返すことを、純粋な値だけで見たものである。
--
-- `X` と `B x` が集合なら、このレンズがあるのは、`B` が命題切り詰め `∥ X ∥₁` を通るとき、
-- そのときに限る (`lens→factors`、`factors→lens`)。
-- `∥ X ∥₁` の二つの元は等しいので、このとき `B x` は、どの添字 `x` でも互いに同値になる。
module SankhataTheory.IndexLens where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; equivFun; invEq; secEq; retEq; compEquiv; fiber)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2; isProp×; isSetΣ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; Σ≡Prop)
open import Cubical.Functions.Fibration using (fiberEquiv)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)

-- 対 `Σ X B` の添字へのレンズ。`get` は `fst` である。
record IndexLens {X : Type} (B : X → Type) : Type where
  field
    put : Σ X B → X → Σ X B
    get-put : ∀ s x → put s x .fst ≡ x
    put-get : ∀ s → put s (s .fst) ≡ s
    put-put : ∀ s x x' → put (put s x) x' ≡ put s x'

open IndexLens public

-- 型の族 `B` が `∥ X ∥₁` を通る。
Factors : {X : Type} → (X → Type) → Type₁
Factors {X = X} B = Σ[ G ∈ (∥ X ∥₁ → Type) ] ∀ x → G ∣ x ∣₁ ≃ B x

-- 対から添字を除いた残りの型 `Rest` を取り出す。
-- `Rest` の元は、添字を受け取って対を返す関数のうち、`put s` の形のものである。
-- `Rest` は添字によらず、どの添字 `x` でも `B x` と同値になる。
lens→factors : {X : Type} {B : X → Type} →
  isSet X → (∀ x → isSet (B x)) → IndexLens B → Factors B
lens→factors {X = X} {B = B} setX setB l = (λ _ → Rest) , λ x →
  compEquiv (isoToEquiv (iso (at x) (rest x) (at-rest x) (rest-at x))) (fiberEquiv B x)
  where
  IsPut : (X → Σ X B) → Type
  IsPut f = (∀ x → f x .fst ≡ x) × (∀ x x' → l .put (f x) x' ≡ f x')
  Rest : Type
  Rest = Σ[ f ∈ (X → Σ X B) ] IsPut f
  isPropIsPut : ∀ f → isProp (IsPut f)
  isPropIsPut _ = isProp× (isPropΠ λ _ → setX _ _) (isPropΠ2 λ _ _ → isSetΣ setX setB _ _)
  at : ∀ x → Rest → fiber (fst {B = B}) x
  at x (f , p , _) = f x , p x
  rest : ∀ x → fiber (fst {B = B}) x → Rest
  rest _ (s , _) = l .put s , l .get-put s , l .put-put s
  at-rest : ∀ x s → at x (rest x s) ≡ s
  at-rest _ (s , e) = Σ≡Prop (λ _ → setX _ _) (cong (l .put s) (sym e) ∙ l .put-get s)
  rest-at : ∀ x r → rest x (at x r) ≡ r
  rest-at x (_ , _ , q) = Σ≡Prop isPropIsPut (funExt (q x))

-- `B` が `∥ X ∥₁` を通るなら、添字を書き換えたときに、第二成分を `∥ X ∥₁` の道に沿って運べる。
factors→lens : {X : Type} {B : X → Type} → Factors B → IndexLens B
factors→lens (G , e) = record
  { put = λ (x , y) x' → x' , equivFun (e x') (move x x' (invEq (e x) y))
  ; get-put = λ _ _ → refl
  ; put-get = λ (x , y) → cong (x ,_)
      (cong (equivFun (e x)) (one _ refl _ ∙ transportRefl _) ∙ secEq (e x) y)
  ; put-put = λ (x , y) x' x'' → cong (x'' ,_) (cong (equivFun (e x''))
      (cong (move x' x'') (retEq (e x') _) ∙ sym (substComposite G _ _ _) ∙ one _ _ _))
  }
  where
  move : ∀ x x' → G ∣ x ∣₁ → G ∣ x' ∣₁
  move x x' = subst G (squash₁ ∣ x ∣₁ ∣ x' ∣₁)
  -- どの道に沿って運んでも同じである。
  one : ∀ {t t'} (p q : t ≡ t') g → subst G p g ≡ subst G q g
  one p q g = cong (λ p → subst G p g) (isProp→isSet squash₁ _ _ p q)
