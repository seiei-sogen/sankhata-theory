-- 依存する対の添字へのレンズ
--
-- 対 `Σ X B` から添字 `X` へのレンズを、`get` を `fst` として、三つの法則とともに定義する
-- (`IndexLens`)。
-- このレンズは、`DependentBorrow` の `keep→lens` と `MaybeBoxed-lens` で使う。
--
-- `X` と `B x` が集合なら、このレンズがあるのは、どの `B x` とも同値な一つの型 `K` があるとき、
-- そのときに限る (`lens→fixed`、`fixed→lens`)。
-- 三つの法則のレンズを持つ集合が、残りの型と `get` の行き先の積と同値になること (補題 17) と、
-- 依存する対の `fst` のレンズがない例 (補題 50) は、Capriotti ほか (2021) で知られている。
module SankhataTheory.IndexLens where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; equivFun; invEq; secEq; retEq; compEquiv; fiber)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2; isProp×; isSetΣ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; Σ≡Prop)
open import Cubical.Functions.Fibration using (fiberEquiv)

-- 対 `Σ X B` の添字へのレンズ。`get` は `fst` である。
record IndexLens {X : Type} (B : X → Type) : Type where
  field
    put : Σ X B → X → Σ X B
    get-put : ∀ s x → put s x .fst ≡ x
    put-get : ∀ s → put s (s .fst) ≡ s
    put-put : ∀ s x x' → put (put s x) x' ≡ put s x'

open IndexLens public

-- 対から添字を除いた残りの型 `Rest` を取り出す。
-- `Rest` の元は、添字を受け取って対を返す関数のうち、どの `put s` も満たす条件 `IsPut` を満たすものである。
-- `Rest` は添字によらず、どの添字 `x` でも `B x` と同値になる。
lens→fixed : {X : Type} {B : X → Type} →
  isSet X → (∀ x → isSet (B x)) → IndexLens B → Σ[ K ∈ Type ] ∀ x → K ≃ B x
lens→fixed {X = X} {B = B} setX setB l = Rest , λ x →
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

-- 添字を書き換えるときは、第二成分を、`K` を通して新しい添字の型に写す。
fixed→lens : {X : Type} {B : X → Type} (K : Type) → (∀ x → K ≃ B x) → IndexLens B
fixed→lens _ e .put (x , y) x' = x' , equivFun (e x') (invEq (e x) y)
fixed→lens _ e .get-put _ _ = refl
fixed→lens _ e .put-get (x , y) = cong (x ,_) (secEq (e x) y)
fixed→lens _ e .put-put (x , y) x' x'' =
  cong (λ k → x'' , equivFun (e x'') k) (retEq (e x') (invEq (e x) y))
