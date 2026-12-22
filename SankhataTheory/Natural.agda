-- 一様な関数は、自然変換である
--
-- 代数と、演算を保つ写像とは圏をなす。型 `τ` は、代数 `A` に `⟦ τ ⟧[ Int A ]` を割り当てる関手である。
-- 値は形と機械整数に分かれるので、この関手は、形ごとの表現可能関手の和である。
--
--   ⟦ τ ⟧[ Int A ] = Σ[ s ∈ Shape τ ] (Pos τ s → Int A) = Σ[ s ∈ Shape τ ] Hom (expr (Pos τ s)) A
--
-- すると米田の補題から、`⟦ σ ⟧` から `⟦ τ ⟧` への自然変換は、形 `s` ごとに `⟦ τ ⟧[ Expr (Pos σ s) ]` の元を選ぶことに当たる。
-- これは `Uniform` の `φ` である。
-- このモジュールは、`Uniform` が、自然変換の `word64` での成分であることと同じだと示す。
module SankhataTheory.Natural where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Uniform

private variable
  σ τ : Ty
  N N' X : Type

open Hom

-- 代数について一般な関数で、演算を保つ写像と可換なもの。
record Natural (σ τ : Ty) : Type₁ where
  field
    at : (A : Alg) → ⟦ σ ⟧[ A .Int ] → ⟦ τ ⟧[ A .Int ]
    natural : {A B : Alg} (h : Hom A B) (v : ⟦ σ ⟧[ A .Int ]) →
      at B (mapPure σ (h .fun) v) ≡ mapPure τ (h .fun) (at A v)

open Natural

extend-natural : {A B : Alg} (h : Hom A B) (ι : X → A .Int) (t : Expr X) →
  valueIn B (h .fun ∘ ι) t ≡ h .fun (valueIn A ι t)
extend-natural h ι (var x) = refl
extend-natural h ι (lit n) = sym (h .fun-const n)
extend-natural {B = B} h ι (binop op t₁ t₂) =
  cong₂ (B .apply op) (extend-natural h ι t₁) (extend-natural h ι t₂) ∙ sym (h .fun-apply op _ _)

mapPure-∘ : (τ : Ty) (g : N → N') (k : X → N) (v : ⟦ τ ⟧[ X ]) →
  mapPure τ g (mapPure τ k v) ≡ mapPure τ (g ∘ k) v
mapPure-∘ u64 g k v = refl
mapPure-∘ (prod a b) g k (x , y) = cong₂ _,_ (mapPure-∘ a g k x) (mapPure-∘ b g k y)
mapPure-∘ (sum a b) g k (inl x) = cong inl (mapPure-∘ a g k x)
mapPure-∘ (sum a b) g k (inr y) = cong inr (mapPure-∘ b g k y)
mapPure-∘ (own a) g k v = mapPure-∘ a g k v

-- 純粋な値は、形と機械整数とに分かれる。
Parts : Ty → Type → Type
Parts σ N = Σ[ s ∈ Shape σ ] (Pos σ s → N)

parts : (σ : Ty) → ⟦ σ ⟧[ N ] → Parts σ N
parts σ v = shape σ v , ints σ v

private
  both : (a b : Ty) → Parts a N → Parts b N → Parts (prod a b) N
  both a b (s , g) (t , k) = (s , t) , λ { (inl p) → g p ; (inr p) → k p }

  same-shape : (σ : Ty) (s : Shape σ) {g k : Pos σ s → N} → ((p : Pos σ s) → g p ≡ k p) →
    Path (Parts σ N) (s , g) (s , k)
  same-shape σ s e i = s , λ p → e p i

-- 機械整数を写しても、形は変わらない。
parts-map : (σ : Ty) (g : N → N') (v : ⟦ σ ⟧[ N ]) →
  parts σ (mapPure σ g v) ≡ (shape σ v , g ∘ ints σ v)
parts-map u64 g v = refl
parts-map (prod a b) g (x , y) =
  same-shape (prod a b) _ (λ { (inl p) → refl ; (inr p) → refl })
  ∙ cong₂ (both a b) (parts-map a g x) (parts-map b g y)
  ∙ same-shape (prod a b) _ (λ { (inl p) → refl ; (inr p) → refl })
parts-map (sum a b) g (inl x) = cong (λ q → inl (q .fst) , q .snd) (parts-map a g x)
parts-map (sum a b) g (inr y) = cong (λ q → inr (q .fst) , q .snd) (parts-map b g y)
parts-map (own a) g v = parts-map a g v

-- 形の各位置に変数を置いた値から、もとの値が写る。
generic : (σ : Ty) (s : Shape σ) → ⟦ σ ⟧[ Expr (Pos σ s) ]
generic σ s = plug σ s var

-- 自然変換の成分は一様である。米田の補題のとおり、変数を置いた値での値だけで決まる。
natural-uniform : (η : Natural σ τ) → Uniform σ τ (η .at word64)
natural-uniform {σ} {τ} η = (λ s → η .at (expr _) (generic σ s)) , λ v →
  cong (η .at word64) (sym (mapPure-plug σ _ (value (ints σ v)) var ∙ plug-ints σ v))
  ∙ η .natural (extend word64 (ints σ v)) (generic σ (shape σ v))

-- 一様な関数は、自然変換の成分である。
uniform-natural : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  Σ[ η ∈ Natural σ τ ] ((v : ⟦ σ ⟧) → η .at word64 v ≡ f v)
uniform-natural {σ} {τ} (φ , eq) = η , λ v → sym (eq v)
  where
  out : (A : Alg) → Parts σ (A .Int) → ⟦ τ ⟧[ A .Int ]
  out A (s , g) = mapPure τ (valueIn A g) (φ s)

  η : Natural σ τ
  η .at A v = out A (parts σ v)
  η .natural {A} {B} h v =
    cong (out B) (parts-map σ (h .fun) v)
    ∙ cong (λ g → mapPure τ g (φ (shape σ v))) (funExt (extend-natural h (ints σ v)))
    ∙ sym (mapPure-∘ τ (h .fun) (valueIn A (ints σ v)) (φ (shape σ v)))
