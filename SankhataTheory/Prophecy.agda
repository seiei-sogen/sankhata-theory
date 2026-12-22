-- 予言による読み方と、後方関数による読み方
--
-- 借りた場所を使う手続きの純粋な意味には、二通りの書き方がある。
-- 後方関数では、場所の今の中身から、最後の中身と結果とを返す関数と読む (Aeneas)。`act` はこの形である。
-- 予言では、借用を「今の中身と最後の中身」の対と読み、手続きを、対と結果の間の関係と読む (RustHorn)。
-- 最後の中身は、借りるときに先に決めておく。場所を手放すときに、そのときの中身と等しいという条件を足す。
--
-- 二級の借用では、二つは同じことを言っている (`foresee-act`、`foresee-unique`)。
module SankhataTheory.Prophecy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; _∷_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; ≡-×)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure

private variable
  Δ : List Ty
  u : Usage
  a τ : Ty
  c : Cmd

-- 手続きは、今の中身が `x`、最後の中身が `x'` の借用を受け取り、`t` を返す。
Foresee : HasCmd Δ u a c τ → (x x' : ⟦ a ⟧) → Env Δ → ⟦ τ ⟧ → Type
Foresee (exchange d) x x' γ t = (x' ≡ denote d γ) × (t ≡ x)
Foresee (ret d) x x' γ t = (x' ≡ x) × (t ≡ denote d γ)
-- 借用を、途中の中身 `y` を最後の中身とする借用と、`y` を今の中身とする借用とに分ける。
Foresee {a = a} (seq {σ = σ} _ c₁ c₂) x x' γ t =
  Σ[ y ∈ ⟦ a ⟧ ] Σ[ s ∈ ⟦ σ ⟧ ] Foresee c₁ x y γ s × Foresee c₂ y x' (s , γ) t
Foresee (onFst c) (x , y) (x' , y') γ t = Foresee c x x' γ t × (y' ≡ y)
Foresee (onSnd c) (x , y) (x' , y') γ t = (x' ≡ x) × Foresee c y y' γ t
Foresee (onOwn c) x x' γ t = Foresee c x x' γ t
Foresee (onSum c₁ c₂) (inl x) (inl x') γ t = Foresee c₁ x x' γ t
Foresee (onSum c₁ c₂) (inl x) (inr y') γ t = ⊥
Foresee (onSum c₁ c₂) (inr y) (inl x') γ t = ⊥
Foresee (onSum c₁ c₂) (inr y) (inr y') γ t = Foresee c₂ y y' γ t

-- 後方関数が返す最後の中身と結果は、予言の条件を満たす。
foresee-act : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) →
  Foresee d x (act d x γ .fst) γ (act d x γ .snd)
foresee-act (exchange d) x γ = refl , refl
foresee-act (ret d) x γ = refl , refl
foresee-act (seq _ c₁ c₂) x γ = _ , _ , foresee-act c₁ x γ , foresee-act c₂ _ _
foresee-act (onFst c) (x , y) γ = foresee-act c x γ , refl
foresee-act (onSnd c) (x , y) γ = refl , foresee-act c y γ
foresee-act (onOwn c) x γ = foresee-act c x γ
foresee-act (onSum c₁ c₂) (inl x) γ = foresee-act c₁ x γ
foresee-act (onSum c₁ c₂) (inr y) γ = foresee-act c₂ y γ

-- 予言の条件を満たす最後の中身と結果は、後方関数が返すものだけである。
foresee-unique : (d : HasCmd Δ u a c τ) (x x' : ⟦ a ⟧) (γ : Env Δ) (t : ⟦ τ ⟧) →
  Foresee d x x' γ t → act d x γ ≡ (x' , t)
foresee-unique (exchange d) x x' γ t (p , q) = ≡-× (sym p) (sym q)
foresee-unique (ret d) x x' γ t (p , q) = ≡-× (sym p) (sym q)
foresee-unique (seq _ c₁ c₂) x x' γ t (y , s , p , q) =
  cong (λ r → act c₂ (r .fst) (r .snd , γ)) (foresee-unique c₁ x y γ s p)
  ∙ foresee-unique c₂ y x' (s , γ) t q
foresee-unique (onFst c) (x , y) (x' , y') γ t (p , q) =
  let e = foresee-unique c x x' γ t p in ≡-× (≡-× (cong fst e) (sym q)) (cong snd e)
foresee-unique (onSnd c) (x , y) (x' , y') γ t (p , q) =
  let e = foresee-unique c y y' γ t q in ≡-× (≡-× (sym p) (cong fst e)) (cong snd e)
foresee-unique (onOwn c) x x' γ t p = foresee-unique c x x' γ t p
foresee-unique (onSum c₁ c₂) (inl x) (inl x') γ t p =
  let e = foresee-unique c₁ x x' γ t p in ≡-× (cong (λ r → inl (r .fst)) e) (cong snd e)
foresee-unique (onSum c₁ c₂) (inr y) (inr y') γ t p =
  let e = foresee-unique c₂ y y' γ t p in ≡-× (cong (λ r → inr (r .fst)) e) (cong snd e)
