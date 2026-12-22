-- 機械が決める純粋な意味
--
-- 表現関係は、機械の値とヒープから純粋な値をただ一つに決める。
-- どの環境にも表現がある。
-- この二つと適合性から、同じ判定の二つの導出は同じ純粋な意味を与える。
-- 純粋な意味は、導出によらず、機械の実行が決める。
-- 割り当て器 `L` は何でもよい。
open import SankhataTheory.Allocator

module SankhataTheory.Coherence (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Maybe using (just-inj)
open import Cubical.Data.Nat using (znots; snotz; injSuc)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using ()
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Symbolic L using (layout-triple)

open Allocator L

private variable
  τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  w w' : Val
  h h₁ h₂ f g H : Heap Val
  s s₁ s₂ : State

-- 表現関係は精密で、純粋な値について関数的である。
-- 一つのヒープ `H` の部分 `h₁` と `h₂` の上で同じ機械の値 `w` が `v` と `v'` を表すなら、
-- `v ≡ v'` かつ `h₁ ≡ h₂` である。
R-precise : ∀ {v v'} → R τ v w h₁ → R τ v' w h₂ → h₁ ⊆ H → h₂ ⊆ H → (v ≡ v') × (h₁ ≡ h₂)
R-precise (u64 ε) (u64 ε) _ _ = refl , refl
R-precise (prod (sep d r₁ r₂)) (prod (sep d' r₁' r₂')) s s' =
  let (s₁ , s₂) = union-subset-inv d s
      (s₁' , s₂') = union-subset-inv d' s'
      (e₁ , p₁) = R-precise r₁ r₁' s₁ s₁'
      (e₂ , p₂) = R-precise r₂ r₂' s₂ s₂'
  in cong₂ _,_ e₁ e₂ , cong₂ _∪_ p₁ p₂
R-precise (inl r) (inl r') s s' = let (e , p) = R-precise r r' s s' in cong ⊎.inl e , p
R-precise (inr r) (inr r') s s' = let (e , p) = R-precise r r' s s' in cong ⊎.inr e , p
R-precise {τ = own a} {H = H} {v' = v'} (own {w = c} {p = p} (sep {h₂ = k} d pts r))
    (own {w = c'} (sep {h₂ = k'} d' pts r')) s s' =
  let (s₁ , s₂) = union-subset-inv d s
      (s₁' , s₂') = union-subset-inv d' s'
      ec : c ≡ c'
      ec = just-inj c c'
        (sym (single-subset-inv {a = p} {w = c} s₁) ∙ single-subset-inv {w = c'} s₁')
      (e , q) = R-precise r (subst (λ x → R a v' x k') (sym ec) r') s₂ s₂'
  in e , cong₂ (λ x y → single p x ∪ y) ec q

-- 同じ断片の上の同じ機械の値は、ただ一つの純粋な値を表す。
R-functional : ∀ {v v'} → R τ v w h → R τ v' w h → v ≡ v'
R-functional {h = h} r r' = R-precise r r' (subset-refl h) (subset-refl h) .fst

-- 同じ計算の二つの停止の結果が表す純粋な値は等しい。
R-agree : ∀ {v v'} {r : Res Val} → r ≡ ok w (mem (h₁ ∪ f) s₁) → r ≡ ok w' (mem (h₂ ∪ f) s₂) →
  R τ v w h₁ → R τ v' w' h₂ → v ≡ v'
R-agree {w = w} {h₁ = h₁} {f = f} {h₂ = h₂} {τ = τ} {v' = v'} e e' r r' =
  let p = sym e ∙ e'
      q = cong heap (ok-inj-mem p)
  in R-precise r (subst (λ x → R τ v' x h₂) (sym (ok-inj-val p)) r')
       (subset-union-left h₁ f) (subst (h₂ ⊆_) (sym q) (subset-union-left h₂ f)) .fst

-- どの純粋な値にも表現がある。
-- 断片 `g` に合う状態 `s` があれば、表現は、`g` と交わらない新しいアドレスに置ける。
R-exists : (τ : Ty) (v : ⟦ τ ⟧) → Valid g s →
  Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s' ∈ State ] R τ v w h × Disjoint h g × Valid (h ∪ g) s'
R-exists {g = g} τ v hg =
  let (w , h , s' , _ , d , hv , r , _) =
        layout-triple τ v .spec ∅ g _ ε (disjoint-empty-left g) hg
  in w , h , s' , r , d , hv

-- どの環境にも表現がある。
-- 断片 `g` に合う状態 `s` があれば、表現は、`g` と交わらない新しいアドレスに置ける。
REnv-exists : length u ≡ length Δ → (γ : Env Δ) → Valid g s →
  Σ[ ρ ∈ List Val ] Σ[ h ∈ Heap Val ] Σ[ s' ∈ State ]
    REnv Δ u γ ρ h × Disjoint h g × Valid (h ∪ g) s'
REnv-exists {u = []} {Δ = []} {g = g} {s = s} _ _ hg = [] , ∅ , s , ε , disjoint-empty-left g , hg
REnv-exists {u = _ ∷ _} {Δ = []} hl = ⊥.rec (snotz hl)
REnv-exists {u = []} {Δ = _ ∷ _} hl = ⊥.rec (znots hl)
REnv-exists {u = false ∷ u} {Δ = τ ∷ Δ} hl (_ , γ) hg =
  let (ρ , h , s' , r , d , hv) = REnv-exists (injSuc hl) γ hg
  in int (fromℕ 0) ∷ ρ , h , s' , r , d , hv
REnv-exists {u = true ∷ u} {Δ = τ ∷ Δ} {g = g} hl (x , γ) hg =
  let (ρ , h₂ , _ , r₂ , d₂ , hv₂) = REnv-exists (injSuc hl) γ hg
      (w , h₁ , s₁ , r₁ , d₁ , hv₁) = R-exists τ x hv₂
      (d₁₂ , d₁g) = disjoint-union-right-inv d₁
  in w ∷ ρ , h₁ ∪ h₂ , s₁ , sep d₁₂ r₁ r₂ , disjoint-union-left d₁g d₂ ,
     subst (λ H → Valid H s₁) (sym (union-assoc h₁ h₂ g)) hv₁

-- 整合性。同じ判定 (`Δ`、`u`、`e`、`τ` がすべて同じ) の二つの導出は、どの環境でも同じ純粋な意味を与える。
denote-coherent : (d d' : HasType Δ u e τ) (γ : Env Δ) → denote d γ ≡ denote d' γ
denote-coherent d d' γ =
  let (ρ , h , s , hR , hd , hv) = REnv-exists (HasType-length d) γ start-valid
      (_ , _ , _ , e₁ , _ , _ , r₁ , _) = adequacy d hR ∅ hd s hv
      (_ , _ , _ , e₂ , _ , _ , r₂ , _) = adequacy d' hR ∅ hd s hv
  in R-agree e₁ e₂ r₁ r₂
