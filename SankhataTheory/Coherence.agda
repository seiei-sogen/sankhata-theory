-- 機械が決める純粋な意味
--
-- 表現関係は、機械の値とヒープから純粋な値をただ一つに決める。
-- どの環境にも表現がある。
-- この二つと適合性から、同じ判定の二つの導出は同じ純粋な意味を与える。
-- 純粋な意味は、導出によらず、機械の実行が決める。
module SankhataTheory.Coherence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Maybe using (just-inj)
open import Cubical.Data.Nat using (suc; znots; snotz; injSuc)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Rep
open import SankhataTheory.Adequacy bump

private variable
  τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  w w' : Val
  h h₁ h₂ f g H : Heap Val
  n n₁ n₂ : Addr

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
      ec = just-inj c c' (sym (single-subset-inv {a = p} {w = c} s₁) ∙ single-subset-inv {w = c'} s₁')
      (e , q) = R-precise r (subst (λ x → R a v' x k') (sym ec) r') s₂ s₂'
  in e , cong₂ (λ x y → single p x ∪ y) ec q

-- 同じ断片の上の同じ機械の値は、ただ一つの純粋な値を表す。
R-functional : ∀ {v v'} → R τ v w h → R τ v' w h → v ≡ v'
R-functional {h = h} r r' = R-precise r r' (subset-refl h) (subset-refl h) .fst

-- 同じ計算の二つの停止の結果が表す純粋な値は等しい。
R-agree : ∀ {v v'} {r : Res Val} → r ≡ ok w (mem (h₁ ∪ f) n₁) → r ≡ ok w' (mem (h₂ ∪ f) n₂) →
  R τ v w h₁ → R τ v' w' h₂ → v ≡ v'
R-agree {w = w} {h₁ = h₁} {f = f} {h₂ = h₂} {τ = τ} {v' = v'} e e' r r' =
  let p = sym e ∙ e'
      q = cong heap (ok-inj-mem p)
  in R-precise r (subst (λ x → R τ v' x h₂) (sym (ok-inj-val p)) r')
       (subset-union-left h₁ f) (subst (h₂ ⊆_) (sym q) (subset-union-left h₂ f)) .fst

-- どの純粋な値にも表現がある。
-- `n` 以上のアドレスを使わない断片 `g` があれば、表現は `g` と交わらない新しいアドレスに置ける。
R-exists : (τ : Ty) (v : ⟦ τ ⟧) → Fresh g n →
  Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ n' ∈ Addr ] R τ v w h × Disjoint h g × Fresh (h ∪ g) n'
R-exists {g = g} {n = n} u64 v hg = int v , ∅ , n , u64 ε , disjoint-empty-left g , hg
R-exists {g = g} (prod a b) (x , y) hg =
  let (w₁ , h₁ , n₁ , r₁ , d₁ , hn₁) = R-exists a x hg
      (w₂ , h₂ , n₂ , r₂ , d₂ , hn₂) = R-exists b y hn₁
      (d₂₁ , d₂g) = disjoint-union-right-inv d₂
      (hn₂' , hn₁g) = fresh-union-inv {h₁ = h₂} hn₂
      (hn₁' , hng) = fresh-union-inv {h₁ = h₁} hn₁g
  in pair w₁ w₂ , h₁ ∪ h₂ , n₂ , prod (sep (disjoint-sym d₂₁) r₁ r₂) ,
     disjoint-union-left d₁ d₂g , fresh-union (fresh-union hn₁' hn₂') hng
R-exists (sum a b) (inl x) hg =
  let (w , h , n' , r , d , hn) = R-exists a x hg in inl w , h , n' , inl r , d , hn
R-exists (sum a b) (inr y) hg =
  let (w , h , n' , r , d , hn) = R-exists b y hg in inr w , h , n' , inr r , d , hn
R-exists {g = g} (own a) v hg =
  let (w , h , n' , r , d , hn) = R-exists a v hg
      (hnh , hng) = fresh-union-inv {h₁ = h} hn
  in addr n' , single n' w ∪ h , suc n' ,
     own (sep (disjoint-single-left (hnh n' ≤-refl)) pts r) ,
     disjoint-union-left (disjoint-single-left (hng n' ≤-refl)) d ,
     fresh-union (fresh-union (fresh-single ≤-refl) (fresh-mono hnh ≤-sucℕ)) (fresh-mono hng ≤-sucℕ)

-- どの環境にも表現がある。
-- `n` 以上のアドレスを使わない断片 `g` があれば、表現は `g` と交わらない新しいアドレスに置ける。
REnv-exists : length u ≡ length Δ → (γ : Env Δ) → Fresh g n →
  Σ[ ρ ∈ List Val ] Σ[ h ∈ Heap Val ] Σ[ n' ∈ Addr ]
    REnv Δ u γ ρ h × Disjoint h g × Fresh (h ∪ g) n'
REnv-exists {u = []} {Δ = []} {g = g} {n = n} _ _ hg = [] , ∅ , n , ε , disjoint-empty-left g , hg
REnv-exists {u = _ ∷ _} {Δ = []} hl = ⊥.rec (snotz hl)
REnv-exists {u = []} {Δ = _ ∷ _} hl = ⊥.rec (znots hl)
REnv-exists {u = false ∷ u} {Δ = τ ∷ Δ} hl (_ , γ) hg =
  let (ρ , h , n' , r , d , hn) = REnv-exists (injSuc hl) γ hg
  in int (fromℕ 0) ∷ ρ , h , n' , r , d , hn
REnv-exists {u = true ∷ u} {Δ = τ ∷ Δ} hl (x , γ) hg =
  let (w , h₁ , n₁ , r₁ , d₁ , hn₁) = R-exists τ x hg
      (ρ , h₂ , n₂ , r₂ , d₂ , hn₂) = REnv-exists (injSuc hl) γ hn₁
      (d₂₁ , d₂g) = disjoint-union-right-inv d₂
      (hn₂' , hn₁g) = fresh-union-inv {h₁ = h₂} hn₂
      (hn₁' , hng) = fresh-union-inv {h₁ = h₁} hn₁g
  in w ∷ ρ , h₁ ∪ h₂ , n₂ , sep (disjoint-sym d₂₁) r₁ r₂ ,
     disjoint-union-left d₁ d₂g , fresh-union (fresh-union hn₁' hn₂') hng

-- 整合性。同じ判定 (`Δ`、`u`、`e`、`τ` がすべて同じ) の二つの導出は、どの環境でも同じ純粋な意味を与える。
denote-coherent : (d d' : HasType Δ u e τ) (γ : Env Δ) → denote d γ ≡ denote d' γ
denote-coherent d d' γ =
  let (ρ , h , n , hR , hd , hn) = REnv-exists (HasType-length d) γ (fresh-empty 0)
      (_ , _ , _ , e₁ , _ , _ , r₁ , _) = adequacy d hR ∅ hd n hn
      (_ , _ , _ , e₂ , _ , _ , r₂ , _) = adequacy d' hR ∅ hd n hn
  in R-agree e₁ e₂ r₁ r₂
