-- 表現関係
--
-- `R τ v w h` は、機械の値 `w` が、ヒープの断片 `h` を所有して、純粋な値 `v : ⟦ τ ⟧` を表すことを言う。
-- `REnv` はそれを環境に広げる。
module SankhataTheory.Rep where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value

private variable
  a b τ : Ty
  Δ : List Ty
  u u₁ u₂ : Usage
  i : ℕ
  h : Heap Val
  w w₁ w₂ : Val

-- 表現関係。
-- 対は、断片を交わらない二つに分けて成分に渡す。
-- `own` では、`w` がアドレスで、断片が「`w` の指す領域」と「中身を表す断片」に分かれる。
data R : (τ : Ty) → ⟦ τ ⟧ → Val → HProp Val where
  u64 : ∀ {n} → emp h → R u64 n (int n) h
  prod : ∀ {x y} → (R a x w₁ ∗ R b y w₂) h → R (prod a b) (x , y) (pair w₁ w₂) h
  inl : ∀ {x} → R a x w h → R (sum a b) (inl x) (inl w) h
  inr : ∀ {y} → R b y w h → R (sum a b) (inr y) (inr w) h
  own : ∀ {v p} → (p ↦ w ∗ R a v w) h → R (own a) v (addr p) h

-- 環境の表現関係。`docs/scaffold.md` の `R Γ γ ρ h` に当たる。
-- 環境 `ρ` が、断片 `h` を所有して、純粋な値の環境 `γ` を表す。
-- 断片を所有するのは、`u` が `true` の変数だけである。
REnv : (Δ : List Ty) → Usage → Env Δ → List Val → HProp Val
REnv [] [] _ [] = emp
REnv (τ ∷ Δ) (true ∷ u) (x , γ) (w ∷ ρ) = R τ x w ∗ REnv Δ u γ ρ
REnv (τ ∷ Δ) (false ∷ u) (_ , γ) (_ ∷ ρ) = REnv Δ u γ ρ
REnv _ _ _ _ = λ _ → ⊥

-- `Copy` の型の値は、ヒープを所有しない。
R-copy : ∀ {v} → Copy τ → R τ v w ⊢ emp
R-copy _ (u64 e) = e
R-copy (c₁ , c₂) (prod (sep _ r₁ r₂)) = emp-union (R-copy c₁ r₁) (R-copy c₂ r₂)
R-copy (c , _) (inl r) = R-copy c r
R-copy (_ , c) (inr r) = R-copy c r

-- `Copy` の型の値は複製できる。
R-dup : ∀ {v} → Copy τ → R τ v w ⊢ R τ v w ∗ R τ v w
R-dup c r = emp-dup (R-copy c r) r

-- 所有する変数を分けると、環境の断片も交わらない二つに分かれる。
REnv-split : Split Δ u u₁ u₂ → ∀ {γ ρ} → REnv Δ u γ ρ ⊢ REnv Δ u₁ γ ρ ∗ REnv Δ u₂ γ ρ
REnv-split nil {ρ = []} ε = sep (disjoint-empty-left ∅) ε ε
REnv-split nil {ρ = _ ∷ _} ()
REnv-split (left s) {ρ = []} ()
REnv-split (left s) {ρ = _ ∷ _} r = sep-assoc⁻ (sep-mono (λ x → x) (REnv-split s) r)
REnv-split (right s) {ρ = []} ()
REnv-split (right s) {ρ = _ ∷ _} r = sep-left-comm (sep-mono (λ x → x) (REnv-split s) r)
REnv-split (both c s) {ρ = []} ()
REnv-split (both c s) {ρ = _ ∷ _} r = sep-interchange (sep-mono (R-dup c) (REnv-split s) r)
REnv-split (skip s) {ρ = []} ()
REnv-split (skip s) {ρ = _ ∷ _} r = REnv-split s r

-- 捨ててよい環境は、ヒープを所有しない。
REnv-discard : Discard Δ u → ∀ {γ ρ} → REnv Δ u γ ρ ⊢ emp
REnv-discard nil {ρ = []} e = e
REnv-discard nil {ρ = _ ∷ _} ()
REnv-discard (skip d) {ρ = []} ()
REnv-discard (skip d) {ρ = _ ∷ _} r = REnv-discard d r
REnv-discard (copy c d) {ρ = []} ()
REnv-discard (copy c d) {ρ = _ ∷ _} (sep _ r₁ r₂) = emp-union (R-copy c r₁) (REnv-discard d r₂)

-- 変数を使うと、環境の断片がそのままその値の断片になる。
REnv-var : (x : Var Δ u i τ) → ∀ {γ ρ h} → REnv Δ u γ ρ h →
  Σ[ w ∈ Val ] (lookup ρ i ≡ just w) × R τ (get x γ) w h
REnv-var (here d) {ρ = []} ()
REnv-var (here d) {ρ = w ∷ _} (sep dj r₁ r₂) =
  w , refl , sep-emp {P = R _ _ w} (sep dj r₁ (REnv-discard d r₂))
REnv-var (there {o = true} c x) {ρ = []} ()
REnv-var (there {o = true} c x) {ρ = _ ∷ _} (sep dj r₁ r₂) =
  let (w , e , r) = REnv-var x r₂ in w , e , emp-sep {P = R _ _ w} (sep dj (R-copy c r₁) r)
REnv-var (there {o = false} _ x) {ρ = []} ()
REnv-var (there {o = false} _ x) {ρ = _ ∷ _} r = REnv-var x r
