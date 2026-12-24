-- 反例役 (台帳 4 番) の試し。`RewriteIndex` の結論が、機械の上で偽になる入力を探す。
--
-- 結論の導出 (`Cx4Derive` の `derive`) の、機械の上の読みは、前提の導出 `d` の読みが成り立てば、成り立つ
-- (`sound`)。割り当て器は何でもよい。
-- だから、結論が機械の上で偽になる入力があるなら、その入力の `d` の読みが、すでに偽である。
module SankhataTheory.Cx4Sound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite
open import SankhataTheory.Cx4Derive

module _ (L : Allocator) where

  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-part)

  -- 手続きの導出の、機械の上の読み。`AdequateCmd` の本体と同じ形である。
  Reading : ∀ {Γ u c} {P P' Q : ⟪ Γ ⟫ → Typed} → HasCmdD Γ u P c P' Q → Type
  Reading {Γ} {u} {c} {P} {P'} {Q} d =
    ∀ {o} (γ : ⟪ Γ ⟫) (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ) (At p C (P γ .ty) (P γ .val) ∗ REnvD Γ u γ ρ)
      (runCmd c (p , o) ρ) (λ r → At p C (P' γ .ty) (P' γ .val) ∗ rep (Q γ) r)

  -- `AdequateCmd` は、どの導出の読みも成り立つ、という主張である。
  adequate→reading : AdequateCmd L → ∀ {Γ u c} {P P' Q : ⟪ Γ ⟫ → Typed}
    (d : HasCmdD Γ u P c P' Q) → Reading d
  adequate→reading adq d γ ρ p C hC = adq d γ ρ p C hC

  -- 前提の導出 `d` の読みが成り立てば、`derive` が作る結論の導出の読みも成り立つ。
  sound : ∀ {Γ u c} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
    {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) (k : (γ : ⟪ Γ ⟫) → B₁ γ (P₁ γ .val) .Pure)
    (H : ∀ γ {w} → B γ (v γ .fst) .Rep (v γ .snd) w ⊢ B₁ γ (P₁ γ .val) .Rep (k γ) w) →
    Reading d → Reading (derive {A = A} {B = B} {v = v} {B₁ = B₁} d k H .fst)
  sound {Γ = Γ} {u} {c} {A} {B} {v} {P₁} {Q} {B₁} d k H rd γ ρ p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-conseq enter
      (triple-frame F
        (rd γ ρ p (λ w → C (pair w w₂)) (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC)))
      leave
      .spec h f s (sep dj (sep dj' z r) hE)
    where
    -- 動かない第二成分の表現。手続きのあいだ、フレームに置く。
    F : HProp Val
    F = B γ (v γ .fst) .Rep (v γ .snd) w₂

    enter : (p ↦ C (pair w₁ w₂) ∗ (A γ .Rep (v γ .fst) w₁ ∗ F)) ∗ REnvD Γ u γ ρ ⊢
      (At p (λ w → C (pair w w₂)) (A γ) (v γ .fst) ∗ REnvD Γ u γ ρ) ∗ F
    enter q = sep-assoc⁻ (sep-mono (λ t → w₁ , t) sep-comm
      (sep-assoc (sep-mono sep-assoc⁻ (λ e → e) q)))

    close : At p (λ w → C (pair w w₂)) (P₁ γ .ty) (P₁ γ .val) ∗ F ⊢
      At p C (P₁ γ .ty ▸ B₁ γ) (P₁ γ .val , k γ)
    close (sep d' (w , t) rF) = pair w w₂ ,
      sep-mono (λ e → e) (λ e → pair (sep-mono (λ y → y) (H γ) e)) (sep-assoc (sep d' t rF))

    leave : ∀ a → (At p (λ w → C (pair w w₂)) (P₁ γ .ty) (P₁ γ .val) ∗ rep (Q γ) a) ∗ F ⊢
      At p C (P₁ γ .ty ▸ B₁ γ) (P₁ γ .val , k γ) ∗ rep (Q γ) a
    leave a q = sep-mono close (λ e → e)
      (sep-assoc⁻ (sep-mono (λ t → t) sep-comm (sep-assoc q)))

  -- `AdequateCmd` が成り立つなら、`derive` が作る導出の読みは、どの入力でも成り立つ。
  adequate→sound : AdequateCmd L → ∀ {Γ u c} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
    {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) (k : (γ : ⟪ Γ ⟫) → B₁ γ (P₁ γ .val) .Pure)
    (H : ∀ γ {w} → B γ (v γ .fst) .Rep (v γ .snd) w ⊢ B₁ γ (P₁ γ .val) .Rep (k γ) w) →
    Reading (derive {A = A} {B = B} {v = v} {B₁ = B₁} d k H .fst)
  adequate→sound adq {A = A} {B = B} {v = v} {B₁ = B₁} d k H =
    sound {A = A} {B = B} {v = v} {B₁ = B₁} d k H (adequate→reading adq d)
