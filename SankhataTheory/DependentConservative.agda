-- 依存する型付けは、足場の型付けを含む
--
-- 足場の型付け (`Typing` の `HasType` と `HasCmd`) の導出は、どれも、依存する型付け
-- (`DependentTyping` の `HasTypeD` と `HasCmdD`) の導出に写せる。
-- 写した導出の型は、足場の型の意味で、純粋な値と、確保の回数は、もとの導出と同じである
-- (`Conservative`、`ConservativeCmd`)。
--
-- このモジュールは、予想の型を置く。
module SankhataTheory.DependentConservative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage; HasType; HasCmd)
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs; allocsCmd)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentTyping

private variable
  Γ : Ctx
  Δ : List Ty
  τ : Ty

-- 足場の文脈 `Δ` と、依存する型付けの文脈 `Γ` の対応。
-- `Γ` のプログラムの変数は、`Δ` の変数と、同じ順に、同じ型で並ぶ。
-- `Γ` には、証明の層だけの変数が、どこに挟まっていてもよい。
-- `ι` は、`Γ` の純粋な値の環境から、`Δ` の純粋な値の環境を取り出す。
data Embeds : (Γ : Ctx) (Δ : List Ty) → (⟪ Γ ⟫ → Env Δ) → Type₁ where
  nil : Embeds ◇ [] (λ _ → tt)
  prog : {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι →
    Embeds (Γ ▹ (λ _ → ⌜ τ ⌝)) (τ ∷ Δ) (λ γ → γ .snd , ι (γ .fst))
  ghost : {G : ⟪ Γ ⟫ → Type} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι →
    Embeds (Γ ▹ᵍ G) Δ (λ γ → ι (γ .fst))

-- 足場の型の付いた項は、同じ使用のもとで、依存する型付けでも型が付く。
-- 型は足場の型の意味 `⌜ τ ⌝` で、純粋な値は `denote d`、確保の回数は `allocs d` である。
Conservative : Type₁
Conservative = ∀ {Γ Δ u e τ} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι → (d : HasType Δ u e τ) →
  Σ[ d' ∈ HasTypeD Γ u e (λ γ → ⌜ τ ⌝ ∋ denote d (ι γ)) ]
    (∀ γ → allocsD d' γ ≡ allocs d (ι γ))

-- 足場の型の付いた手続きは、同じ使用のもとで、依存する型付けでも型が付く。
-- 借りたときの場所の値 `x` は、文脈の純粋な値のどんな関数でもよい。
-- 場所の型は、借りたときも返したときも `⌜ a ⌝` で、純粋な値は `act d`、確保の回数は `allocsCmd d` である。
ConservativeCmd : Type₁
ConservativeCmd = ∀ {Γ Δ u a c τ} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι → (d : HasCmd Δ u a c τ)
  (x : ⟪ Γ ⟫ → ⟦ a ⟧) →
  Σ[ d' ∈ HasCmdD Γ u (λ γ → ⌜ a ⌝ ∋ x γ) c (λ γ → ⌜ a ⌝ ∋ act d (x γ) (ι γ) .fst)
      (λ γ → ⌜ τ ⌝ ∋ act d (x γ) (ι γ) .snd) ]
    (∀ γ → allocsCmdD d' γ ≡ allocsCmd d (x γ) (ι γ))
