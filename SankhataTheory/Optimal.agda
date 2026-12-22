-- 一様な関数を計算する、確保の少ない項
--
-- 形ごとに一様な関数 `f : ⟦ σ ⟧ → ⟦ τ ⟧` には、`f` を計算する項がある (`uniform-optimal`)。
-- 入力 `v` に対する確保の回数は、`f v` の領域の数が `v` の領域の数を上回る分だけである。
-- とくに、`f` が領域の数を増やさなければ、その項は一度も確保しない。
--
-- 項は `Assemble` で組み立てる。領域の種類は区別せず、空いた領域を、どれも型 `own u64` の値として持つ。
-- どの型の中身を入れていた領域も使い回せるのは、`replace` が中身の型を変えてよいからである。
-- `borrow` は使わない。
module SankhataTheory.Optimal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _∸_; zero∸)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; snd)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (yes)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Class
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform

private variable
  σ τ : Ty

-- どの領域も、同じ種類とみなす。
oneClass : Classification
oneClass = record
  { Class = Unit
  ; _≟_ = λ _ _ → yes refl
  ; class = λ _ → tt
  ; blank = λ _ → u64
  ; blank-copy = λ _ → tt
  ; class-blank = λ _ → refl
  }

open import SankhataTheory.Code ⊥ (Classification.SameClass oneClass)
open import SankhataTheory.Assemble ⊥ oneClass (Classification.SameClass oneClass) (λ p → p)

private
  number : List Unit → ℕ
  number = total λ _ → 1

-- 空いた領域の数を変える。足りない分だけ確保し、余った分は解放する。
adjust : (ks ms : List Unit) → Refit ks ms (number ms ∸ number ks)
adjust ks [] = _ , recode (λ _ → refl) (λ _ → sym (zero∸ (number ks))) (release ks .snd)
adjust [] (_ ∷ ms) =
  _ , code-lit (fromℕ 0) ⨾ second code-alloc ⨾ swap ⨾ second (adjust [] ms .snd)
adjust (_ ∷ ks) (_ ∷ ms) = _ , second (adjust ks ms .snd)

-- 一様な関数を計算する項。どの文脈の上でも型が付き、領域の数が増える分だけ確保する。
uniform-code : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  Code σ τ f (λ v → cells τ (f v) ∸ cells σ v)
uniform-code {σ = σ} {τ = τ} u =
  recode (λ _ → refl) (λ v → cong₂ _∸_ (output-total _ σ τ u v) (owned-total _ σ v))
    (assemble u λ s → adjust (owned σ s) _)

-- 形ごとに一様な関数は、出力の領域の数から入力の領域の数を引いた回数だけ確保する項で書ける。
-- 出力の領域の数のほうが少なければ、引いた値は `0` で、確保しない。
uniform-optimal : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ]
    ((v : ⟦ σ ⟧) → (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ cells τ (f v) ∸ cells σ v))
uniform-optimal u =
  let m = uniform-code u in
  m .term , m .typed [] , λ v → m .sound [] v tt , m .priced [] v tt
