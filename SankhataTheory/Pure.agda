-- 純粋な意味
--
-- 型 `τ` に Agda の型 `⟦ τ ⟧` を、型の付いた項に Agda の関数を割り当てる。
-- ポインタもヒープも現れない。
--
-- 定義は機械整数の代数 `A` について一般にしてある。`⟦ τ ⟧` と `denote` は、`Word64` での特別な場合である。
module SankhataTheory.Pure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing

-- 機械整数の代わりに `N` の元を持つ、型 `τ` の純粋な値の型。`own` は消える。
⟦_⟧[_] : Ty → Type → Type
⟦ u64 ⟧[ N ] = N
⟦ prod a b ⟧[ N ] = ⟦ a ⟧[ N ] × ⟦ b ⟧[ N ]
⟦ sum a b ⟧[ N ] = ⟦ a ⟧[ N ] ⊎ ⟦ b ⟧[ N ]
⟦ own a ⟧[ N ] = ⟦ a ⟧[ N ]

-- 型 `τ` の純粋な値の型。
⟦_⟧ : Ty → Type
⟦ τ ⟧ = ⟦ τ ⟧[ Word64 ]

-- 純粋な値の環境。`Δ` の変数すべてに値を持つ。
Env[_] : Type → List Ty → Type
Env[ N ] [] = Unit
Env[ N ] (τ ∷ Δ) = ⟦ τ ⟧[ N ] × Env[ N ] Δ

Env : List Ty → Type
Env = Env[ Word64 ]

private variable
  N : Type
  Δ : List Ty
  u : Usage
  a τ : Ty
  e : Tm
  c : Cmd

-- 変数の純粋な値を、環境から取り出す。
get : ∀ {i} → Var Δ u i τ → Env[ N ] Δ → ⟦ τ ⟧[ N ]
get (here _) γ = γ .fst
get (there _ x) γ = get x (γ .snd)

-- 型の付いた項の純粋な意味 `⟦e⟧`。純粋な値の環境から純粋な値への関数である。
denoteOver : (A : Alg) → HasType Δ u e τ → Env[ A .Int ] Δ → ⟦ τ ⟧[ A .Int ]

-- 借りた場所を使う手続きの純粋な意味。
-- 場所にある純粋な値を受け取り、書き換えたあとの純粋な値と、手続きの結果とを返す。
actOver : (A : Alg) → HasCmd Δ u a c τ → ⟦ a ⟧[ A .Int ] → Env[ A .Int ] Δ →
  ⟦ a ⟧[ A .Int ] × ⟦ τ ⟧[ A .Int ]

denoteOver A (var x) γ = get x γ
denoteOver A (lit {n = n} _) _ = A .const n
denoteOver A (binop {op = op} _ d₁ d₂) γ = A .apply op (denoteOver A d₁ γ) (denoteOver A d₂ γ)
denoteOver A (pair _ d₁ d₂) γ = denoteOver A d₁ γ , denoteOver A d₂ γ
denoteOver A (letPair _ d₁ d₂) γ =
  denoteOver A d₂ (denoteOver A d₁ γ .snd , denoteOver A d₁ γ .fst , γ)
denoteOver A (inl d) γ = inl (denoteOver A d γ)
denoteOver A (inr d) γ = inr (denoteOver A d γ)
denoteOver A (case _ d d₁ d₂) γ =
  ⊎.rec (λ x → denoteOver A d₁ (x , γ)) (λ y → denoteOver A d₂ (y , γ)) (denoteOver A d γ)
denoteOver A (letIn _ d₁ d₂) γ = denoteOver A d₂ (denoteOver A d₁ γ , γ)
denoteOver A (alloc d) γ = denoteOver A d γ
denoteOver A (free d) γ = denoteOver A d γ
denoteOver A (replace _ d₁ d₂) γ = denoteOver A d₂ γ , denoteOver A d₁ γ
denoteOver A (borrow _ d c) γ = actOver A c (denoteOver A d γ) γ

actOver A (exchange d) x γ = denoteOver A d γ , x
actOver A (ret d) x γ = x , denoteOver A d γ
actOver A (seq _ c₁ c₂) x γ = actOver A c₂ (actOver A c₁ x γ .fst) (actOver A c₁ x γ .snd , γ)
actOver A (onFst c) (x , y) γ = (actOver A c x γ .fst , y) , actOver A c x γ .snd
actOver A (onSnd c) (x , y) γ = (x , actOver A c y γ .fst) , actOver A c y γ .snd
actOver A (onOwn c) x γ = actOver A c x γ
actOver A (onSum c₁ c₂) (inl x) γ = inl (actOver A c₁ x γ .fst) , actOver A c₁ x γ .snd
actOver A (onSum c₁ c₂) (inr y) γ = inr (actOver A c₂ y γ .fst) , actOver A c₂ y γ .snd

denote : HasType Δ u e τ → Env Δ → ⟦ τ ⟧
denote = denoteOver word64

act : HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ⟦ a ⟧ × ⟦ τ ⟧
act = actOver word64
