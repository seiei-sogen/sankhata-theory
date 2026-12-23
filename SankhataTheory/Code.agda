-- 意味と確保の回数の分かっている項
--
-- `Code σ τ f c` は、型 `σ` の変数を一つだけ使い、純粋な関数 `f` を計算し、
-- 入力 `v` に対してちょうど `c v` 回だけ確保する項である。
-- どの文脈の上でも同じ項に型が付くので、項の弱化をせずに組み合わせられる。
--
-- 項の構成子ごとの部品と、対を並べ替える部品を与える。確保する部品は `code-alloc` だけである。
-- `replace` を使う部品は `code-replace` だけで、そこに条件 `P` を課す。
-- どの部品も `borrow` を使わないので、`borrow` に課す条件 `B` は何でもよい。
open import Cubical.Foundations.Prelude
open import SankhataTheory.Syntax

module SankhataTheory.Code (B : Type) (P : Ty → Ty → Type) where

open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Sigma using (_,_; fst)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Typing
open import SankhataTheory.Class using (EveryReplace)
open import SankhataTheory.Pure
open import SankhataTheory.Cells

private variable
  Δ : List Ty
  a b ρ σ τ : Ty

-- どの変数も所有しない使用。
none : List Ty → Usage
none [] = []
none (_ ∷ Δ) = false ∷ none Δ

none-discard : Discard Δ (none Δ)
none-discard {[]} = nil
none-discard {_ ∷ _} = skip none-discard

none-split : Split Δ (none Δ) (none Δ) (none Δ)
none-split {[]} = nil
none-split {_ ∷ _} = skip none-split

-- 添字 `0` の変数だけを使う項と、その型付け、純粋な意味、確保の回数、`replace` の条件。
-- 最後の条件は、`replace` を使わない部品では自明なので、暗黙の引数にする。
record Code (σ τ : Ty) (f : ⟦ σ ⟧ → ⟦ τ ⟧) (c : ⟦ σ ⟧ → ℕ) : Type where
  constructor code
  field
    term : Tm
    typed : ∀ Δ → HasType (σ ∷ Δ) (true ∷ none Δ) term τ
    sound : ∀ Δ v γ → denote (typed Δ) (v , γ) ≡ f v
    priced : ∀ Δ v γ → allocs (typed Δ) (v , γ) ≡ c v
    {kept} : ∀ Δ → EveryReplace B P (typed Δ)

open Code public

private
  var₀ : HasType (τ ∷ Δ) (true ∷ none Δ) (var 0) τ
  var₀ = var (here none-discard)

  var₁ : HasType (σ ∷ τ ∷ Δ) (false ∷ true ∷ none Δ) (var 1) τ
  var₁ = var (there tt (here none-discard))

-- 関数と確保の回数を、点ごとに等しいものに取り替える。
recode : {f g : ⟦ σ ⟧ → ⟦ τ ⟧} {c d : ⟦ σ ⟧ → ℕ} →
  (∀ v → f v ≡ g v) → (∀ v → c v ≡ d v) → Code σ τ f c → Code σ τ g d
recode p q m = code (m .term) (m .typed)
  (λ Δ v γ → m .sound Δ v γ ∙ p v) (λ Δ v γ → m .priced Δ v γ ∙ q v) {m .kept}

code-var : Code σ σ (λ v → v) (λ _ → 0)
code-var = code (var 0) (λ _ → var₀) (λ _ _ _ → refl) (λ _ _ _ → refl)

infixr 5 _⨾_

-- 逐次合成。
_⨾_ : {f : ⟦ ρ ⟧ → ⟦ σ ⟧} {g : ⟦ σ ⟧ → ⟦ τ ⟧} {c : ⟦ ρ ⟧ → ℕ} {d : ⟦ σ ⟧ → ℕ} →
  Code ρ σ f c → Code σ τ g d → Code ρ τ (λ v → g (f v)) (λ v → c v + d (f v))
_⨾_ {g = g} {d = d} m n = code
  (letIn (m .term) (n .term))
  (λ _ → letIn (left none-split) (m .typed _) (n .typed _))
  (λ Δ v γ → n .sound _ _ _ ∙ cong g (m .sound Δ v γ))
  (λ Δ v γ → cong₂ _+_ (m .priced Δ v γ) (n .priced _ _ _ ∙ cong d (m .sound Δ v γ)))
  {λ _ → m .kept _ , n .kept _}

swap : Code (prod a b) (prod b a) (λ (x , y) → y , x) (λ _ → 0)
swap = code
  (letPair (var 0) (pair (var 0) (var 1)))
  (λ _ → letPair (left none-split) var₀ (pair (left (right none-split)) var₀ var₁))
  (λ _ _ _ → refl) (λ _ _ _ → refl)

-- 対の第二成分に働かせる。
second : {f : ⟦ a ⟧ → ⟦ b ⟧} {c : ⟦ a ⟧ → ℕ} →
  Code a b f c → Code (prod ρ a) (prod ρ b) (λ (x , y) → x , f y) (λ (_ , y) → c y)
second m = code
  (letPair (var 0) (pair (var 1) (letIn (var 0) (m .term))))
  (λ _ → letPair (left none-split) var₀
    (pair (right (left none-split)) var₁ (letIn (left none-split) var₀ (m .typed _))))
  (λ _ v _ → cong (v .fst ,_) (m .sound _ _ _))
  (λ _ _ _ → m .priced _ _ _)
  {λ _ → _ , _ , _ , m .kept _}

-- 対の第一成分に働かせる。
first : {f : ⟦ a ⟧ → ⟦ b ⟧} {c : ⟦ a ⟧ → ℕ} →
  Code a b f c → Code (prod a ρ) (prod b ρ) (λ (x , y) → f x , y) (λ (x , _) → c x)
first m = recode (λ _ → refl) (λ _ → +-zero _) (swap ⨾ second m ⨾ swap)

assoc : Code (prod (prod a b) ρ) (prod a (prod b ρ)) (λ ((x , y) , z) → x , y , z) (λ _ → 0)
assoc = code
  (letPair (var 0) (letPair (var 1) (pair (var 1) (pair (var 0) (var 2)))))
  (λ _ → letPair (left none-split) var₀ (letPair (right (left none-split)) var₁
    (pair (right (left (right none-split))) var₁ (pair (left (skip (right none-split))) var₀
      (var (there tt (there tt (here none-discard))))))))
  (λ _ _ _ → refl) (λ _ _ _ → refl)

assoc⁻ : Code (prod a (prod b ρ)) (prod (prod a b) ρ) (λ (x , y , z) → (x , y) , z) (λ _ → 0)
assoc⁻ = swap ⨾ assoc ⨾ swap ⨾ assoc ⨾ swap

left-comm : Code (prod a (prod b ρ)) (prod b (prod a ρ)) (λ (x , y , z) → y , x , z) (λ _ → 0)
left-comm = assoc⁻ ⨾ first swap ⨾ assoc

-- `Copy` の型の値を複製する。
dup : Copy a → Code a (prod a a) (λ x → x , x) (λ _ → 0)
dup cp = code
  (pair (var 0) (var 0)) (λ _ → pair (both cp none-split) var₀ var₀)
  (λ _ _ _ → refl) (λ _ _ _ → refl)

-- `Copy` の型の値を捨てる。
drop : Copy b → Code (prod a b) a fst (λ _ → 0)
drop cp = code
  (letPair (var 0) (var 1))
  (λ _ → letPair (left none-split) var₀ (var (there cp (here none-discard))))
  (λ _ _ _ → refl) (λ _ _ _ → refl)

-- 定数を添える。
code-lit : (n : Word64) → Code a (prod a u64) (λ x → x , n) (λ _ → 0)
code-lit n = code
  (pair (var 0) (lit n)) (λ _ → pair (left none-split) var₀ (lit none-discard))
  (λ _ _ _ → refl) (λ _ _ _ → refl)

code-binop : (op : BinOp) → Code (prod u64 u64) u64 (λ (x , y) → eval op x y) (λ _ → 0)
code-binop op = code
  (letPair (var 0) (binop op (var 1) (var 0)))
  (λ _ → letPair (left none-split) var₀ (binop (right (left none-split)) var₁ var₀))
  (λ _ _ _ → refl) (λ _ _ _ → refl)

code-inl : Code a (sum a b) inl (λ _ → 0)
code-inl = code (inl (var 0)) (λ _ → inl var₀) (λ _ _ _ → refl) (λ _ _ _ → refl)

code-inr : Code b (sum a b) inr (λ _ → 0)
code-inr = code (inr (var 0)) (λ _ → inr var₀) (λ _ _ _ → refl) (λ _ _ _ → refl)

-- 和で分岐する。それぞれの枝で、その枝の入力に限った `f` を計算すればよい。
code-case : {f : ⟦ prod (sum a b) ρ ⟧ → ⟦ τ ⟧} {c : ⟦ prod (sum a b) ρ ⟧ → ℕ} →
  Code (prod a ρ) τ (λ (x , y) → f (inl x , y)) (λ (x , y) → c (inl x , y)) →
  Code (prod b ρ) τ (λ (x , y) → f (inr x , y)) (λ (x , y) → c (inr x , y)) →
  Code (prod (sum a b) ρ) τ f c
code-case m n = code
  (letPair (var 0) (case (var 1)
    (letIn (pair (var 0) (var 1)) (m .term))
    (letIn (pair (var 0) (var 1)) (n .term))))
  (λ _ → letPair (left none-split) var₀ (case (right (left none-split)) var₁
    (letIn (left (left none-split)) (pair (left (right none-split)) var₀ var₁) (m .typed _))
    (letIn (left (left none-split)) (pair (left (right none-split)) var₀ var₁) (n .typed _))))
  (λ { _ (inl _ , _) _ → m .sound _ _ _ ; _ (inr _ , _) _ → n .sound _ _ _ })
  (λ { _ (inl _ , _) _ → m .priced _ _ _ ; _ (inr _ , _) _ → n .priced _ _ _ })
  {λ _ → _ , _ , (_ , m .kept _) , _ , n .kept _}

code-alloc : Code a (own a) (λ x → x) (λ _ → 1)
code-alloc = code (alloc (var 0)) (λ _ → alloc var₀) (λ _ _ _ → refl) (λ _ _ _ → refl)

code-free : Code (own a) a (λ x → x) (λ _ → 0)
code-free = code (free (var 0)) (λ _ → free var₀) (λ _ _ _ → refl) (λ _ _ _ → refl)

-- 領域の中身を、型の違ってよい値に取り替える。
code-replace : P a b → Code (prod (own a) b) (prod (own b) a) (λ (x , y) → y , x) (λ _ → 0)
code-replace p = code
  (letPair (var 0) (replace (var 1) (var 0)))
  (λ _ → letPair (left none-split) var₀ (replace (right (left none-split)) var₁ var₀))
  (λ _ _ _ → refl) (λ _ _ _ → refl) {λ _ → _ , p , _}
