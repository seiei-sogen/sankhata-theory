-- 一様な関数を計算する、確保の少ない項
--
-- 形ごとに一様な関数 `f : ⟦ σ ⟧ → ⟦ τ ⟧` には、`f` を計算する項がある (`uniform-optimal`)。
-- 入力 `v` に対する確保の回数は、`f v` の領域の数が `v` の領域の数を上回る分だけである。
-- とくに、`f` が領域の数を増やさなければ、その項は一度も確保しない。
--
-- 項は、次の三つを順に行う。
--
-- - 和の値で分岐しながら、入力を、機械整数の組と空いた領域とに分ける (`strip`)。
-- - 空いた領域の数を、出力に要る数に合わせる (`adjust`)。確保と解放をするのは、ここだけである。
-- - 機械整数の式を計算し、空いた領域に入れながら、出力を組み立てる (`pack`)。
--
-- 空いた領域は、型 `own u64` の値として持つ。
-- どの型の中身を入れていた領域も使い回せるのは、`replace` が中身の型を変えてよいからである。
-- `borrow` は使わない。
module SankhataTheory.Optimal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _∸_; +-zero; +-suc; +-assoc; zero∸; ∸-cancelʳ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.Code

private variable
  N N' : Type
  a σ τ : Ty

-- 空いた領域 `k` 個を持つ型。領域の中身と、末尾の機械整数は使わない。
Toks : ℕ → Ty
Toks zero = u64
Toks (suc k) = prod (own u64) (Toks k)

-- 空いた領域に値を入れる。
box : Code (prod a (own u64)) (own a) fst (λ _ → 0)
box = swap ⨾ code-replace ⨾ drop tt

-- 領域から値を取り出す。領域は空いたまま残る。
unbox : Code (own a) (prod a (own u64)) (λ x → x , fromℕ 0) (λ _ → 0)
unbox = code-lit (fromℕ 0) ⨾ code-replace ⨾ swap

-- 空いた領域の数を `k` から `n` に変える。足りない分だけ確保し、余った分は解放する。
-- 空いた領域の中身は使わないので、中身がどう変わるかは、関数 `g` があることだけを述べる。
adjust : (k n : ℕ) → Σ[ g ∈ (⟦ Toks k ⟧ → ⟦ Toks n ⟧) ] Code (Toks k) (Toks n) g (λ _ → n ∸ k)
adjust zero zero = _ , code-var
adjust zero (suc n) =
  _ , code-lit (fromℕ 0) ⨾ second code-alloc ⨾ swap ⨾ second (adjust zero n .snd)
adjust (suc k) zero =
  _ , recode (λ _ → refl) (λ _ → zero∸ k) (first code-free ⨾ swap ⨾ drop tt ⨾ adjust k zero .snd)
adjust (suc k) (suc n) = _ , second (adjust k n .snd)

-- 形 `s` の値が持つ機械整数を並べた組の型。
Ints : (τ : Ty) → Shape τ → Ty
Ints u64 _ = u64
Ints (prod a b) (s , t) = prod (Ints a s) (Ints b t)
Ints (sum a b) (inl s) = Ints a s
Ints (sum a b) (inr t) = Ints b t
Ints (own a) s = Ints a s

Ints-copy : (τ : Ty) (s : Shape τ) → Copy (Ints τ s)
Ints-copy u64 _ = tt
Ints-copy (prod a b) (s , t) = Ints-copy a s , Ints-copy b t
Ints-copy (sum a b) (inl s) = Ints-copy a s
Ints-copy (sum a b) (inr t) = Ints-copy b t
Ints-copy (own a) s = Ints-copy a s

-- 純粋な値が持つ機械整数の組。
toInts : (τ : Ty) (v : ⟦ τ ⟧) → ⟦ Ints τ (shape τ v) ⟧
toInts u64 n = n
toInts (prod a b) (x , y) = toInts a x , toInts b y
toInts (sum a b) (inl x) = toInts a x
toInts (sum a b) (inr y) = toInts b y
toInts (own a) x = toInts a x

-- 組のうち、位置 `p` の機械整数。
look : (τ : Ty) (s : Shape τ) → ⟦ Ints τ s ⟧ → Pos τ s → Word64
look u64 _ n _ = n
look (prod a b) (s , t) (x , y) (inl p) = look a s x p
look (prod a b) (s , t) (x , y) (inr p) = look b t y p
look (sum a b) (inl s) x p = look a s x p
look (sum a b) (inr t) y p = look b t y p
look (own a) s x p = look a s x p

look-toInts : (τ : Ty) (v : ⟦ τ ⟧) (p : Pos τ (shape τ v)) →
  look τ (shape τ v) (toInts τ v) p ≡ ints τ v p
look-toInts u64 _ _ = refl
look-toInts (prod a b) (x , y) (inl p) = look-toInts a x p
look-toInts (prod a b) (x , y) (inr p) = look-toInts b y p
look-toInts (sum a b) (inl x) p = look-toInts a x p
look-toInts (sum a b) (inr y) p = look-toInts b y p
look-toInts (own a) x p = look-toInts a x p

code-look : (τ : Ty) (s : Shape τ) (p : Pos τ s) →
  Code (Ints τ s) u64 (λ x → look τ s x p) (λ _ → 0)
code-look u64 _ _ = code-var
code-look (prod a b) (s , t) (inl p) = drop (Ints-copy b t) ⨾ code-look a s p
code-look (prod a b) (s , t) (inr p) = swap ⨾ drop (Ints-copy a s) ⨾ code-look b t p
code-look (sum a b) (inl s) p = code-look a s p
code-look (sum a b) (inr t) p = code-look b t p
code-look (own a) s p = code-look a s p

-- 形 `s` の値が所有する領域の数に、`k` を足したもの。
-- `strip` と `pack` が領域を数える順に足すので、`Toks` の添字を取り替えずに済む。
grow : (τ : Ty) → Shape τ → ℕ → ℕ
grow u64 _ k = k
grow (prod a b) (s , t) k = grow a s (grow b t k)
grow (sum a b) (inl s) k = grow a s k
grow (sum a b) (inr t) k = grow b t k
grow (own a) s k = grow a s (suc k)

grow-cells : (τ : Ty) (v : ⟦ τ ⟧[ N ]) (k : ℕ) → grow τ (shape τ v) k ≡ cells τ v + k
grow-cells u64 _ _ = refl
grow-cells (prod a b) (x , y) k =
  grow-cells a x _ ∙ cong (cells a x +_) (grow-cells b y k) ∙ +-assoc (cells a x) _ k
grow-cells (sum a b) (inl x) k = grow-cells a x k
grow-cells (sum a b) (inr y) k = grow-cells b y k
grow-cells (own a) x k = grow-cells a x (suc k) ∙ +-suc (cells a x) k

-- 領域の数は、値が持つ機械整数によらない。
cells-mapPure : (τ : Ty) (g : N → N') (v : ⟦ τ ⟧[ N ]) → cells τ (mapPure τ g v) ≡ cells τ v
cells-mapPure u64 _ _ = refl
cells-mapPure (prod a b) g (x , y) = cong₂ _+_ (cells-mapPure a g x) (cells-mapPure b g y)
cells-mapPure (sum a b) g (inl x) = cells-mapPure a g x
cells-mapPure (sum a b) g (inr y) = cells-mapPure b g y
cells-mapPure (own a) g x = cong suc (cells-mapPure a g x)

-- 型 `σ` の値を、機械整数の組と空いた領域とに分けてから、続きを動かす。
-- 続きは、形 `s` ごとに与える。続きの意味と確保の回数は、空いた領域の中身によらない。
-- 型 `ρ` の値は、分けている間、脇に置く。
strip : (σ ρ : Ty) (k : ℕ) {f : (s : Shape σ) → ⟦ Ints σ s ⟧ → ⟦ ρ ⟧ → ⟦ τ ⟧}
  {c : Shape σ → ⟦ ρ ⟧ → ℕ} →
  ((s : Shape σ) → Code (prod (prod (Ints σ s) ρ) (Toks (grow σ s k))) τ
    (λ ((x , y) , _) → f s x y) (λ ((_ , y) , _) → c s y)) →
  Code (prod (prod σ ρ) (Toks k)) τ
    (λ ((v , y) , _) → f (shape σ v) (toInts σ v) y) (λ ((v , y) , _) → c (shape σ v) y)
strip u64 ρ k m = m tt
strip (prod a b) ρ k m =
  first (assoc ⨾ left-comm) ⨾ strip b (prod a ρ) k λ t →
  first left-comm ⨾ strip a (prod (Ints b t) ρ) (grow b t k) λ s →
  first assoc⁻ ⨾ m (s , t)
strip (sum a b) ρ k m =
  assoc ⨾ code-case (assoc⁻ ⨾ strip a ρ k λ s → m (inl s)) (assoc⁻ ⨾ strip b ρ k λ t → m (inr t))
strip (own a) ρ k m =
  assoc ⨾ first unbox ⨾ assoc ⨾ second left-comm ⨾ assoc⁻ ⨾ strip a ρ (suc k) m

-- 型 `ρ` の値は複製でき、そこから変数 `p` の値を読めるとする。
module _ {ρ : Ty} (cp : Copy ρ) {P : Type} {ι : ⟦ ρ ⟧ → P → Word64}
  (read : (p : P) → Code ρ u64 (λ x → ι x p) (λ _ → 0)) where

  -- 式の値を計算する。
  compile : (t : Expr P) → Code ρ u64 (λ x → value (ι x) t) (λ _ → 0)
  compile (var p) = read p
  compile (lit n) = code-lit n ⨾ swap ⨾ drop cp
  compile (binop op t₁ t₂) =
    dup cp ⨾ first (compile t₁) ⨾ second (compile t₂) ⨾ code-binop op

  -- 機械整数の代わりに式を持つ値 `y` を、式を計算しながら組み立てる。
  -- `own` の中身は空いた領域に入れる。空いた領域は `k` 個余る。
  pack : (τ : Ty) (y : ⟦ τ ⟧[ Expr P ]) (k : ℕ) →
    Σ[ g ∈ (⟦ Toks (grow τ (shape τ y) k) ⟧ → ⟦ Toks k ⟧) ]
      Code (prod ρ (Toks (grow τ (shape τ y) k))) (prod τ (prod ρ (Toks k)))
        (λ (x , t) → mapPure τ (value (ι x)) y , x , g t) (λ _ → 0)
  pack u64 t _ = _ , first (dup cp ⨾ first (compile t)) ⨾ assoc
  pack (prod a b) (y , z) k = _ , pack a y _ .snd ⨾ second (pack b z k .snd) ⨾ assoc⁻
  pack (sum a b) (inl y) k = _ , pack a y k .snd ⨾ first code-inl
  pack (sum a b) (inr z) k = _ , pack b z k .snd ⨾ first code-inr
  pack (own a) y k = _ , pack a y (suc k) .snd ⨾ second left-comm ⨾ assoc⁻ ⨾ first box

-- 一様な関数を計算する項。どの文脈の上でも型が付き、領域の数が増える分だけ確保する。
uniform-code : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  Code σ τ f (λ v → cells τ (f v) ∸ cells σ v)
uniform-code {σ = σ} {τ = τ} {f = f} (φ , e) =
  recode computes allocates
    (code-lit (fromℕ 0) ⨾ code-lit (fromℕ 0) ⨾ strip σ u64 0 λ s →
      let cp = Ints-copy σ s , tt in
      second (adjust (grow σ s 0) (grow τ (shape τ (φ s)) 0) .snd) ⨾
      pack cp (λ p → drop tt ⨾ code-look σ s p) τ (φ s) 0 .snd ⨾ drop (cp , tt))
  where
  computes : ∀ v → mapPure τ (value (look σ (shape σ v) (toInts σ v))) (φ (shape σ v)) ≡ f v
  computes v =
    cong (λ ι → mapPure τ (value ι) (φ (shape σ v))) (funExt (look-toInts σ v)) ∙ sym (e v)

  allocates : ∀ v → (grow τ (shape τ (φ (shape σ v))) 0 ∸ grow σ (shape σ v) 0) + 0 ≡
    cells τ (f v) ∸ cells σ v
  allocates v =
    +-zero _ ∙ cong₂ _∸_ (grow-cells τ (φ (shape σ v)) 0) (grow-cells σ v 0) ∙
    ∸-cancelʳ _ (cells σ v) 0 ∙
    cong (_∸ cells σ v) (sym (cells-mapPure τ _ (φ (shape σ v))) ∙ cong (cells τ) (sym (e v)))

-- 形ごとに一様な関数は、出力の領域の数から入力の領域の数を引いた回数だけ確保する項で書ける。
-- 出力の領域の数のほうが少なければ、引いた値は `0` で、確保しない。
uniform-optimal : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ]
    ((v : ⟦ σ ⟧) → (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ cells τ (f v) ∸ cells σ v))
uniform-optimal u =
  let m = uniform-code u in
  m .term , m .typed [] , λ v → m .sound [] v tt , m .priced [] v tt
