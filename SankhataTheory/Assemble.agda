-- 一様な関数を計算する項の組み立て
--
-- 形ごとに一様な関数を計算する項を、次の三つを順に行って組み立てる (`assemble`)。
--
-- - 和の値で分岐しながら、入力を、機械整数の組と空いた領域とに分ける (`strip`)。
-- - 空いた領域の並びを、出力に要る並びに変える。この部品 (`Refit`) は、入力の形ごとに受け取る。
-- - 機械整数の式を計算し、空いた領域に入れながら、出力を組み立てる (`pack`)。
--
-- 空いた領域には、同じ種類の、暗黙に捨ててよい中身を入れておく。
-- だから、`strip` と `pack` の `replace` は、領域の種類を変えない。`borrow` は使わない。
-- 導出の中の `replace` に課す条件 `P` は、種類が変わらないときに成り立つなら、何でもよい。
open import Cubical.Foundations.Prelude
open import SankhataTheory.Syntax
open import SankhataTheory.Class

module SankhataTheory.Assemble (B : Type) (C : Classification)
  (P : Ty → Ty → Type) (same-class : ∀ {a b} → Classification.SameClass C a b → P a b) where

open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.Conservation using (swap-left)

open Classification C
open import SankhataTheory.Code B P

private variable
  N N' : Type
  a σ τ : Ty

-- 空いた領域を並べて持つ型。`ks` は領域の種類の並びである。領域の中身と、末尾の機械整数は使わない。
Toks : List Class → Ty
Toks [] = u64
Toks (k ∷ ks) = prod (own (blank k)) (Toks ks)

-- 空いた領域の並びを、`n` 回確保して、`ks` から `ms` に変える項。
-- 空いた領域の中身は使わないので、中身がどう変わるかは、関数 `g` があることだけを述べる。
Refit : (ks ms : List Class) → ℕ → Type
Refit ks ms n = Σ[ g ∈ (⟦ Toks ks ⟧ → ⟦ Toks ms ⟧) ] Code (Toks ks) (Toks ms) g (λ _ → n)

-- 空いた領域をすべて解放する。
release : (ks : List Class) → Refit ks [] 0
release [] = _ , code-var
release (k ∷ ks) = _ , first code-free ⨾ swap ⨾ drop (blank-copy k) ⨾ release ks .snd

-- 空いた領域に値を入れる。
box : Code (prod a (own (blank (class a)))) (own a) fst (λ _ → 0)
box = swap ⨾ code-replace (same-class (class-blank _)) ⨾ drop (blank-copy _)

-- `Copy` の型の値を一つ添える。どの値かは使わない。
filler : (b : Ty) → Copy b → Σ[ x ∈ ⟦ b ⟧ ] Code a (prod a b) (_, x) (λ _ → 0)
filler u64 _ = _ , code-lit (fromℕ 0)
filler (prod a b) (ca , cb) = _ , filler a ca .snd ⨾ filler b cb .snd ⨾ assoc
filler (sum a b) (ca , _) = _ , filler a ca .snd ⨾ second code-inl

-- 領域から値を取り出す。領域は空いたまま残る。
unbox : Σ[ x ∈ ⟦ blank (class a) ⟧ ] Code (own a) (prod a (own (blank (class a)))) (_, x) (λ _ → 0)
unbox = _ , filler _ (blank-copy _) .snd ⨾ code-replace (same-class (sym (class-blank _))) ⨾ swap

-- 先頭の空いた領域の種類を変える。
relabel : {k m : Class} {ks : List Class} → P (blank k) (blank m) → Refit (k ∷ ks) (m ∷ ks) 0
relabel p = _ , first (filler _ (blank-copy _) .snd ⨾ code-replace p ⨾ drop (blank-copy _))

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

-- 形 `s` の値が所有する領域の種類を、`ks` の前に並べたもの。
-- `strip` と `pack` が領域を扱う順に並べるので、`Toks` の添字を取り替えずに済む。
grow : (τ : Ty) → Shape τ → List Class → List Class
grow u64 _ ks = ks
grow (prod a b) (s , t) ks = grow a s (grow b t ks)
grow (sum a b) (inl s) ks = grow a s ks
grow (sum a b) (inr t) ks = grow b t ks
grow (own a) s ks = grow a s (class a ∷ ks)

-- 形 `s` の値が所有する領域の種類の並び。
owned : (τ : Ty) → Shape τ → List Class
owned τ s = grow τ s []

-- 型 `σ` の値を、機械整数の組と空いた領域とに分けてから、続きを動かす。
-- 続きは、形 `s` ごとに与える。続きの意味と確保の回数は、空いた領域の中身によらない。
-- 型 `ρ` の値は、分けている間、脇に置く。
strip : (σ ρ : Ty) (ks : List Class) {f : (s : Shape σ) → ⟦ Ints σ s ⟧ → ⟦ ρ ⟧ → ⟦ τ ⟧}
  {c : Shape σ → ⟦ ρ ⟧ → ℕ} →
  ((s : Shape σ) → Code (prod (prod (Ints σ s) ρ) (Toks (grow σ s ks))) τ
    (λ ((x , y) , _) → f s x y) (λ ((_ , y) , _) → c s y)) →
  Code (prod (prod σ ρ) (Toks ks)) τ
    (λ ((v , y) , _) → f (shape σ v) (toInts σ v) y) (λ ((v , y) , _) → c (shape σ v) y)
strip u64 ρ ks m = m tt
strip (prod a b) ρ ks m =
  first (assoc ⨾ left-comm) ⨾ strip b (prod a ρ) ks λ t →
  first left-comm ⨾ strip a (prod (Ints b t) ρ) (grow b t ks) λ s →
  first assoc⁻ ⨾ m (s , t)
strip (sum a b) ρ ks m =
  assoc ⨾ code-case (assoc⁻ ⨾ strip a ρ ks λ s → m (inl s)) (assoc⁻ ⨾ strip b ρ ks λ t → m (inr t))
strip (own a) ρ ks m =
  assoc ⨾ first (unbox .snd) ⨾ assoc ⨾ second left-comm ⨾ assoc⁻ ⨾ strip a ρ (class a ∷ ks) m

-- 型 `ρ` の値は複製でき、そこから変数 `p` の値を読めるとする。
module _ {ρ : Ty} (cp : Copy ρ) {X : Type} {ι : ⟦ ρ ⟧ → X → Word64}
  (read : (p : X) → Code ρ u64 (λ x → ι x p) (λ _ → 0)) where

  -- 式の値を計算する。
  compile : (t : Expr X) → Code ρ u64 (λ x → value (ι x) t) (λ _ → 0)
  compile (var p) = read p
  compile (lit n) = code-lit n ⨾ swap ⨾ drop cp
  compile (binop op t₁ t₂) =
    dup cp ⨾ first (compile t₁) ⨾ second (compile t₂) ⨾ code-binop op

  -- 機械整数の代わりに式を持つ値 `y` を、式を計算しながら組み立てる。
  -- `own` の中身は空いた領域に入れる。空いた領域は `ks` だけ余る。
  pack : (τ : Ty) (y : ⟦ τ ⟧[ Expr X ]) (ks : List Class) →
    Σ[ g ∈ (⟦ Toks (grow τ (shape τ y) ks) ⟧ → ⟦ Toks ks ⟧) ]
      Code (prod ρ (Toks (grow τ (shape τ y) ks))) (prod τ (prod ρ (Toks ks)))
        (λ (x , t) → mapPure τ (value (ι x)) y , x , g t) (λ _ → 0)
  pack u64 t _ = _ , first (dup cp ⨾ first (compile t)) ⨾ assoc
  pack (prod a b) (y , z) ks = _ , pack a y _ .snd ⨾ second (pack b z ks .snd) ⨾ assoc⁻
  pack (sum a b) (inl y) ks = _ , pack a y ks .snd ⨾ first code-inl
  pack (sum a b) (inr z) ks = _ , pack b z ks .snd ⨾ first code-inr
  pack (own a) y ks = _ , pack a y (class a ∷ ks) .snd ⨾ second left-comm ⨾ assoc⁻ ⨾ first box

-- 一様な関数を計算する項。
-- 空いた領域の並びを合わせる部品 `refit` を、入力の形 `s` ごとに受け取る。確保するのは、この部品だけである。
assemble : {f : ⟦ σ ⟧ → ⟦ τ ⟧} ((φ , _) : Uniform σ τ f) {c : Shape σ → ℕ} →
  ((s : Shape σ) → Refit (owned σ s) (owned τ (shape τ (φ s))) (c s)) →
  Code σ τ f (λ v → c (shape σ v))
assemble {σ = σ} {τ = τ} {f = f} (φ , e) refit =
  recode computes (λ _ → +-zero _)
    (code-lit (fromℕ 0) ⨾ code-lit (fromℕ 0) ⨾ strip σ u64 [] λ s →
      let cp = Ints-copy σ s , tt in
      second (refit s .snd) ⨾
      pack cp (λ p → drop tt ⨾ code-look σ s p) τ (φ s) [] .snd ⨾ drop (cp , tt))
  where
  computes : ∀ v → mapPure τ (value (look σ (shape σ v) (toInts σ v))) (φ (shape σ v)) ≡ f v
  computes v =
    cong (λ ι → mapPure τ (value ι) (φ (shape σ v))) (funExt (look-toInts σ v)) ∙ sym (e v)

-- 種類が `k` の領域の重さを `w k` とした、並び `ks` の重さの和。
total : (w : Class → ℕ) → List Class → ℕ
total w [] = 0
total w (k ∷ ks) = w k + total w ks

-- 並び `ks` から、条件 `Q` を満たす種類の空いた領域を一つ探し、先頭に出す。残りの並びは `ks'` である。
-- 並べ替えるだけなので、どう重さを付けても、重さの和は変わらない。
find : {Q : Class → Type} (Q? : (k : Class) → Dec (Q k)) (ks : List Class) →
  1 ≤ total (λ k → indicator (Q? k)) ks →
  Σ[ k ∈ Class ] Σ[ ks' ∈ List Class ] Q k ×
    ((w : Class → ℕ) → total w ks ≡ total w (k ∷ ks')) × Refit ks (k ∷ ks') 0
find _ [] p = ⊥.rec (¬-<-zero p)
find Q? (k ∷ ks) p with Q? k
... | yes q = k , ks , q , (λ _ → refl) , _ , code-var
... | no _ =
  let (j , ks' , q , same , _ , m) = find Q? ks p
  in j , k ∷ ks' , q , (λ w → cong (w k +_) (same w) ∙ swap-left (w k) (w j) _) ,
     _ , second m ⨾ left-comm

private
  grow-total : (w : Class → ℕ) (τ : Ty) (v : ⟦ τ ⟧[ N ]) (ks : List Class) →
    total w (grow τ (shape τ v) ks) ≡ weight (λ a → w (class a)) τ v + total w ks
  grow-total w u64 _ _ = refl
  grow-total w (prod a b) (x , y) ks =
    grow-total w a x _ ∙ cong (weight _ a x +_) (grow-total w b y ks) ∙ +-assoc (weight _ a x) _ _
  grow-total w (sum a b) (inl x) ks = grow-total w a x ks
  grow-total w (sum a b) (inr y) ks = grow-total w b y ks
  grow-total w (own a) x ks =
    grow-total w a x _ ∙ +-assoc (weight _ a x) (w (class a)) _ ∙
    cong (_+ total w ks) (+-comm (weight _ a x) _)

  -- 領域の重さは、値が持つ機械整数によらない。
  weight-mapPure : (w : Ty → ℕ) (τ : Ty) (g : N → N') (v : ⟦ τ ⟧[ N ]) →
    weight w τ (mapPure τ g v) ≡ weight w τ v
  weight-mapPure w u64 _ _ = refl
  weight-mapPure w (prod a b) g (x , y) =
    cong₂ _+_ (weight-mapPure w a g x) (weight-mapPure w b g y)
  weight-mapPure w (sum a b) g (inl x) = weight-mapPure w a g x
  weight-mapPure w (sum a b) g (inr y) = weight-mapPure w b g y
  weight-mapPure w (own a) g x = cong (w a +_) (weight-mapPure w a g x)

-- 値の形が決める領域の並びは、値の表現が所有する領域と、同じ重さを持つ。
owned-total : (w : Class → ℕ) (τ : Ty) (v : ⟦ τ ⟧[ N ]) →
  total w (owned τ (shape τ v)) ≡ weight (λ a → w (class a)) τ v
owned-total w τ v = grow-total w τ v [] ∙ +-zero _

-- 一様な関数では、入力の形が決める出力の領域の並びも、出力の表現が所有する領域と、同じ重さを持つ。
output-total : (w : Class → ℕ) (σ τ : Ty) {f : ⟦ σ ⟧ → ⟦ τ ⟧} ((φ , _) : Uniform σ τ f)
  (v : ⟦ σ ⟧) → total w (owned τ (shape τ (φ (shape σ v)))) ≡ weight (λ a → w (class a)) τ (f v)
output-total w σ τ (φ , e) v =
  owned-total w τ (φ (shape σ v)) ∙ sym (weight-mapPure _ τ _ (φ (shape σ v))) ∙
  cong (weight _ τ) (sym (e v))

-- 種類 `k` ごとに重さ `w k` があり、どの `w k` で量っても足りている並びは、確保せずに変えられるとする。
-- このとき、一様で、どの `w k` で量っても領域の重さの和を増やさない関数を、確保しない導出で計算できる。
assemble-in-place : (w : Class → Class → ℕ) →
  ((ks ms : List Class) → ((k : Class) → total (w k) ms ≤ total (w k) ks) → Refit ks ms 0) →
  {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
  ((k : Class) (v : ⟦ σ ⟧) →
    weight (λ a → w k (class a)) τ (f v) ≤ weight (λ a → w k (class a)) σ v) →
  TypedInPlace B P σ τ f
assemble-in-place {σ = σ} {τ = τ} w adjust u le =
  let m = assemble u λ s → adjust (owned σ s) _ (enough s) in
  m .term , m .typed [] , m .kept [] , λ v → m .sound [] v tt , m .priced [] v tt
  where
  -- 値についての条件は、形が決める並びについての条件になる。どの形も、その形の値を持つからである。
  enough : (s : Shape σ) (k : Class) →
    total (w k) (owned τ (shape τ (u .fst s))) ≤ total (w k) (owned σ s)
  enough s k =
    subst (λ s → total (w k) (owned τ (shape τ (u .fst s))) ≤ total (w k) (owned σ s))
      (shape-plug σ s _)
      (subst2 _≤_ (sym (output-total (w k) σ τ u v)) (sym (owned-total (w k) σ v)) (le k v))
    where
    v = plug σ s λ _ → fromℕ 0
