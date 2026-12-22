-- 形ごとに一様な関数
--
-- 型 `τ` の純粋な値は、形と、形が決める位置に置いた機械整数とに分かれる。
-- 関数 `f : ⟦ σ ⟧ → ⟦ τ ⟧` が一様であるとは、入力の形だけから、出力の形と、
-- 出力の位置ごとの式とが決まることである。
-- 式は、入力の機械整数から、定数と二項演算で作る。
--
-- 機械と項は、機械整数の値で分岐できない。
-- 項が計算できる純粋な関数は、一様な関数に限る (`Symbolic`)。逆に、一様な関数はどれも項で書ける (`Optimal`)。
module SankhataTheory.Uniform where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure

private variable
  N N' X : Type

-- 純粋な値の形。機械整数を忘れたものである。
Shape : Ty → Type
Shape u64 = Unit
Shape (prod a b) = Shape a × Shape b
Shape (sum a b) = Shape a ⊎ Shape b
Shape (own a) = Shape a

-- 形 `s` の値が機械整数を持つ位置。
Pos : (τ : Ty) → Shape τ → Type
Pos u64 _ = Unit
Pos (prod a b) (s , t) = Pos a s ⊎ Pos b t
Pos (sum a b) (inl s) = Pos a s
Pos (sum a b) (inr t) = Pos b t
Pos (own a) s = Pos a s

-- 純粋な値の形。
shape : (τ : Ty) → ⟦ τ ⟧[ N ] → Shape τ
shape u64 _ = tt
shape (prod a b) (x , y) = shape a x , shape b y
shape (sum a b) (inl x) = inl (shape a x)
shape (sum a b) (inr y) = inr (shape b y)
shape (own a) x = shape a x

-- 純粋な値が、位置ごとに持つ機械整数。
ints : (τ : Ty) (v : ⟦ τ ⟧[ N ]) → Pos τ (shape τ v) → N
ints u64 n _ = n
ints (prod a b) (x , y) (inl p) = ints a x p
ints (prod a b) (x , y) (inr p) = ints b y p
ints (sum a b) (inl x) p = ints a x p
ints (sum a b) (inr y) p = ints b y p
ints (own a) x p = ints a x p

-- 形の各位置に機械整数を置いた、純粋な値。
plug : (τ : Ty) (s : Shape τ) → (Pos τ s → N) → ⟦ τ ⟧[ N ]
plug u64 _ g = g tt
plug (prod a b) (s , t) g = plug a s (λ p → g (inl p)) , plug b t (λ p → g (inr p))
plug (sum a b) (inl s) g = inl (plug a s g)
plug (sum a b) (inr t) g = inr (plug b t g)
plug (own a) s g = plug a s g

-- 形 `s` に機械整数を置いた値の形は、`s` である。
shape-plug : (τ : Ty) (s : Shape τ) (g : Pos τ s → N) → shape τ (plug τ s g) ≡ s
shape-plug u64 _ _ = refl
shape-plug (prod a b) (s , t) g = cong₂ _,_ (shape-plug a s _) (shape-plug b t _)
shape-plug (sum a b) (inl s) g = cong inl (shape-plug a s g)
shape-plug (sum a b) (inr t) g = cong inr (shape-plug b t g)
shape-plug (own a) s g = shape-plug a s g

-- 純粋な値は、形と機械整数から組み立て直せる。
plug-ints : (τ : Ty) (v : ⟦ τ ⟧[ N ]) → plug τ (shape τ v) (ints τ v) ≡ v
plug-ints u64 _ = refl
plug-ints (prod a b) (x , y) = cong₂ _,_ (plug-ints a x) (plug-ints b y)
plug-ints (sum a b) (inl x) = cong inl (plug-ints a x)
plug-ints (sum a b) (inr y) = cong inr (plug-ints b y)
plug-ints (own a) x = plug-ints a x

-- 純粋な値が持つ機械整数を、一斉に写す。
mapPure : (τ : Ty) → (N → N') → ⟦ τ ⟧[ N ] → ⟦ τ ⟧[ N' ]
mapPure u64 g n = g n
mapPure (prod a b) g (x , y) = mapPure a g x , mapPure b g y
mapPure (sum a b) g (inl x) = inl (mapPure a g x)
mapPure (sum a b) g (inr y) = inr (mapPure b g y)
mapPure (own a) g x = mapPure a g x

mapPure-plug : (τ : Ty) (s : Shape τ) (g : N → N') (ι : Pos τ s → N) →
  mapPure τ g (plug τ s ι) ≡ plug τ s (λ p → g (ι p))
mapPure-plug u64 _ g ι = refl
mapPure-plug (prod a b) (s , t) g ι = cong₂ _,_ (mapPure-plug a s g _) (mapPure-plug b t g _)
mapPure-plug (sum a b) (inl s) g ι = cong inl (mapPure-plug a s g ι)
mapPure-plug (sum a b) (inr t) g ι = cong inr (mapPure-plug b t g ι)
mapPure-plug (own a) s g ι = mapPure-plug a s g ι

-- 機械整数の代数の準同型。定数と二項演算を保つ。
record Hom (A B : Alg) : Type where
  field
    fun : A .Int → B .Int
    fun-const : ∀ n → fun (A .const n) ≡ B .const n
    fun-apply : ∀ op x y → fun (A .apply op x y) ≡ B .apply op (fun x) (fun y)

-- 機械整数の式。`X` の元を変数とする。
data Expr (X : Type) : Type where
  var : (x : X) → Expr X
  lit : (n : Word64) → Expr X
  binop : (op : BinOp) (t₁ t₂ : Expr X) → Expr X

-- 変数に代数 `A` の元を割り当てたときの、式の値。
valueIn : (A : Alg) → (X → A .Int) → Expr X → A .Int
valueIn A ι (var x) = ι x
valueIn A ι (lit n) = A .const n
valueIn A ι (binop op t₁ t₂) = A .apply op (valueIn A ι t₁) (valueIn A ι t₂)

-- 変数に機械整数を割り当てたときの、式の値。
value : (X → Word64) → Expr X → Word64
value = valueIn word64

-- 式の代数。`X` が生成する自由な代数で、変数への割り当ては準同型に延びる。
expr : Type → Alg
expr X = record { Int = Expr X ; const = lit ; apply = binop }

extend : (A : Alg) → (X → A .Int) → Hom (expr X) A
extend A ι = record { fun = valueIn A ι ; fun-const = λ _ → refl ; fun-apply = λ _ _ _ → refl }

-- `f` は形ごとに一様である。
-- `φ s` は、入力の形が `s` のときの出力で、入力の機械整数の式を持つ。
Uniform : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
Uniform σ τ f =
  Σ[ φ ∈ ((s : Shape σ) → ⟦ τ ⟧[ Expr (Pos σ s) ]) ]
    ((v : ⟦ σ ⟧) → f v ≡ mapPure τ (value (ints σ v)) (φ (shape σ v)))
