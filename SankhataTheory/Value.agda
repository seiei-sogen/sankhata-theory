-- 機械の値
--
-- 機械の値、一つの領域の中の位置、機械のエラーを定義する。
module SankhataTheory.Value where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_; _,_)
open import SankhataTheory.Syntax using (Word64)
open import SankhataTheory.Heap using (Addr)

private variable
  A N : Type

-- 機械の値。対と和は値の中に直接並べ、領域を使わない。
-- 領域を指すのは `addr` だけである。
-- `N` は機械整数の代わりに持つ元の型である。
data Val[_] (N : Type) : Type where
  int : (n : N) → Val[ N ]
  pair : (w₁ w₂ : Val[ N ]) → Val[ N ]
  inl : (w : Val[ N ]) → Val[ N ]
  inr : (w : Val[ N ]) → Val[ N ]
  addr : (a : Addr) → Val[ N ]

-- 機械整数を持つ機械の値。
Val : Type
Val = Val[ Word64 ]

int-inj : {n m : N} → int n ≡ int m → n ≡ m
int-inj {n = n} = cong λ { (int k) → k ; _ → n }

-- 値の成分。`π₁` と `π₂` は対の成分を、`ι₁` と `ι₂` は和の中身を指す。
data Dir : Type where
  π₁ π₂ ι₁ ι₂ : Dir

-- 領域の中の位置。内側の成分ほど前に並べる。
-- 対と和は領域の中に直接並ぶので、領域の先頭からのずれに当たる。
Offset : Type
Offset = List Dir

-- 機械の場所。領域のアドレスと、その領域の中の位置の組である。
Place : Type
Place = Addr × Offset

-- 値の成分 `δ` と、その成分を取り替える関数。値の形が合わなければ、どちらもない。
focus : Val[ N ] → Dir → Maybe (Val[ N ] × (Val[ N ] → Val[ N ]))
focus (pair w₁ w₂) π₁ = just (w₁ , λ x → pair x w₂)
focus (pair w₁ w₂) π₂ = just (w₂ , pair w₁)
focus (inl w) ι₁ = just (w , inl)
focus (inr w) ι₂ = just (w , inr)
focus _ _ = nothing

-- 領域の値の、位置 `o` にある値と、そこを取り替えた領域の値を作る関数。
focusAt : Offset → Val[ N ] → Maybe (Val[ N ] × (Val[ N ] → Val[ N ]))
focusAt [] w = just (w , λ x → x)
focusAt (δ ∷ o) w =
  Maybe.rec nothing (λ (v , k) → map-Maybe (λ (v' , k') → v' , λ x → k (k' x)) (focus v δ))
    (focusAt o w)

-- 機械のエラー。はじめの二つがメモリエラーである。
data Err : Type where
  -- 領域のないアドレス `a` を読み書きした。
  invalidAccess : (a : Addr) → Err
  -- 領域のないアドレス `a` を解放した。
  invalidFree : (a : Addr) → Err
  -- 値の形が演算に合わない。
  stuck : Err

-- 環境を de Bruijn 添字で引く。
lookup : List A → ℕ → Maybe A
lookup [] _ = nothing
lookup (x ∷ _) zero = just x
lookup (_ ∷ xs) (suc i) = lookup xs i
