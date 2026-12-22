-- 対象言語の型と項
--
-- M1 の対象言語は、機械整数、積、和、`own` だけを持つ。
-- 項は de Bruijn 添字で変数を表し、型の注釈を持たない。
module SankhataTheory.Syntax where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; _+_; _∸_; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit)
open import Agda.Builtin.Word public
  using (Word64) renaming (primWord64ToNat to toℕ; primWord64FromNat to fromℕ)

-- 対象言語の型。
data Ty : Type where
  -- 64 ビットの機械整数。
  u64 : Ty
  -- 積。二つの成分は交わらないヒープの断片を所有する。
  prod : (a b : Ty) → Ty
  -- 和。
  sum : (a b : Ty) → Ty
  -- ヒープ上の領域を一意に所有する型。
  own : (a : Ty) → Ty

-- 複製も破棄も暗黙にできる型である。
-- `own` を含まない型がこれに当たり、その値はヒープを所有しない。
Copy : Ty → Type
Copy u64 = Unit
Copy (prod a b) = Copy a × Copy b
Copy (sum a b) = Copy a × Copy b
Copy (own _) = ⊥

-- 機械整数の二項演算。どれも 2^64 を法とする。
data BinOp : Type where
  add sub mul : BinOp

-- 二項演算の値。`fromℕ` が 2^64 を法とする剰余をとる。
eval : BinOp → Word64 → Word64 → Word64
eval add x y = fromℕ (toℕ x + toℕ y)
eval sub x y = fromℕ ((toℕ x + 18446744073709551616) ∸ toℕ y)
eval mul x y = fromℕ (toℕ x · toℕ y)

-- 対象言語の項。
-- 変数は de Bruijn 添字で、`0` が最も内側の束縛を指す。
data Tm : Type where
  var : (i : ℕ) → Tm
  lit : (n : Word64) → Tm
  binop : (op : BinOp) (e₁ e₂ : Tm) → Tm
  pair : (e₁ e₂ : Tm) → Tm
  -- 対 `e₁` を分解して `e₂` を動かす。`e₂` の中で、添字 `1` が第一成分、`0` が第二成分を指す。
  letPair : (e₁ e₂ : Tm) → Tm
  inl : (e : Tm) → Tm
  inr : (e : Tm) → Tm
  -- 和 `e` で分岐する。どちらの枝でも、添字 `0` が中身を指す。
  case : (e e₁ e₂ : Tm) → Tm
  -- `e₁` の値を束縛して `e₂` を動かす。
  letIn : (e₁ e₂ : Tm) → Tm
  -- 領域を確保して `e` の値を入れ、`own` の値を作る。
  alloc : (e : Tm) → Tm
  -- `own` の値 `e` を消費する。領域を解放して、中身を返す。
  free : (e : Tm) → Tm
  -- `own` の値 `e₁` の中身を、その場で `e₂` の値に書き換える。`own` の値と古い中身の対を返す。
  replace : (e₁ e₂ : Tm) → Tm
