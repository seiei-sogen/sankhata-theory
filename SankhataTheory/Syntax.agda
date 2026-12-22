-- 対象言語の型と項
--
-- 対象言語は、機械整数、積、和、`own` と、`own` の中身の二級の借用を持つ。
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

-- 機械整数の代わりになる代数。定数と二項演算を持つ。
-- 純粋な意味と機械は、この代数について一般に定義する。
-- どちらも機械整数の値で分岐しないので、この代数を取り替えても同じ道筋をたどる。
record Alg : Type₁ where
  field
    Int : Type
    const : Word64 → Int
    apply : BinOp → Int → Int → Int

open Alg public

-- 機械整数の代数。
word64 : Alg
word64 = record { Int = Word64 ; const = λ n → n ; apply = eval }

data Tm : Type
data Cmd : Type

-- 対象言語の項。
-- 変数は de Bruijn 添字で、`0` が最も内側の束縛を指す。
data Tm where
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
  -- `own` の値 `e` の中身がある場所を `c` に貸す。`c` が終わると、`own` の値と `c` の結果の対を返す。
  borrow : (e : Tm) (c : Cmd) → Tm

-- 借りた場所を使う手続き。
-- 場所は変数にならないので、値として保存することも、返すこともできない。
data Cmd where
  -- 場所の中身を、その場で `e` の値に書き換える。古い中身を返す。
  exchange : (e : Tm) → Cmd
  -- 場所に触れずに、`e` の値を返す。
  ret : (e : Tm) → Cmd
  -- `c₁` のあとに、同じ場所を借りて `c₂` を動かす。`c₂` の中で、添字 `0` が `c₁` の結果を指す。
  seq : (c₁ c₂ : Cmd) → Cmd
  -- 場所にある対の、片方の成分だけを `c` に貸す。
  onFst : (c : Cmd) → Cmd
  onSnd : (c : Cmd) → Cmd
  -- 場所にある `own` の値が指す領域を `c` に貸す。
  onOwn : (c : Cmd) → Cmd
  -- 場所にある和の値で分岐し、その中身を貸す。
  onSum : (c₁ c₂ : Cmd) → Cmd
