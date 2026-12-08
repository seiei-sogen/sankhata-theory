/-!
# 対象言語の型と項

M1 の対象言語は、機械整数、積、和、`own` だけを持つ。
項は de Bruijn 添字で変数を表し、型の注釈を持たない。
-/

namespace SankhataTheory

/-- 対象言語の型。 -/
inductive Ty where
  /-- 64 ビットの機械整数。 -/
  | u64
  /-- 積。二つの成分は交わらないヒープの断片を所有する。 -/
  | prod (a b : Ty)
  /-- 和。 -/
  | sum (a b : Ty)
  /-- ヒープ上の領域を一意に所有する型。 -/
  | own (a : Ty)
  deriving DecidableEq, Repr

/--
複製も破棄も暗黙にできる型かどうか。
`own` を含まない型がこれに当たり、その値はヒープを所有しない。
-/
def Ty.copy : Ty → Bool
  | .u64 => true
  | .prod a b => a.copy && b.copy
  | .sum a b => a.copy && b.copy
  | .own _ => false

/-- 機械整数の二項演算。どれも 2^64 を法とする。 -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- 二項演算の値。 -/
def BinOp.eval : BinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/--
対象言語の項。
変数は de Bruijn 添字で、`0` が最も内側の束縛を指す。
-/
inductive Tm where
  | var (i : Nat)
  | lit (n : BitVec 64)
  | binop (op : BinOp) (e₁ e₂ : Tm)
  | pair (e₁ e₂ : Tm)
  /-- 対 `e₁` を分解して `e₂` を動かす。`e₂` の中で、添字 `1` が第一成分、`0` が第二成分を指す。 -/
  | letPair (e₁ e₂ : Tm)
  | inl (e : Tm)
  | inr (e : Tm)
  /-- 和 `e` で分岐する。どちらの枝でも、添字 `0` が中身を指す。 -/
  | case (e e₁ e₂ : Tm)
  /-- `e₁` の値を束縛して `e₂` を動かす。 -/
  | letIn (e₁ e₂ : Tm)
  /-- 領域を確保して `e` の値を入れ、`own` の値を作る。 -/
  | alloc (e : Tm)
  /-- `own` の値 `e` を消費する。領域を解放して、中身を返す。 -/
  | free (e : Tm)
  /-- `own` の値 `e₁` の中身を、その場で `e₂` の値に書き換える。`own` の値と古い中身の対を返す。 -/
  | replace (e₁ e₂ : Tm)
  deriving DecidableEq, Repr

end SankhataTheory
