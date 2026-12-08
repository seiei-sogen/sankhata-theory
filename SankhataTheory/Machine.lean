import SankhataTheory.Syntax
import SankhataTheory.Heap

/-!
# 機械

ヒープのある抽象機械を、定義的インタプリタ `run` として与える。
GC はない。領域は `alloc` が確保し、`free` が解放する。
機械は型も所有も見ない。型の付かない項も動かせて、そのときはエラーで止まりうる。
-/

namespace SankhataTheory

/--
機械の値。対と和は値の中に直接並べ、領域を使わない。
領域を指すのは `addr` だけである。
-/
inductive Val where
  | int (n : BitVec 64)
  | pair (w₁ w₂ : Val)
  | inl (w : Val)
  | inr (w : Val)
  | addr (a : Addr)
  deriving DecidableEq, Repr

/--
機械のメモリ。確保されている領域ごとに機械の値を一つ持つヒープと、次に確保するアドレスの組である。
機械は `next` から順にアドレスを確保し、解放したアドレスを二度と使わない。
-/
structure Mem where
  heap : Heap Val
  next : Addr

/-- 空のヒープから始める機械のメモリ。 -/
def Mem.init : Mem := ⟨∅, 0⟩

/-- 機械のエラー。はじめの二つがメモリエラーである。 -/
inductive Err where
  /-- 領域のないアドレス `a` を読み書きした。 -/
  | invalidAccess (a : Addr)
  /-- 領域のないアドレス `a` を解放した。 -/
  | invalidFree (a : Addr)
  /-- 値の形が演算に合わない。 -/
  | stuck
  deriving DecidableEq, Repr

/-- 機械の計算。メモリを受け取り、エラーか、結果と新しいメモリの組を返す。 -/
def M (α : Type) : Type := Mem → Except Err (α × Mem)

namespace M

/-- 結果を返すだけで、メモリに触れない。 -/
protected def pure (a : α) : M α := fun σ => .ok (a, σ)

/-- `m` のあとに `k` を動かす。`m` がエラーなら、そこで止まる。 -/
protected def bind (m : M α) (k : α → M β) : M β := fun σ =>
  match m σ with
  | .ok (a, σ') => k a σ'
  | .error e => .error e

instance : Monad M where
  pure := M.pure
  bind := M.bind

/-- エラーで止まる。 -/
def fail (e : Err) : M α := fun _ => .error e

/-- 領域を一つ確保して `w` を入れ、そのアドレスを返す。メモリは無限で、確保は失敗しない。 -/
def alloc (w : Val) : M Addr := fun σ => .ok (σ.next, ⟨σ.heap.insert σ.next w, σ.next + 1⟩)

/-- アドレス `a` の領域を解放して、中身を返す。 -/
def free (a : Addr) : M Val := fun σ =>
  match σ.heap a with
  | some w => .ok (w, ⟨σ.heap.erase a, σ.next⟩)
  | none => .error (.invalidFree a)

/-- アドレス `a` の領域の中身を、その場で `w` に書き換える。古い中身を返す。 -/
def swap (a : Addr) (w : Val) : M Val := fun σ =>
  match σ.heap a with
  | some old => .ok (old, ⟨σ.heap.insert a w, σ.next⟩)
  | none => .error (.invalidAccess a)

@[simp] theorem bind_apply (m : M α) (k : α → M β) (σ : Mem) :
    (m >>= k) σ = match m σ with
      | .ok (a, σ') => k a σ'
      | .error e => .error e := rfl

end M

/--
機械の実行。`run e ρ σ` は、項 `e` を、環境 `ρ` とメモリ `σ` から動かす。
環境は機械の値の並びで、de Bruijn 添字で引く。
変数を使っても環境からは消えない。同じ `own` の値を二度使う項も動き、
そのアドレスが解放済みならメモリエラーで止まる。
-/
def run : Tm → List Val → M Val
  | .var i, ρ =>
    match ρ[i]? with
    | some w => pure w
    | none => M.fail .stuck
  | .lit n, _ => pure (.int n)
  | .binop op e₁ e₂, ρ => do
    let w₁ ← run e₁ ρ
    let w₂ ← run e₂ ρ
    match w₁, w₂ with
    | .int x, .int y => pure (.int (op.eval x y))
    | _, _ => M.fail .stuck
  | .pair e₁ e₂, ρ => do
    let w₁ ← run e₁ ρ
    let w₂ ← run e₂ ρ
    pure (.pair w₁ w₂)
  | .letPair e₁ e₂, ρ => do
    let w ← run e₁ ρ
    match w with
    | .pair w₁ w₂ => run e₂ (w₂ :: w₁ :: ρ)
    | _ => M.fail .stuck
  | .inl e, ρ => do
    let w ← run e ρ
    pure (.inl w)
  | .inr e, ρ => do
    let w ← run e ρ
    pure (.inr w)
  | .case e e₁ e₂, ρ => do
    let w ← run e ρ
    match w with
    | .inl w' => run e₁ (w' :: ρ)
    | .inr w' => run e₂ (w' :: ρ)
    | _ => M.fail .stuck
  | .letIn e₁ e₂, ρ => do
    let w ← run e₁ ρ
    run e₂ (w :: ρ)
  | .alloc e, ρ => do
    let w ← run e ρ
    let a ← M.alloc w
    pure (.addr a)
  | .free e, ρ => do
    let w ← run e ρ
    match w with
    | .addr a => M.free a
    | _ => M.fail .stuck
  | .replace e₁ e₂, ρ => do
    let w₁ ← run e₁ ρ
    let w₂ ← run e₂ ρ
    match w₁ with
    | .addr a => do
      let old ← M.swap a w₂
      pure (.pair (.addr a) old)
    | _ => M.fail .stuck

end SankhataTheory
