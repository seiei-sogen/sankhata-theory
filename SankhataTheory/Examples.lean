import SankhataTheory.Adequacy

/-!
# 例

型の付く例を二つと、型が付かずに機械がメモリエラーを起こす例を二つ置く。
-/

namespace SankhataTheory.Examples

/--
領域を確保して `1` を入れ、その場で `41` に書き換え、解放する。
古い中身と、解放して取り出した中身を足す。
-/
def replaceThenFree : Tm :=
  .letIn (.alloc (.lit 1)) <|
  .letPair (.replace (.var 0) (.lit 41)) <|
  .binop .add (.free (.var 1)) (.var 0)

/-- `replaceThenFree` に型が付く。 -/
def replaceThenFree_typed : HasType [] [] replaceThenFree .u64 :=
  .letIn .nil (.alloc (.lit .nil)) <|
  .letPair (.left .nil) (.replace (.left .nil) (.var (.here .nil)) (.lit (.skip .nil))) <|
  .binop (.right (.left (.skip .nil)))
    (.free (.var (.there nofun (.here (.skip .nil)))))
    (.var (.here (.skip (.skip .nil))))

example : replaceThenFree_typed.denote () = 42 := rfl

example : ∃ n, run replaceThenFree [] Mem.init = .ok (.int 42, ⟨∅, n⟩) :=
  adequacy_closed_u64 replaceThenFree_typed

/-- 和で分岐する。`letIn` が束縛する機械整数は複製できるので、分岐の前と枝の中で二度使う。 -/
def caseOnCopy : Tm :=
  .letIn (.lit 20) <|
  .case (.inl (.var 0))
    (.binop .add (.var 0) (.binop .add (.var 1) (.lit 2)))
    (.var 0)

/-- `caseOnCopy` に型が付く。`inr` の枝は、束縛した機械整数を使わずに捨てる。 -/
def caseOnCopy_typed : HasType [] [] caseOnCopy .u64 :=
  .letIn .nil (.lit .nil) <|
  .case (.both rfl .nil) (.inl (.var (.here .nil)))
    (.binop (.left (.right .nil)) (.var (.here (.skip .nil)))
      (.binop (.skip (.left .nil)) (.var (.there nofun (.here .nil))) (.lit (.skip (.skip .nil)))))
    (.var (.here (.copy rfl .nil)))

example : caseOnCopy_typed.denote () = 42 := rfl

/-- 同じ `own` の値を二度解放する。変数 `0` を二度使うので、型は付かない。 -/
def doubleFree : Tm :=
  .letIn (.alloc (.lit 1)) <|
  .pair (.free (.var 0)) (.free (.var 0))

/-- 機械は、二度目の解放でメモリエラーを起こす。 -/
theorem run_doubleFree : run doubleFree [] Mem.init = .error (.invalidFree 0) := rfl

/--
領域を解放し、別の領域を確保してから、解放した `own` の値の中身を書き換える。これも型は付かない。
解放したアドレスを再利用する機械では、この書き換えは成功してしまう。
-/
def useAfterFree : Tm :=
  .letIn (.alloc (.lit 1)) <|
  .letIn (.free (.var 0)) <|
  .letIn (.alloc (.lit 7)) <|
  .replace (.var 2) (.lit 99)

/-- 機械は、解放後の書き換えでメモリエラーを起こす。 -/
theorem run_useAfterFree : run useAfterFree [] Mem.init = .error (.invalidAccess 0) := rfl

/-- `doubleFree` には、どの型も付かない。 -/
theorem doubleFree_untypable {τ : Ty} (d : HasType [] [] doubleFree τ) : False := by
  obtain ⟨_, _, _, e, -⟩ := adequacy_closed d
  simp [run_doubleFree] at e

/-- `useAfterFree` にも、どの型も付かない。 -/
theorem useAfterFree_untypable {τ : Ty} (d : HasType [] [] useAfterFree τ) : False := by
  obtain ⟨_, _, _, e, -⟩ := adequacy_closed d
  simp [run_useAfterFree] at e

end SankhataTheory.Examples
