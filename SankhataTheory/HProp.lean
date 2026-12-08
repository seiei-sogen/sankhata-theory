import SankhataTheory.Heap

/-!
# ヒープ述語

ヒープの断片についての命題と、分離積 `∗` を定義する。

`∗` は結合的かつ可換で、`emp` を単位元に持つ。
この三つをインスタンスにしてあるので、並べ替えは `ac_rfl` と `sep_ac` が片付ける。
-/

namespace SankhataTheory

/-- ヒープ述語。ヒープの断片についての命題である。 -/
abbrev HProp (α : Type) := Heap α → Prop

namespace HProp

variable {α : Type}

/-- 空の断片だけが満たす。 -/
def emp : HProp α := fun h => h = ∅

/-- 命題 `p` が成り立ち、断片は空である。 -/
def lift (p : Prop) : HProp α := fun h => p ∧ h = ∅

/-- アドレス `a` の領域だけを持ち、その中身が `w` である。 -/
def pts (a : Addr) (w : α) : HProp α := fun h => h = .single a w

/-- 分離積。断片を交わらない二つに分け、`P` と `Q` に一つずつ渡す。 -/
def sep (P Q : HProp α) : HProp α :=
  fun h => ∃ h₁ h₂, h₁.Disjoint h₂ ∧ h = h₁ ⊎ h₂ ∧ P h₁ ∧ Q h₂

/-- ヒープ述語の存在量化。 -/
def ex {ι : Type} (P : ι → HProp α) : HProp α := fun h => ∃ x, P x h

@[inherit_doc] scoped notation "⌜" p "⌝" => HProp.lift p
@[inherit_doc] scoped notation:75 a:76 " ↦ " w:76 => HProp.pts a w
@[inherit_doc] scoped infixr:70 " ∗ " => HProp.sep

theorem sep_comm (P Q : HProp α) : P ∗ Q = Q ∗ P := by
  funext h; apply propext
  constructor <;> rintro ⟨h₁, h₂, hd, rfl, h₁P, h₂Q⟩ <;>
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm hd, h₂Q, h₁P⟩

theorem sep_assoc (P Q S : HProp α) : (P ∗ Q) ∗ S = P ∗ (Q ∗ S) := by
  funext h; apply propext
  constructor
  · rintro ⟨_, h₃, hd, rfl, ⟨h₁, h₂, hd₁₂, rfl, hP, hQ⟩, hS⟩
    rw [Heap.disjoint_union_left] at hd
    exact ⟨h₁, h₂ ⊎ h₃, by simp [hd₁₂, hd.1], Heap.union_assoc .., hP, h₂, h₃, hd.2, rfl, hQ, hS⟩
  · rintro ⟨h₁, _, hd, rfl, hP, h₂, h₃, hd₂₃, rfl, hQ, hS⟩
    rw [Heap.disjoint_union_right] at hd
    exact ⟨h₁ ⊎ h₂, h₃, by simp [hd₂₃, hd.2], (Heap.union_assoc ..).symm, ⟨h₁, h₂, hd.1, rfl, hP, hQ⟩,
      hS⟩

@[simp] theorem emp_sep (P : HProp α) : emp ∗ P = P := by
  funext h; apply propext
  constructor
  · rintro ⟨_, h₂, -, rfl, rfl, hP⟩; simpa using hP
  · exact fun hP => ⟨∅, h, by simp, by simp, rfl, hP⟩

@[simp] theorem sep_emp (P : HProp α) : P ∗ emp = P := by rw [sep_comm, emp_sep]

instance : Std.Associative (sep (α := α)) := ⟨sep_assoc⟩
instance : Std.Commutative (sep (α := α)) := ⟨sep_comm⟩
instance : Std.LawfulIdentity (sep (α := α)) emp where
  left_id := emp_sep
  right_id := sep_emp

/-- `∗` は両側について単調である。 -/
theorem sep_mono {P P' Q Q' : HProp α} (hP : ∀ h, P h → P' h) (hQ : ∀ h, Q h → Q' h)
    (h : Heap α) : (P ∗ Q) h → (P' ∗ Q') h :=
  fun ⟨h₁, h₂, hd, e, h₁P, h₂Q⟩ => ⟨h₁, h₂, hd, e, hP h₁ h₁P, hQ h₂ h₂Q⟩

@[simp] theorem lift_sep {p : Prop} {P : HProp α} {h : Heap α} : (⌜p⌝ ∗ P) h ↔ p ∧ P h := by
  constructor
  · rintro ⟨_, h₂, -, rfl, ⟨hp, rfl⟩, hP⟩; exact ⟨hp, by simpa using hP⟩
  · exact fun ⟨hp, hP⟩ => ⟨∅, h, by simp, by simp, ⟨hp, rfl⟩, hP⟩

theorem ex_sep {ι : Type} (P : ι → HProp α) (Q : HProp α) : ex P ∗ Q = ex fun x => P x ∗ Q := by
  funext h; apply propext
  constructor
  · exact fun ⟨h₁, h₂, hd, e, ⟨x, hP⟩, hQ⟩ => ⟨x, h₁, h₂, hd, e, hP, hQ⟩
  · exact fun ⟨x, h₁, h₂, hd, e, hP, hQ⟩ => ⟨h₁, h₂, hd, e, ⟨x, hP⟩, hQ⟩

/--
`sep_ac H` は、`H : P h` から `Q h` を示す。
`P` と `Q` は、`∗` の結合則、交換則、単位元 `emp` で移り合う述語でなければならない。
-/
scoped macro "sep_ac " H:term : tactic =>
  `(tactic| exact Eq.mp (congrFun (by ac_rfl) _) $H)

end HProp

end SankhataTheory
