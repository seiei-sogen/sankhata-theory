/-!
# ヒープの断片

ヒープの断片は、アドレスから領域の中身への部分写像である。
領域の中身の型 `α` を引数にとるので、ここの定義と補題は、対象言語にも機械の値の形にも依存しない。
-/

namespace SankhataTheory

/-- ヒープ上の領域のアドレス。 -/
abbrev Addr := Nat

/--
ヒープ、またはその断片。
`h a = some w` は、`h` がアドレス `a` の領域を持ち、その中身が `w` であることを表す。
-/
def Heap (α : Type) : Type := Addr → Option α

namespace Heap

variable {α : Type}

instance : EmptyCollection (Heap α) := ⟨fun _ => none⟩

/-- 断片の合併。交わらない断片に使う。交わるときは左を優先する。 -/
def union (h₁ h₂ : Heap α) : Heap α := fun a => (h₁ a).or (h₂ a)

@[inherit_doc] infixl:65 " ⊎ " => union

/-- アドレス `a` の領域の中身を `w` にする。 -/
def insert (h : Heap α) (a : Addr) (w : α) : Heap α := fun b => if a = b then some w else h b

/-- アドレス `a` の領域を取り除く。 -/
def erase (h : Heap α) (a : Addr) : Heap α := fun b => if a = b then none else h b

/-- 領域を一つだけ持つ断片。 -/
def single (a : Addr) (w : α) : Heap α := insert ∅ a w

/-- 二つの断片が交わらない。同じアドレスの領域を両方が持つことはない。 -/
def Disjoint (h₁ h₂ : Heap α) : Prop := ∀ a, h₁ a = none ∨ h₂ a = none

/-- `h` は、`n` 以上のアドレスの領域を持たない。 -/
def Fresh (h : Heap α) (n : Addr) : Prop := ∀ a, n ≤ a → h a = none

@[ext] theorem ext {h₁ h₂ : Heap α} (H : ∀ a, h₁ a = h₂ a) : h₁ = h₂ := funext H

@[simp] theorem empty_apply (a : Addr) : (∅ : Heap α) a = none := rfl

@[simp] theorem union_apply (h₁ h₂ : Heap α) (a : Addr) : (h₁ ⊎ h₂) a = (h₁ a).or (h₂ a) := rfl

@[simp] theorem insert_apply (h : Heap α) (a b : Addr) (w : α) :
    h.insert a w b = if a = b then some w else h b := rfl

@[simp] theorem erase_apply (h : Heap α) (a b : Addr) :
    h.erase a b = if a = b then none else h b := rfl

@[simp] theorem single_apply (a b : Addr) (w : α) :
    single a w b = if a = b then some w else none := rfl

theorem Disjoint.symm {h₁ h₂ : Heap α} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ :=
  fun a => (hd a).symm

/-- 交わらない二つの断片が、同じアドレスに領域を持つことはない。 -/
theorem Disjoint.absurd {h₁ h₂ : Heap α} (hd : h₁.Disjoint h₂) {a : Addr} {w₁ w₂ : α}
    (e₁ : h₁ a = some w₁) (e₂ : h₂ a = some w₂) : False := by
  rcases hd a with e | e <;> simp_all

@[simp] theorem disjoint_empty_left (h : Heap α) : Disjoint ∅ h := fun _ => .inl rfl

@[simp] theorem disjoint_union_left {h₁ h₂ f : Heap α} :
    (h₁ ⊎ h₂).Disjoint f ↔ h₁.Disjoint f ∧ h₂.Disjoint f := by
  simp only [Disjoint, union_apply, Option.or_eq_none_iff]
  constructor
  · exact fun H => ⟨fun a => (H a).imp_left (·.1), fun a => (H a).imp_left (·.2)⟩
  · exact fun ⟨H₁, H₂⟩ a => (H₁ a).elim (fun e₁ => (H₂ a).imp_left (⟨e₁, ·⟩)) .inr

@[simp] theorem disjoint_union_right {h f₁ f₂ : Heap α} :
    h.Disjoint (f₁ ⊎ f₂) ↔ h.Disjoint f₁ ∧ h.Disjoint f₂ :=
  ⟨fun H => have H := disjoint_union_left.1 H.symm; ⟨H.1.symm, H.2.symm⟩,
    fun H => (disjoint_union_left.2 ⟨H.1.symm, H.2.symm⟩).symm⟩

@[simp] theorem disjoint_single_left {a : Addr} {w : α} {h : Heap α} :
    (single a w).Disjoint h ↔ h a = none := by
  constructor
  · exact fun H => by simpa using H a
  · intro H b
    by_cases hb : a = b
    · exact .inr (hb ▸ H)
    · exact .inl (by simp [hb])

@[simp] theorem empty_union (h : Heap α) : ∅ ⊎ h = h := by ext a; simp

@[simp] theorem union_empty (h : Heap α) : h ⊎ ∅ = h := by ext a; simp

theorem union_assoc (h₁ h₂ h₃ : Heap α) : h₁ ⊎ h₂ ⊎ h₃ = h₁ ⊎ (h₂ ⊎ h₃) := by
  ext a; simp [Option.or_assoc]

theorem union_comm {h₁ h₂ : Heap α} (hd : h₁.Disjoint h₂) : h₁ ⊎ h₂ = h₂ ⊎ h₁ := by
  ext a; rcases hd a with e | e <;> simp [e]

/-- 確保は、領域を一つだけ持つ断片との合併である。 -/
theorem insert_eq_single_union (h : Heap α) (a : Addr) (w : α) :
    h.insert a w = single a w ⊎ h := by
  ext b; by_cases hb : a = b <;> simp [hb]

/-- 解放は、領域を一つだけ持つ断片を取り除く。 -/
theorem erase_single_union {a : Addr} {w : α} {h : Heap α} (hd : (single a w).Disjoint h) :
    (single a w ⊎ h).erase a = h := by
  ext b; by_cases hb : a = b
  · subst hb; simp [disjoint_single_left.1 hd]
  · simp [hb]

/-- その場での書き換えは、領域を一つだけ持つ断片の中身を取り替える。 -/
theorem insert_single_union (a : Addr) (w w' : α) (h : Heap α) :
    (single a w ⊎ h).insert a w' = single a w' ⊎ h := by
  ext b; by_cases hb : a = b <;> simp [hb]

@[simp] theorem fresh_empty (n : Addr) : (∅ : Heap α).Fresh n := fun _ _ => rfl

@[simp] theorem fresh_union {h₁ h₂ : Heap α} {n : Addr} :
    (h₁ ⊎ h₂).Fresh n ↔ h₁.Fresh n ∧ h₂.Fresh n := by
  simp only [Fresh, union_apply, Option.or_eq_none_iff]
  exact ⟨fun H => ⟨fun a ha => (H a ha).1, fun a ha => (H a ha).2⟩,
    fun H a ha => ⟨H.1 a ha, H.2 a ha⟩⟩

@[simp] theorem fresh_single {a n : Addr} {w : α} : (single a w).Fresh n ↔ a < n := by
  constructor
  · intro H
    refine Nat.lt_of_not_le fun hle => ?_
    simpa using H a hle
  · intro hlt b hb
    have hab : a ≠ b := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hb)
    simp [hab]

theorem Fresh.mono {h : Heap α} {n m : Addr} (H : h.Fresh n) (hnm : n ≤ m) : h.Fresh m :=
  fun a ha => H a (Nat.le_trans hnm ha)

/-- `n` 以上のアドレスを使わない断片の領域は、どれも `n` より前にある。 -/
theorem Fresh.lt {h : Heap α} {n a : Addr} {w : α} (H : h.Fresh n) (e : h a = some w) : a < n :=
  Nat.lt_of_not_le fun ha => by simp [H a ha] at e

/-- 断片 `h₁` は `h₂` の一部である。`h₁` の領域はどれも、同じ中身で `h₂` にある。 -/
instance : HasSubset (Heap α) := ⟨fun h₁ h₂ => ∀ a w, h₁ a = some w → h₂ a = some w⟩

theorem subset_refl (h : Heap α) : h ⊆ h := fun _ _ => id

theorem subset_union_left (h₁ h₂ : Heap α) : h₁ ⊆ h₁ ⊎ h₂ := fun _ _ e => by simp [e]

theorem subset_union_right {h₁ h₂ : Heap α} (hd : h₁.Disjoint h₂) : h₂ ⊆ h₁ ⊎ h₂ :=
  fun a _ e => by rcases hd a with e₁ | e₁ <;> simp_all

theorem union_subset {h₁ h₂ H : Heap α} (hd : h₁.Disjoint h₂) :
    h₁ ⊎ h₂ ⊆ H ↔ h₁ ⊆ H ∧ h₂ ⊆ H := by
  constructor
  · intro hs
    refine ⟨fun a w e => hs a w (by simp [e]), fun a w e => hs a w ?_⟩
    rcases hd a with e₁ | e₁ <;> simp_all
  · intro hs a w e
    rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
    · exact hs.1 a w e
    · exact hs.2 a w e

@[simp] theorem single_subset {a : Addr} {w : α} {h : Heap α} : single a w ⊆ h ↔ h a = some w := by
  constructor
  · exact fun hs => hs a w (by simp)
  · intro e b w' e'
    by_cases hb : a = b
    · subst hb; simp_all
    · simp [hb] at e'

end Heap

end SankhataTheory
