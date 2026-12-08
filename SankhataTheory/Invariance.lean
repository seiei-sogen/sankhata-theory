import SankhataTheory.Rep

/-!
# アドレスの付け替え

機械の計算 `m : Val → M Val` の、アドレスの付け替えについての不変性 `AddrInvariant` を定義する。
付け替えは、二つのメモリのアドレスの間の部分全単射 `β` である。
次に確保するアドレスは両側で別でよく、`β` が結ばない領域には何も課さない。
機械は解放したアドレスを再利用しないので、`β` は計算が進むにつれて広がるだけでよい。
`AddrInvariant` は機械の値とメモリだけで述べ、純粋な値も表現関係も使わない。

機械の基本操作と逐次合成は不変性を保つ。どの項の実行も不変である (`run_invariant`)。
一つの純粋な値の二つの表現は付け替えで移り合い (`R_iso`)、表現関係は付け替えで保たれる (`R_transport`)。
-/

namespace SankhataTheory

/-- アドレスの付け替え。`β a b` は、一方のメモリのアドレス `a` が他方のメモリのアドレス `b` に当たることを表す。 -/
abbrev Ren := Addr → Addr → Prop

/-- 付け替え `β'` は `β` を広げたものである。 -/
def Ren.Le (β β' : Ren) : Prop := ∀ ⦃a b⦄, β a b → β' a b

theorem Ren.Le.refl (β : Ren) : β.Le β := fun _ _ => id

theorem Ren.Le.trans {β β' β'' : Ren} (h : β.Le β') (h' : β'.Le β'') : β.Le β'' :=
  fun _ _ e => h' (h e)

/-- 付け替え `β` は部分全単射である。一つのアドレスに当たるアドレスは、どちらの向きにも高々一つである。 -/
structure Ren.Bij (β : Ren) : Prop where
  func : ∀ {a b b'}, β a b → β a b' → b = b'
  inj : ∀ {a a' b}, β a b → β a' b → a = a'

/-- 定義域も値域も交わらない二つの部分全単射の合併は、部分全単射である。 -/
theorem Ren.Bij.or {β₁ β₂ : Ren} (h₁ : β₁.Bij) (h₂ : β₂.Bij)
    (hdom : ∀ {a b b'}, β₁ a b → β₂ a b' → False) (hran : ∀ {a a' b}, β₁ a b → β₂ a' b → False) :
    Ren.Bij fun a b => β₁ a b ∨ β₂ a b where
  func := by
    rintro a b b' (h | h) (h' | h')
    · exact h₁.func h h'
    · exact (hdom h h').elim
    · exact (hdom h' h).elim
    · exact h₂.func h h'
  inj := by
    rintro a a' b (h | h) (h' | h')
    · exact h₁.inj h h'
    · exact (hran h h').elim
    · exact (hran h' h).elim
    · exact h₂.inj h h'

/-- アドレスを一つずつ結ぶ付け替えは、部分全単射である。 -/
theorem Ren.Bij.single (p q : Addr) : Ren.Bij fun a b => a = p ∧ b = q where
  func h h' := h.2.trans h'.2.symm
  inj h h' := h.1.trans h'.1.symm

/-- 機械の値 `w₁` と `w₂` は、アドレスを `β` で付け替えると移り合う。機械整数は等しい。 -/
inductive Val.Rel (β : Ren) : Val → Val → Prop where
  | int : Val.Rel β (.int n) (.int n)
  | pair : Val.Rel β w₁ w₁' → Val.Rel β w₂ w₂' → Val.Rel β (.pair w₁ w₂) (.pair w₁' w₂')
  | inl : Val.Rel β w w' → Val.Rel β (.inl w) (.inl w')
  | inr : Val.Rel β w w' → Val.Rel β (.inr w) (.inr w')
  | addr : β a b → Val.Rel β (.addr a) (.addr b)

theorem Val.Rel.mono {β β' : Ren} {w₁ w₂ : Val} (hw : Val.Rel β w₁ w₂) (hle : β.Le β') :
    Val.Rel β' w₁ w₂ := by
  induction hw with
  | int => exact .int
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | addr h => exact .addr (hle h)

theorem _root_.Option.Rel.mono {α β : Type} {r s : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (h : Option.Rel r o₁ o₂) (hrs : ∀ {a b}, r a b → s a b) : Option.Rel s o₁ o₂ := by
  cases h with
  | some h => exact .some (hrs h)
  | none => exact .none

/-- 機械の値の並び `ρ₁` と `ρ₂` は、長さが等しく、成分ごとに `β` で移り合う。 -/
def Val.Rels (β : Ren) : List Val → List Val → Prop
  | [], [] => True
  | w₁ :: ρ₁, w₂ :: ρ₂ => Val.Rel β w₁ w₂ ∧ Val.Rels β ρ₁ ρ₂
  | _, _ => False

theorem Val.Rels.mono {β β' : Ren} (hle : β.Le β') :
    ∀ {ρ₁ ρ₂ : List Val}, Val.Rels β ρ₁ ρ₂ → Val.Rels β' ρ₁ ρ₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hw, hρ⟩ => ⟨hw.mono hle, Val.Rels.mono hle hρ⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h

theorem Val.Rels.getElem? {β : Ren} :
    ∀ {ρ₁ ρ₂ : List Val} (i : Nat), Val.Rels β ρ₁ ρ₂ → Option.Rel (Val.Rel β) ρ₁[i]? ρ₂[i]?
  | [], [], _, _ => .none
  | _ :: _, _ :: _, 0, ⟨hw, _⟩ => .some hw
  | _ :: _, _ :: _, i + 1, ⟨_, hρ⟩ => by simpa using Val.Rels.getElem? i hρ
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h

/--
二つのメモリは、`β` で付け替えると対応する。
`β` は部分全単射で、どちらの側でも、次に確保するアドレスより前のアドレスだけを結ぶ。
結ばれた二つのアドレスには、ともに領域がないか、ともにあって中身が `β` で移り合う。
`β` が結ばないアドレスの領域にも、次に確保するアドレスの値にも、何も課さない。
-/
structure Mem.Rel (β : Ren) (σ₁ σ₂ : Mem) : Prop where
  bij : β.Bij
  lt : ∀ {a b}, β a b → a < σ₁.next ∧ b < σ₂.next
  heap : ∀ {a b}, β a b → Option.Rel (Val.Rel β) (σ₁.heap a) (σ₂.heap b)

/-- 結ばれた二つのアドレスの領域だけを、対応するものに取り替えても、メモリは対応する。 -/
theorem Mem.Rel.update {β : Ren} {σ₁ σ₂ : Mem} {a₁ a₂ : Addr} {H₁ H₂ : Heap Val}
    (hσ : Mem.Rel β σ₁ σ₂) (hβ : β a₁ a₂) (e₁ : ∀ a, a ≠ a₁ → H₁ a = σ₁.heap a)
    (e₂ : ∀ b, b ≠ a₂ → H₂ b = σ₂.heap b) (h : Option.Rel (Val.Rel β) (H₁ a₁) (H₂ a₂)) :
    Mem.Rel β ⟨H₁, σ₁.next⟩ ⟨H₂, σ₂.next⟩ where
  bij := hσ.bij
  lt := hσ.lt
  heap {a b} hab := by
    by_cases ha : a = a₁
    · subst ha; cases hσ.bij.func hβ hab; exact h
    · have hb : b ≠ a₂ := fun hb => ha (hσ.bij.inj hab (hb ▸ hβ))
      show Option.Rel _ (H₁ a) (H₂ b)
      rw [e₁ a ha, e₂ b hb]; exact hσ.heap hab

/--
計算の結果の対応。どちらもエラーで止まるか、どちらも停止する。
停止したときは、`β` を広げた付け替え `β'` で、結果が `A β'` で対応し、メモリが `S β'` で対応する。
-/
def M.ResRel {α : Type} (S : Ren → Mem → Mem → Prop) (A : Ren → α → α → Prop) (β : Ren) :
    Except Err (α × Mem) → Except Err (α × Mem) → Prop
  | .ok (a₁, σ₁), .ok (a₂, σ₂) => ∃ β', β.Le β' ∧ A β' a₁ a₂ ∧ S β' σ₁ σ₂
  | .error _, .error _ => True
  | _, _ => False

/-- 対応する二つの結果は、どちらもエラーか、どちらも停止して対応するかのどちらかである。 -/
@[elab_as_elim]
theorem M.ResRel.elim {α : Type} {S : Ren → Mem → Mem → Prop} {A : Ren → α → α → Prop} {β : Ren}
    {C : Except Err (α × Mem) → Except Err (α × Mem) → Prop} {r₁ r₂ : Except Err (α × Mem)}
    (h : M.ResRel S A β r₁ r₂) (error : ∀ e₁ e₂, C (.error e₁) (.error e₂))
    (ok : ∀ β' a₁ σ₁ a₂ σ₂, β.Le β' → A β' a₁ a₂ → S β' σ₁ σ₂ → C (.ok (a₁, σ₁)) (.ok (a₂, σ₂))) :
    C r₁ r₂ :=
  match r₁, r₂, h with
  | .error _, .error _, _ => error _ _
  | .ok _, .ok _, ⟨β', hle, ha, hσ⟩ => ok β' _ _ _ _ hle ha hσ
  | .ok _, .error _, h | .error _, .ok _, h => False.elim h

/-- 二つの計算は、`β` で対応するメモリから始めると、対応する結果を返す。 -/
def M.Rel {α : Type} (A : Ren → α → α → Prop) (β : Ren) (m₁ m₂ : M α) : Prop :=
  ∀ σ₁ σ₂, Mem.Rel β σ₁ σ₂ → M.ResRel Mem.Rel A β (m₁ σ₁) (m₂ σ₂)

/--
機械の計算 `m` は、アドレスの付け替えについて不変である。
`β` で移り合う入力と `β` で対応するメモリから始めると、どちらもエラーで止まるか、
`β` を広げた付け替えで、移り合う結果と対応するメモリを残して停止する。
-/
def AddrInvariant (m : Val → M Val) : Prop :=
  ∀ β w₁ w₂, Val.Rel β w₁ w₂ → M.Rel Val.Rel β (m w₁) (m w₂)

namespace M.Rel

variable {α γ : Type} {A : Ren → α → α → Prop} {β : Ren}

/-- 値を返すだけの計算は不変である。 -/
theorem pure {a₁ a₂ : α} (h : A β a₁ a₂) : M.Rel A β (Pure.pure a₁) (Pure.pure a₂) :=
  fun _ _ hσ => ⟨β, .refl β, h, hσ⟩

theorem fail {e₁ e₂ : Err} : M.Rel A β (M.fail e₁) (M.fail e₂) := fun _ _ _ => trivial

/-- 不変性は逐次合成で閉じている。続きの計算は、広げた付け替えのもとで不変であればよい。 -/
theorem bind {B : Ren → γ → γ → Prop} {m₁ m₂ : M α} {k₁ k₂ : α → M γ} (hm : M.Rel A β m₁ m₂)
    (hk : ∀ β', β.Le β' → ∀ a₁ a₂, A β' a₁ a₂ → M.Rel B β' (k₁ a₁) (k₂ a₂)) :
    M.Rel B β (m₁ >>= k₁) (m₂ >>= k₂) := fun σ₁ σ₂ hσ => by
  simp only [M.bind_apply]
  refine (hm σ₁ σ₂ hσ).elim (fun _ _ => trivial) fun β' a₁ σ₁' a₂ σ₂' hle ha hσ' => ?_
  show M.ResRel Mem.Rel B β (k₁ a₁ σ₁') (k₂ a₂ σ₂')
  exact (hk β' hle a₁ a₂ ha σ₁' σ₂' hσ').elim (fun _ _ => trivial)
    fun β'' _ _ _ _ hle' hb hτ => ⟨β'', hle.trans hle', hb, hτ⟩

/-- 確保は不変である。確保した二つのアドレスは、広げた付け替えで結ばれる。 -/
theorem alloc {w₁ w₂ : Val} (hw : Val.Rel β w₁ w₂) :
    M.Rel (fun β a b => β a b) β (M.alloc w₁) (M.alloc w₂) := by
  intro σ₁ σ₂ hσ
  have hle : β.Le fun a b => β a b ∨ a = σ₁.next ∧ b = σ₂.next := fun _ _ => .inl
  refine ⟨_, hle, .inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact hσ.bij.or (.single _ _) (fun h ⟨e, _⟩ => Nat.lt_irrefl _ (e ▸ (hσ.lt h).1))
      (fun h ⟨_, e⟩ => Nat.lt_irrefl _ (e ▸ (hσ.lt h).2))
  · rintro a b (h | ⟨rfl, rfl⟩)
    · exact ⟨Nat.lt_succ_of_lt (hσ.lt h).1, Nat.lt_succ_of_lt (hσ.lt h).2⟩
    · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  · rintro a b (h | ⟨rfl, rfl⟩)
    · have ⟨ha, hb⟩ := hσ.lt h
      simp only [Heap.insert_apply, Nat.ne_of_gt ha, Nat.ne_of_gt hb, ↓reduceIte]
      exact (hσ.heap h).mono (·.mono hle)
    · simp only [Heap.insert_apply, ↓reduceIte]
      exact .some (hw.mono hle)

/-- 解放は不変である。結ばれた二つのアドレスを解放する。 -/
theorem free {a₁ a₂ : Addr} (hβ : β a₁ a₂) : M.Rel Val.Rel β (M.free a₁) (M.free a₂) := by
  intro σ₁ σ₂ hσ
  have h := hσ.heap hβ
  simp only [M.free]
  generalize σ₁.heap a₁ = o₁, σ₂.heap a₂ = o₂ at h ⊢
  cases h with
  | none => trivial
  | some hc =>
    refine ⟨β, .refl β, hc, hσ.update hβ (fun a ha => ?_) (fun b hb => ?_) ?_⟩ <;>
      simp [Heap.erase_apply, Ne.symm, *]

/-- その場での書き換えは不変である。結ばれた二つのアドレスの中身を、移り合う値に書き換える。 -/
theorem swap {a₁ a₂ : Addr} {w₁ w₂ : Val} (hβ : β a₁ a₂) (hw : Val.Rel β w₁ w₂) :
    M.Rel Val.Rel β (M.swap a₁ w₁) (M.swap a₂ w₂) := by
  intro σ₁ σ₂ hσ
  have h := hσ.heap hβ
  simp only [M.swap]
  generalize σ₁.heap a₁ = o₁, σ₂.heap a₂ = o₂ at h ⊢
  cases h with
  | none => trivial
  | some hc =>
    refine ⟨β, .refl β, hc, hσ.update hβ (fun a ha => ?_) (fun b hb => ?_) ?_⟩ <;>
      simp [Heap.insert_apply, Ne.symm, *]

end M.Rel

/-- 不変な計算の逐次合成は不変である。 -/
theorem AddrInvariant.bind {m k : Val → M Val} (hm : AddrInvariant m) (hk : AddrInvariant k) :
    AddrInvariant fun w => m w >>= k :=
  fun β _ _ hw => .bind (hm β _ _ hw) fun β' _ _ _ hr => hk β' _ _ hr

/-- 機械の実行は、付け替えで移り合う環境から、不変な計算になる。項に型が付く必要はない。 -/
theorem run_rel (e : Tm) :
    ∀ {β : Ren} {ρ₁ ρ₂ : List Val}, Val.Rels β ρ₁ ρ₂ → M.Rel Val.Rel β (run e ρ₁) (run e ρ₂) := by
  induction e with
  | var i =>
    intro β ρ₁ ρ₂ hρ
    have h := hρ.getElem? i
    simp only [run]
    generalize ρ₁[i]? = o₁, ρ₂[i]? = o₂ at h ⊢
    cases h with
    | none => exact .fail
    | some h => exact .pure h
  | lit => exact fun _ => .pure .int
  | binop op e₁ e₂ ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    refine .bind (ih₁ hρ) fun β' hle _ _ hw₁ => .bind (ih₂ (hρ.mono hle)) fun _ _ _ _ hw₂ => ?_
    cases hw₁ <;> cases hw₂
    case int.int => exact .pure .int
    all_goals exact .fail
  | pair e₁ e₂ ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    exact .bind (ih₁ hρ) fun β' hle _ _ hw₁ => .bind (ih₂ (hρ.mono hle)) fun _ hle' _ _ hw₂ =>
      .pure (.pair (hw₁.mono hle') hw₂)
  | letPair e₁ e₂ ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    refine .bind (ih₁ hρ) fun β' hle _ _ hw => ?_
    cases hw
    case pair hw₁ hw₂ => exact ih₂ ⟨hw₂, hw₁, hρ.mono hle⟩
    all_goals exact .fail
  | inl e ih =>
    intro β ρ₁ ρ₂ hρ
    exact .bind (ih hρ) fun _ _ _ _ hw => .pure (.inl hw)
  | inr e ih =>
    intro β ρ₁ ρ₂ hρ
    exact .bind (ih hρ) fun _ _ _ _ hw => .pure (.inr hw)
  | case e e₁ e₂ ih ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    refine .bind (ih hρ) fun β' hle _ _ hw => ?_
    cases hw
    case inl hw => exact ih₁ ⟨hw, hρ.mono hle⟩
    case inr hw => exact ih₂ ⟨hw, hρ.mono hle⟩
    all_goals exact .fail
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    exact .bind (ih₁ hρ) fun β' hle _ _ hw => ih₂ ⟨hw, hρ.mono hle⟩
  | alloc e ih =>
    intro β ρ₁ ρ₂ hρ
    exact .bind (ih hρ) fun _ _ _ _ hw => .bind (.alloc hw) fun _ _ _ _ ha => .pure (.addr ha)
  | free e ih =>
    intro β ρ₁ ρ₂ hρ
    refine .bind (ih hρ) fun _ _ _ _ hw => ?_
    cases hw
    case addr h => exact .free h
    all_goals exact .fail
  | replace e₁ e₂ ih₁ ih₂ =>
    intro β ρ₁ ρ₂ hρ
    refine .bind (ih₁ hρ) fun β' hle _ _ hw₁ => .bind (ih₂ (hρ.mono hle)) fun _ hle' _ _ hw₂ => ?_
    cases hw₁
    case addr h =>
      exact .bind (.swap (hle' h) hw₂) fun _ hle'' _ _ ho =>
        .pure (.pair (.addr (hle'' (hle' h))) ho)
    all_goals exact .fail

/-- どの項の実行も、変数一つの環境の関数として不変である。 -/
theorem run_invariant (e : Tm) : AddrInvariant fun w => run e [w] :=
  fun _ _ _ hw => run_rel e ⟨hw, trivial⟩

/-- 交わらない断片を単射な付け替えで移した像は、交わらない。 -/
theorem Heap.Disjoint.image {β : Ren} (hb : β.Bij) {j₁ j₂ l₁ l₂ : Heap Val} (hd : j₁.Disjoint j₂)
    (im₁ : ∀ b d, l₁ b = some d → ∃ a c, β a b ∧ j₁ a = some c)
    (im₂ : ∀ b d, l₂ b = some d → ∃ a c, β a b ∧ j₂ a = some c) : l₁.Disjoint l₂ := by
  intro b
  cases e₁ : l₁ b with
  | none => exact .inl rfl
  | some d₁ =>
    cases e₂ : l₂ b with
    | none => exact .inr rfl
    | some d₂ =>
      obtain ⟨a, _, h, ea⟩ := im₁ b d₁ e₁
      obtain ⟨_, _, h', ea'⟩ := im₂ b d₂ e₂
      cases hb.inj h h'
      exact (hd.absurd ea ea').elim

/--
一つの純粋な値の二つの表現は、付け替えで移り合う。
付け替え `β` は部分全単射で、結ぶアドレスにはどちらの断片にも領域があり、その中身は `β` で移り合う。
-/
theorem R_iso {τ : Ty} {v : ⟦τ⟧} {w₁ w₂ : Val} {h₁ h₂ : Heap Val}
    (hR₁ : R τ v w₁ h₁) (hR₂ : R τ v w₂ h₂) :
    ∃ β : Ren, β.Bij ∧ Val.Rel β w₁ w₂ ∧
      ∀ {a b}, β a b → ∃ c₁ c₂, h₁ a = some c₁ ∧ h₂ b = some c₂ ∧ Val.Rel β c₁ c₂ := by
  induction τ generalizing w₁ w₂ h₁ h₂ with
  | u64 =>
    obtain ⟨rfl, -⟩ := hR₁
    obtain ⟨rfl, -⟩ := hR₂
    exact ⟨fun _ _ => False, ⟨False.elim, False.elim⟩, .int, False.elim⟩
  | prod a b iha ihb =>
    obtain ⟨x₁, x₂, rfl, k₁, k₂, hk, rfl, hRa, hRb⟩ := hR₁
    obtain ⟨y₁, y₂, rfl, l₁, l₂, hl, rfl, hRa', hRb'⟩ := hR₂
    obtain ⟨β₁, hb₁, hw₁, hc₁⟩ := iha hRa hRa'
    obtain ⟨β₂, hb₂, hw₂, hc₂⟩ := ihb hRb hRb'
    have le₁ : β₁.Le fun a b => β₁ a b ∨ β₂ a b := fun _ _ => .inl
    have le₂ : β₂.Le fun a b => β₁ a b ∨ β₂ a b := fun _ _ => .inr
    refine ⟨_, hb₁.or hb₂ ?_ ?_, .pair (hw₁.mono le₁) (hw₂.mono le₂), ?_⟩
    · intro a _ _ h h'
      obtain ⟨_, _, e, -⟩ := hc₁ h
      obtain ⟨_, _, e', -⟩ := hc₂ h'
      exact hk.absurd e e'
    · intro _ _ b h h'
      obtain ⟨_, _, -, e, -⟩ := hc₁ h
      obtain ⟨_, _, -, e', -⟩ := hc₂ h'
      exact hl.absurd e e'
    · rintro a b (h | h)
      · obtain ⟨c₁, c₂, e₁, e₂, hc⟩ := hc₁ h
        exact ⟨c₁, c₂, Heap.subset_union_left _ _ _ _ e₁, Heap.subset_union_left _ _ _ _ e₂,
          hc.mono le₁⟩
      · obtain ⟨c₁, c₂, e₁, e₂, hc⟩ := hc₂ h
        exact ⟨c₁, c₂, Heap.subset_union_right hk _ _ e₁, Heap.subset_union_right hl _ _ e₂,
          hc.mono le₂⟩
  | sum a b iha ihb =>
    cases v with
    | inl x =>
      obtain ⟨_, rfl, hR₁⟩ := hR₁
      obtain ⟨_, rfl, hR₂⟩ := hR₂
      obtain ⟨β, hb, hw, hc⟩ := iha hR₁ hR₂
      exact ⟨β, hb, .inl hw, hc⟩
    | inr y =>
      obtain ⟨_, rfl, hR₁⟩ := hR₁
      obtain ⟨_, rfl, hR₂⟩ := hR₂
      obtain ⟨β, hb, hw, hc⟩ := ihb hR₁ hR₂
      exact ⟨β, hb, .inr hw, hc⟩
  | own a ih =>
    obtain ⟨p, c, rfl, _, k, hk, rfl, rfl, hR₁⟩ := hR₁
    obtain ⟨q, d, rfl, _, l, hl, rfl, rfl, hR₂⟩ := hR₂
    obtain ⟨β, hb, hw, hc⟩ := ih hR₁ hR₂
    have le : β.Le fun a b => (a = p ∧ b = q) ∨ β a b := fun _ _ => .inr
    refine ⟨_, (Ren.Bij.single p q).or hb ?_ ?_, .addr (.inl ⟨rfl, rfl⟩), ?_⟩
    · rintro _ _ _ ⟨rfl, -⟩ h
      obtain ⟨_, _, e, -⟩ := hc h
      exact hk.absurd (w₁ := c) (by simp) e
    · rintro _ _ _ ⟨-, rfl⟩ h
      obtain ⟨_, _, -, e, -⟩ := hc h
      exact hl.absurd (w₁ := d) (by simp) e
    · rintro a b (⟨rfl, rfl⟩ | h)
      · exact ⟨c, d, by simp, by simp, hw.mono le⟩
      · obtain ⟨c₁, c₂, e₁, e₂, hc⟩ := hc h
        exact ⟨c₁, c₂, Heap.subset_union_right hk _ _ e₁, Heap.subset_union_right hl _ _ e₂,
          hc.mono le⟩

/--
表現関係は付け替えで保たれる。
`w₁` がメモリ `σ₁` の部分 `k₁` を所有して `y` を表し、`w₂` が `w₁` を `β` で付け替えたものなら、
`w₂` も `σ₂` の部分 `k₂` を所有して `y` を表す。`k₂` の領域は、`k₁` の領域を `β` で移したものである。
-/
theorem R_transport {τ : Ty} {β : Ren} {σ₁ σ₂ : Mem} (hσ : Mem.Rel β σ₁ σ₂) :
    ∀ {y : ⟦τ⟧} {w₁ w₂ : Val} {k₁ : Heap Val}, R τ y w₁ k₁ → k₁ ⊆ σ₁.heap → Val.Rel β w₁ w₂ →
      ∃ k₂, R τ y w₂ k₂ ∧ k₂ ⊆ σ₂.heap ∧ ∀ b d, k₂ b = some d → ∃ a c, β a b ∧ k₁ a = some c := by
  induction τ with
  | u64 =>
    rintro y w₁ w₂ k₁ ⟨rfl, rfl⟩ - hw
    cases hw
    exact ⟨∅, ⟨rfl, rfl⟩, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩
  | prod a b iha ihb =>
    rintro y w₁ w₂ _ ⟨x₁, x₂, rfl, k₁, k₁', hk, rfl, hRa, hRb⟩ hs hw
    rw [Heap.union_subset hk] at hs
    cases hw with
    | pair hw₁ hw₂ =>
      obtain ⟨l₁, hRa', hs₁, im₁⟩ := iha hRa hs.1 hw₁
      obtain ⟨l₂, hRb', hs₂, im₂⟩ := ihb hRb hs.2 hw₂
      have hl := Heap.Disjoint.image hσ.bij hk im₁ im₂
      refine ⟨l₁ ⊎ l₂, ⟨_, _, rfl, l₁, l₂, hl, rfl, hRa', hRb'⟩,
        (Heap.union_subset hl).2 ⟨hs₁, hs₂⟩, fun b d e => ?_⟩
      rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
      · obtain ⟨a, c, h, ea⟩ := im₁ b d e
        exact ⟨a, c, h, Heap.subset_union_left _ _ _ _ ea⟩
      · obtain ⟨a, c, h, ea⟩ := im₂ b d e
        exact ⟨a, c, h, Heap.subset_union_right hk _ _ ea⟩
  | sum a b iha ihb =>
    intro y w₁ w₂ k₁ hR hs hw
    cases y with
    | inl x =>
      obtain ⟨_, rfl, hR⟩ := hR
      cases hw with
      | inl hw =>
        obtain ⟨k₂, hR', hs', im⟩ := iha hR hs hw
        exact ⟨k₂, ⟨_, rfl, hR'⟩, hs', im⟩
    | inr x =>
      obtain ⟨_, rfl, hR⟩ := hR
      cases hw with
      | inr hw =>
        obtain ⟨k₂, hR', hs', im⟩ := ihb hR hs hw
        exact ⟨k₂, ⟨_, rfl, hR'⟩, hs', im⟩
  | own a ih =>
    rintro y w₁ w₂ _ ⟨p, c, rfl, _, k, hk, rfl, rfl, hR⟩ hs hw
    rw [Heap.union_subset hk, Heap.single_subset] at hs
    cases hw with
    | @addr _ q hpq =>
      have hopt := hσ.heap hpq
      rw [hs.1] at hopt
      obtain ⟨d, hd, hcd⟩ : ∃ d, σ₂.heap q = some d ∧ Val.Rel β c d := by
        generalize σ₂.heap q = o at hopt
        cases hopt with
        | some h => exact ⟨_, rfl, h⟩
      obtain ⟨l, hR', hl, im⟩ := ih hR hs.2 hcd
      have im₀ : ∀ b d', Heap.single q d b = some d' →
          ∃ a c', β a b ∧ Heap.single p c a = some c' := fun b d' e => by
        by_cases hb : q = b
        · subst hb; exact ⟨p, c, hpq, by simp⟩
        · simp [hb] at e
      have hdl := Heap.Disjoint.image hσ.bij hk im₀ im
      refine ⟨Heap.single q d ⊎ l, ⟨q, d, rfl, _, l, hdl, rfl, rfl, hR'⟩,
        (Heap.union_subset hdl).2 ⟨Heap.single_subset.2 hd, hl⟩, fun b d' e => ?_⟩
      rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
      · obtain ⟨a, c', h, ea⟩ := im₀ b d' e
        exact ⟨a, c', h, Heap.subset_union_left _ _ _ _ ea⟩
      · obtain ⟨a, c', h, ea⟩ := im b d' e
        exact ⟨a, c', h, Heap.subset_union_right hk _ _ ea⟩

end SankhataTheory
