import SankhataTheory.Adequacy

/-!
# 機械が決める純粋な意味

表現関係は、機械の値とヒープから純粋な値をただ一つに決める。
どの環境にも表現がある。
この二つと適合性から、同じ判定の二つの導出は同じ純粋な意味を与える。
純粋な意味は、導出によらず、機械の実行が決める。
-/

namespace SankhataTheory

/--
表現関係は精密で、純粋な値について関数的である。
一つのヒープ `H` の部分 `h₁` と `h₂` の上で同じ機械の値 `w` が `v` と `v'` を表すなら、`v = v'` かつ `h₁ = h₂` である。
-/
theorem R_precise {τ : Ty} {v v' : ⟦τ⟧} {w : Val} {h₁ h₂ H : Heap Val}
    (hR₁ : R τ v w h₁) (hR₂ : R τ v' w h₂) (hs₁ : h₁ ⊆ H) (hs₂ : h₂ ⊆ H) : v = v' ∧ h₁ = h₂ := by
  induction τ generalizing w h₁ h₂ with
  | u64 =>
    obtain ⟨rfl, rfl⟩ := hR₁
    obtain ⟨e, rfl⟩ := hR₂
    cases e
    exact ⟨rfl, rfl⟩
  | prod a b iha ihb =>
    obtain ⟨w₁, w₂, rfl, k₁, k₂, hd, rfl, hRa, hRb⟩ := hR₁
    obtain ⟨_, _, e, k₁', k₂', hd', rfl, hRa', hRb'⟩ := hR₂
    cases e
    rw [Heap.union_subset hd] at hs₁
    rw [Heap.union_subset hd'] at hs₂
    obtain ⟨e₁, rfl⟩ := iha hRa hRa' hs₁.1 hs₂.1
    obtain ⟨e₂, rfl⟩ := ihb hRb hRb' hs₁.2 hs₂.2
    exact ⟨Prod.ext e₁ e₂, rfl⟩
  | sum a b iha ihb =>
    cases v <;> cases v' <;> obtain ⟨_, rfl, hR₁⟩ := hR₁ <;> obtain ⟨_, e, hR₂⟩ := hR₂ <;>
      cases e
    · obtain ⟨rfl, rfl⟩ := iha hR₁ hR₂ hs₁ hs₂; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := ihb hR₁ hR₂ hs₁ hs₂; exact ⟨rfl, rfl⟩
  | own a ih =>
    obtain ⟨p, w₁, rfl, _, k, hd, rfl, rfl, hR₁⟩ := hR₁
    obtain ⟨_, w₂, e, _, k', hd', rfl, rfl, hR₂⟩ := hR₂
    cases e
    rw [Heap.union_subset hd, Heap.single_subset] at hs₁
    rw [Heap.union_subset hd', Heap.single_subset] at hs₂
    cases hs₁.1.symm.trans hs₂.1
    obtain ⟨rfl, rfl⟩ := ih hR₁ hR₂ hs₁.2 hs₂.2
    exact ⟨rfl, rfl⟩

/-- 同じ断片の上の同じ機械の値は、ただ一つの純粋な値を表す。 -/
theorem R_functional {τ : Ty} {v v' : ⟦τ⟧} {w : Val} {h : Heap Val}
    (hR₁ : R τ v w h) (hR₂ : R τ v' w h) : v = v' :=
  (R_precise hR₁ hR₂ (Heap.subset_refl h) (Heap.subset_refl h)).1

/--
どの純粋な値にも表現がある。
`n` 以上のアドレスを使わない断片 `g` があれば、表現は `g` と交わらない新しいアドレスに置ける。
-/
theorem R_exists (τ : Ty) (v : ⟦τ⟧) {g : Heap Val} {n : Addr} (hg : g.Fresh n) :
    ∃ w h n', R τ v w h ∧ h.Disjoint g ∧ (h ⊎ g).Fresh n' := by
  induction τ generalizing g n with
  | u64 => exact ⟨.int v, ∅, n, ⟨rfl, rfl⟩, by simp, by simpa using hg⟩
  | prod a b iha ihb =>
    obtain ⟨w₁, h₁, n₁, hR₁, hd₁, hn₁⟩ := iha v.1 hg
    obtain ⟨w₂, h₂, n₂, hR₂, hd₂, hn₂⟩ := ihb v.2 hn₁
    simp only [Heap.disjoint_union_right, Heap.fresh_union] at hd₂ hn₂
    exact ⟨.pair w₁ w₂, h₁ ⊎ h₂, n₂, ⟨w₁, w₂, rfl, h₁, h₂, hd₂.1.symm, rfl, hR₁, hR₂⟩,
      by simp [hd₁, hd₂.2], by simp [hn₂]⟩
  | sum a b iha ihb =>
    cases v with
    | inl x =>
      obtain ⟨w, h, n', hR, hd, hn⟩ := iha x hg
      exact ⟨.inl w, h, n', ⟨w, rfl, hR⟩, hd, hn⟩
    | inr y =>
      obtain ⟨w, h, n', hR, hd, hn⟩ := ihb y hg
      exact ⟨.inr w, h, n', ⟨w, rfl, hR⟩, hd, hn⟩
  | own a ih =>
    obtain ⟨w, h, n', hR, hd, hn⟩ := ih v hg
    simp only [Heap.fresh_union] at hn
    refine ⟨.addr n', .single n' w ⊎ h, n' + 1,
      ⟨n', w, rfl, _, h, by simpa using hn.1 n' (Nat.le_refl n'), rfl, rfl, hR⟩, ?_, ?_⟩
    · simpa [hd] using hn.2 n' (Nat.le_refl n')
    · simp [hn.1.mono (Nat.le_succ n'), hn.2.mono (Nat.le_succ n')]

/--
どの環境にも表現がある。
`n` 以上のアドレスを使わない断片 `g` があれば、表現は `g` と交わらない新しいアドレスに置ける。
-/
theorem REnv_exists {Δ : List Ty} {u : Usage} (hl : u.length = Δ.length) (γ : Env Δ)
    {g : Heap Val} {n : Addr} (hg : g.Fresh n) :
    ∃ ρ h n', REnv Δ u γ ρ h ∧ h.Disjoint g ∧ (h ⊎ g).Fresh n' := by
  induction Δ generalizing u g n with
  | nil =>
    cases u with
    | nil => exact ⟨[], ∅, n, rfl, by simp, by simpa using hg⟩
    | cons => simp at hl
  | cons τ Δ ih =>
    cases u with
    | nil => exact absurd hl (Nat.succ_ne_zero _).symm
    | cons b u =>
      replace hl : u.length = Δ.length := by simpa using hl
      cases b with
      | false =>
        obtain ⟨ρ, h, n', hR, hd, hn⟩ := ih hl γ.2 hg
        exact ⟨.int 0 :: ρ, h, n', ⟨∅, h, by simp, by simp, rfl, hR⟩, hd, hn⟩
      | true =>
        obtain ⟨w, h₁, n₁, hR₁, hd₁, hn₁⟩ := R_exists τ γ.1 hg
        obtain ⟨ρ, h₂, n₂, hR₂, hd₂, hn₂⟩ := ih hl γ.2 hn₁
        simp only [Heap.disjoint_union_right, Heap.fresh_union] at hd₂ hn₂
        exact ⟨w :: ρ, h₁ ⊎ h₂, n₂, ⟨h₁, h₂, hd₂.1.symm, rfl, hR₁, hR₂⟩,
          by simp [hd₁, hd₂.2], by simp [hn₂]⟩

/-- 整合性。同じ判定 (`Δ`、`u`、`e`、`τ` がすべて同じ) の二つの導出は、どの環境でも同じ純粋な意味を与える。 -/
theorem HasType.denote_coherent {Δ : List Ty} {u : Usage} {e : Tm} {τ : Ty}
    (d d' : HasType Δ u e τ) (γ : Env Δ) : d.denote γ = d'.denote γ := by
  obtain ⟨ρ, h, n, hR, hd, hn⟩ := REnv_exists d.length_eq γ (Heap.fresh_empty 0)
  obtain ⟨w, h₁, _, e₁, -, -, hR₁⟩ := adequacy d hR ∅ hd n hn
  obtain ⟨_, h₂, _, e₂, -, -, hR₂⟩ := adequacy d' hR ∅ hd n hn
  rw [e₁] at e₂
  simp only [Except.ok.injEq, Prod.mk.injEq, Mem.mk.injEq, Heap.union_empty] at e₂
  obtain ⟨rfl, rfl, -⟩ := e₂
  exact R_functional hR₁ hR₂

/-- info: 'SankhataTheory.HasType.denote_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HasType.denote_coherent

end SankhataTheory
