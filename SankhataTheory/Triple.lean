import SankhataTheory.HProp
import SankhataTheory.Machine

/-!
# 機械の計算の仕様

`Triple P m Q` は、分離論理の三つ組である。
フレームを定義に入れてあるので、三つのことを一度に言う。
計算はメモリエラーを起こさずに停止する。
計算は、自分が所有しない断片に触れない。
停止したときに残る断片は、事後条件が述べるものだけである。
-/

namespace SankhataTheory

open HProp

/--
機械の計算 `m` の仕様。
`P` を満たす断片 `h` と、`h` と交わらないどんな断片 `f` に対しても、
`m` は `h ⊎ f` から始めてエラーなく停止する。
停止したときのヒープは `h' ⊎ f` の形で、結果 `a` と `h'` は `Q a h'` を満たす。

`n` は機械が次に確保するアドレスである。
`h ⊎ f` が `n` 以上のアドレスを使っていないことを仮定し、停止したときにも同じことが成り立つと結論する。
-/
def Triple (P : HProp Val) (m : M α) (Q : α → HProp Val) : Prop :=
  ∀ h f n, P h → h.Disjoint f → (h ⊎ f).Fresh n →
    ∃ a h' n', m ⟨h ⊎ f, n⟩ = .ok (a, ⟨h' ⊎ f, n'⟩) ∧ h'.Disjoint f ∧ (h' ⊎ f).Fresh n' ∧ Q a h'

namespace Triple

variable {P P' P₁ P₂ F : HProp Val} {Q Q' : α → HProp Val} {m : M α}

theorem pure {a : α} (hQ : ∀ h, P h → Q a h) : Triple P (Pure.pure a) Q :=
  fun h _ n hP hd hn => ⟨a, h, n, rfl, hd, hn, hQ h hP⟩

theorem bind {k : α → M β} {S : β → HProp Val} (hm : Triple P m Q)
    (hk : ∀ a, Triple (Q a) (k a) S) : Triple P (m >>= k) S := by
  intro h f n hP hd hn
  obtain ⟨a, h₁, n₁, e₁, hd₁, hn₁, hQ⟩ := hm h f n hP hd hn
  obtain ⟨b, h₂, n₂, e₂, hd₂, hn₂, hS⟩ := hk a h₁ f n₁ hQ hd₁ hn₁
  exact ⟨b, h₂, n₂, by rw [M.bind_apply, e₁]; exact e₂, hd₂, hn₂, hS⟩

/-- 事前条件を強め、事後条件を弱める。 -/
theorem conseq (hP : ∀ h, P' h → P h) (hm : Triple P m Q) (hQ : ∀ a h, Q a h → Q' a h) :
    Triple P' m Q' := by
  intro h f n hP' hd hn
  obtain ⟨a, h', n', e, hd', hn', hQa⟩ := hm h f n (hP h hP') hd hn
  exact ⟨a, h', n', e, hd', hn', hQ a h' hQa⟩

/-- 事前条件を満たす断片があると仮定してよい。 -/
theorem pre (H : ∀ h, P h → Triple P m Q) : Triple P m Q :=
  fun h f n hP => H h hP h f n hP

theorem ex {P : ι → HProp Val} (H : ∀ x, Triple (P x) m Q) : Triple (HProp.ex P) m Q :=
  fun h f n ⟨x, hP⟩ => H x h f n hP

/-- フレーム規則。計算は、`F` が所有する断片に触れない。 -/
theorem frame (F : HProp Val) (hm : Triple P m Q) : Triple (P ∗ F) m (fun a => Q a ∗ F) := by
  rintro _ f n ⟨h₁, h₂, hd₁₂, rfl, hP, hF⟩ hd hn
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hn
  obtain ⟨a, h₁', n', e, hd', hn', hQ⟩ := hm h₁ (h₂ ⊎ f) n hP (by simp [hd₁₂, hd.1]) hn
  rw [Heap.disjoint_union_right] at hd'
  rw [← Heap.union_assoc] at hn'
  refine ⟨a, h₁' ⊎ h₂, n', ?_, by simp [hd'.2, hd.2], hn', h₁', h₂, hd'.1, rfl, hQ, hF⟩
  rw [Heap.union_assoc, e, Heap.union_assoc]

/-- `m` が `P₁` だけを使い、残りの `F` を続きの計算に渡す。 -/
theorem bind_frame {Q₁ : α → HProp Val} {k : α → M β} {S : β → HProp Val}
    (hP : ∀ h, P h → (P₁ ∗ F) h) (hm : Triple P₁ m Q₁)
    (hk : ∀ a, Triple (Q₁ a ∗ F) (k a) S) : Triple P (m >>= k) S :=
  bind (conseq hP (frame F hm) fun _ _ hQ => hQ) hk

/-- 二つの計算を順に動かす。事前条件を二つに分けて、一つずつ渡す。 -/
theorem bind₂ {Q₁ : α → HProp Val} {m₂ : M β} {Q₂ : β → HProp Val} {k : α → β → M γ}
    {S : γ → HProp Val} (hP : ∀ h, P h → (P₁ ∗ P₂) h) (h₁ : Triple P₁ m Q₁)
    (h₂ : Triple P₂ m₂ Q₂) (hk : ∀ a b, Triple (Q₁ a ∗ Q₂ b) (k a b) S) :
    Triple P (m >>= fun a => m₂ >>= fun b => k a b) S :=
  bind_frame hP h₁ fun a =>
    bind_frame (fun _ hQ => sep_comm (Q₁ a) P₂ ▸ hQ) h₂ fun b =>
      sep_comm (Q₁ a) (Q₂ b) ▸ hk a b

/-- 確保は、新しい領域を一つ作る。 -/
theorem alloc (w : Val) : Triple emp (M.alloc w) (fun a => a ↦ w) := by
  rintro _ f n rfl - hn
  rw [Heap.empty_union] at hn
  refine ⟨n, .single n w, n + 1, ?_, by simpa using hn n (Nat.le_refl n), ?_, rfl⟩
  · simp [M.alloc, Heap.insert_eq_single_union]
  · simpa using hn.mono (Nat.le_succ n)

/-- 解放は、領域を一つ消費して、中身を返す。 -/
theorem free (a : Addr) (w : Val) : Triple (a ↦ w) (M.free a) (fun r => ⌜r = w⌝) := by
  rintro _ f n rfl hd hn
  refine ⟨w, ∅, n, ?_, by simp, by simpa using (Heap.fresh_union.1 hn).2, rfl, rfl⟩
  simp [M.free, Heap.erase_single_union hd]

/-- その場での書き換えは、領域を保ったまま中身を取り替え、古い中身を返す。 -/
theorem swap (a : Addr) (w w' : Val) :
    Triple (a ↦ w) (M.swap a w') (fun r => ⌜r = w⌝ ∗ a ↦ w') := by
  rintro _ f n rfl hd hn
  refine ⟨w, .single a w', n, ?_, by simpa using hd, by simpa using hn, lift_sep.2 ⟨rfl, rfl⟩⟩
  simp [M.swap, Heap.insert_single_union]

end Triple

end SankhataTheory
