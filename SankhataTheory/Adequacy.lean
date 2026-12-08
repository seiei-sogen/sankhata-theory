import SankhataTheory.Rep
import SankhataTheory.Triple

/-!
# 適合性

型の付いた項を機械で動かすと、メモリエラーを起こさずに停止し、結果が純粋な意味の値を表す。
-/

namespace SankhataTheory

open HProp

/--
論理関係の基本補題。適合性を三つ組で述べたものである。
型の付いた項の実行は、環境の断片を消費して、純粋な意味の値を表す結果を作る。
-/
theorem fundamental {Δ : List Ty} {u : Usage} {e : Tm} {τ : Ty} (d : HasType Δ u e τ) :
    ∀ (γ : Env Δ) (ρ : List Val), Triple (REnv Δ u γ ρ) (run e ρ) (R τ (d.denote γ)) := by
  induction d with
  | var x =>
    intro γ ρ
    refine .pre fun h hP => ?_
    obtain ⟨w, hw, -⟩ := REnv_var x hP
    simp only [run, hw]
    refine .pure fun h' hP' => ?_
    obtain ⟨w', hw', hR⟩ := REnv_var x hP'
    cases hw.symm.trans hw'
    exact hR
  | lit hd =>
    intro γ ρ
    exact .pure fun h hP => ⟨rfl, REnv_discard hd hP⟩
  | binop hs _ _ ih₁ ih₂ =>
    intro γ ρ
    refine .bind₂ (REnv_split hs) (ih₁ γ ρ) (ih₂ γ ρ) fun w₁ w₂ => .pre fun h hP => ?_
    obtain ⟨_, _, -, -, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ := hP
    exact .pure fun h hP => by
      obtain ⟨_, _, -, rfl, ⟨-, rfl⟩, ⟨-, rfl⟩⟩ := hP
      exact ⟨rfl, by simp⟩
  | pair hs _ _ ih₁ ih₂ =>
    intro γ ρ
    exact .bind₂ (REnv_split hs) (ih₁ γ ρ) (ih₂ γ ρ) fun w₁ w₂ =>
      .pure fun h hP => ⟨w₁, w₂, rfl, hP⟩
  | letPair hs d₁ _ ih₁ ih₂ =>
    intro γ ρ
    refine .bind_frame (REnv_split hs) (ih₁ γ ρ) fun w => .pre fun h hP => ?_
    obtain ⟨_, _, -, -, ⟨w₁, w₂, rfl, -⟩, -⟩ := hP
    have := ih₂ ((d₁.denote γ).2, (d₁.denote γ).1, γ) (w₂ :: w₁ :: ρ)
    simp only [REnv, ite_true] at this
    rw [R_prod_pair]
    exact .conseq (fun h hP => by sep_ac hP) this fun _ _ hQ => hQ
  | inl _ ih =>
    intro γ ρ
    exact .bind (ih γ ρ) fun w => .pure fun h hR => ⟨w, rfl, hR⟩
  | inr _ ih =>
    intro γ ρ
    exact .bind (ih γ ρ) fun w => .pure fun h hR => ⟨w, rfl, hR⟩
  | case hs d _ _ ih ih₁ ih₂ =>
    intro γ ρ
    refine .bind_frame (REnv_split hs) (ih γ ρ) fun w => .pre fun h hP => ?_
    simp only [HasType.denote]
    obtain ⟨_, _, -, -, hR, -⟩ := hP
    revert hR
    cases d.denote γ with
    | inl x =>
      rintro ⟨w', rfl, -⟩
      have := ih₁ (x, γ) (w' :: ρ)
      simp only [REnv, ite_true] at this
      exact .conseq (sep_mono (fun _ ⟨_, e, hR⟩ => by cases e; exact hR) fun _ hE => hE) this
        fun _ _ hQ => hQ
    | inr y =>
      rintro ⟨w', rfl, -⟩
      have := ih₂ (y, γ) (w' :: ρ)
      simp only [REnv, ite_true] at this
      exact .conseq (sep_mono (fun _ ⟨_, e, hR⟩ => by cases e; exact hR) fun _ hE => hE) this
        fun _ _ hQ => hQ
  | letIn hs d₁ _ ih₁ ih₂ =>
    intro γ ρ
    refine .bind_frame (REnv_split hs) (ih₁ γ ρ) fun w => ?_
    have := ih₂ (d₁.denote γ, γ) (w :: ρ)
    simp only [REnv, ite_true] at this
    exact this
  | alloc _ ih =>
    intro γ ρ
    refine .bind (ih γ ρ) fun w => ?_
    refine .bind_frame (F := R _ _ w) (fun h hR => by sep_ac hR) (.alloc w) fun a => ?_
    exact .pure fun h hP => ⟨a, w, rfl, hP⟩
  | free _ ih =>
    intro γ ρ
    refine .bind (ih γ ρ) fun w => .pre fun h hP => ?_
    obtain ⟨p, _, rfl, -⟩ := hP
    rw [R_own_addr]
    refine .ex fun w' => ?_
    exact .conseq (fun _ hP => hP) (.frame _ (.free p w')) fun r h hQ => by
      obtain ⟨rfl, hR⟩ := lift_sep.1 hQ
      exact hR
  | replace hs _ _ ih₁ ih₂ =>
    intro γ ρ
    refine .bind₂ (REnv_split hs) (ih₁ γ ρ) (ih₂ γ ρ) fun w₁ w₂ => .pre fun h hP => ?_
    obtain ⟨_, _, -, -, ⟨p, _, rfl, -⟩, -⟩ := hP
    rw [R_own_addr, ex_sep]
    refine .ex fun old => ?_
    rw [sep_assoc]
    refine .bind_frame (fun _ hP => hP) (.swap p old w₂) fun r => ?_
    refine .pure fun h hP => ⟨.addr p, r, rfl, ?_⟩
    rw [sep_assoc] at hP
    obtain ⟨rfl, hP⟩ := lift_sep.1 hP
    simp only [HasType.denote]
    rw [R_own_addr, ex_sep]
    exact ⟨w₂, by sep_ac hP⟩

/--
適合性。README の主定理である。

項 `e` に型が付き、環境 `ρ` がヒープの断片 `h` を所有して純粋な値の環境 `γ` を表すとする。
このとき、`h` と交わらないどんな断片 `f` に対しても、機械は `(e, ρ, h ⊎ f)` から始めて
メモリエラーを起こさずに停止する。
停止したときの状態 `(w, h' ⊎ f)` は `R τ (⟦e⟧ γ) w h'` を満たす。
`⟦e⟧` は、型付けの導出 `d` の純粋な意味 `d.denote` である。

機械は全域関数 `run` なので、停止は `run` が値を返すことに含まれる。
エラーを起こさないことは、その値が `.ok` であることで表す。

`n` は機械が次に確保するアドレスである。
README の文にない仮定は、`h ⊎ f` が `n` 以上のアドレスを使っていないことだけである。
`Mem.init` から始める実行は、この仮定を満たす。
-/
theorem adequacy {Δ : List Ty} {u : Usage} {e : Tm} {τ : Ty} (d : HasType Δ u e τ)
    {γ : Env Δ} {ρ : List Val} {h : Heap Val} (hR : REnv Δ u γ ρ h)
    (f : Heap Val) (hf : h.Disjoint f) (n : Addr) (hn : (h ⊎ f).Fresh n) :
    ∃ w h' n', run e ρ ⟨h ⊎ f, n⟩ = .ok (w, ⟨h' ⊎ f, n'⟩) ∧ h'.Disjoint f ∧
      (h' ⊎ f).Fresh n' ∧ R τ (d.denote γ) w h' :=
  fundamental d γ ρ h f n hR hf hn

/-- info: 'SankhataTheory.adequacy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms adequacy

/--
閉じたプログラムの適合性。
空の環境と空のヒープから始めると、機械はメモリエラーを起こさずに停止する。
残るヒープは、結果が所有する断片だけである。
-/
theorem adequacy_closed {e : Tm} {τ : Ty} (d : HasType [] [] e τ) :
    ∃ w h n, run e [] Mem.init = .ok (w, ⟨h, n⟩) ∧ R τ (d.denote ()) w h := by
  obtain ⟨w, h, n, he, -, -, hR⟩ :=
    adequacy d (γ := ()) (ρ := []) (h := ∅) rfl ∅ (by simp) 0 (by simp)
  exact ⟨w, h, n, by simpa [Mem.init] using he, hR⟩

/--
結果の型が機械整数である閉じたプログラムの適合性。
結果は純粋な意味の値に等しく、ヒープは空に戻る。
-/
theorem adequacy_closed_u64 {e : Tm} (d : HasType [] [] e .u64) :
    ∃ n, run e [] Mem.init = .ok (.int (d.denote ()), ⟨∅, n⟩) := by
  obtain ⟨w, h, n, he, rfl, rfl⟩ := adequacy_closed d
  exact ⟨n, he⟩

end SankhataTheory
