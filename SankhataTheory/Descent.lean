import SankhataTheory.Coherence
import SankhataTheory.Invariance

/-!
# 降下

機械の計算 `m : Val → M Val` が、`σ` の表現を `τ` の表現に移すとする。
つまり、`σ` のどの表現から、どのフレームと次に確保するアドレスのもとで始めても、
エラーなく停止し、フレームを変えず、何も残さずに `τ` の表現を返す。
このとき `m` が純粋な関数 `⟦σ⟧ → ⟦τ⟧` を計算するかを考える。

`m` がアドレスの付け替えについて不変なら、`m` が計算する純粋な関数はちょうど一つある
(`AddrInvariant.descent`)。
どの項の実行も不変なので、型が付くかどうかによらず、項についても同じことが言える (`run_descent`)。

不変性がなければ、成り立つとは限らない。
ここで反例として扱う計算は、対象言語の項ではなく、モナド `M` の任意の計算、
つまり Lean の関数 `Val → M Val` である。
三つ組 `Triple` はフレームが変わらないことを言うが、`M` の計算がフレームを読むことは妨げない。
次の三つの計算は、`σ` の表現を `u64` の表現に移すが、純粋な関数を計算しない。

- `addrOf` は、結果が入力の置き場所による。どの項の実行とも一致しない (`not_run_addrOf`)。
- `freshAddr` は、結果が次に確保するアドレスによる。
- `anyLive` は、結果がフレームによる。

`anyLive` はメモリ全体の付け替えについて不変なので、その不変性 `GlobalAddrInvariant` では、
降下は成り立たない (`not_descent_globalAddrInvariant`)。
-/

namespace SankhataTheory

open HProp

/-- 同じ計算が計算する二つの純粋な関数は等しい。この向きには不変性は要らない。 -/
theorem descent_unique {σ τ : Ty} {m : Val → M Val} {f g : ⟦σ⟧ → ⟦τ⟧}
    (hf : ∀ v w, Triple (R σ v w) (m w) (R τ (f v)))
    (hg : ∀ v w, Triple (R σ v w) (m w) (R τ (g v))) : f = g := by
  funext v
  obtain ⟨w, h, n, hR, hd, hn⟩ := R_exists σ v (Heap.fresh_empty 0)
  obtain ⟨r, h₁, _, e₁, -, -, hR₁⟩ := hf v w h ∅ n hR hd hn
  obtain ⟨_, h₂, _, e₂, -, -, hR₂⟩ := hg v w h ∅ n hR hd hn
  rw [e₁] at e₂
  simp only [Except.ok.injEq, Prod.mk.injEq, Mem.mk.injEq, Heap.union_empty] at e₂
  obtain ⟨rfl, rfl, -⟩ := e₂
  exact R_functional hR₁ hR₂

/--
不変な計算が `v` の表現から作る結果は、入力の表現にも、フレームにも、次に確保するアドレスにもよらず、
一つの純粋な値 `y` を表す。
-/
theorem AddrInvariant.descent_value {σ τ : Ty} {m : Val → M Val} (hinv : AddrInvariant m)
    (hm : ∀ v w, Triple (R σ v w) (m w) (fun r => HProp.ex fun y => R τ y r)) (v : ⟦σ⟧) :
    ∃ y, ∀ w, Triple (R σ v w) (m w) (R τ y) := by
  obtain ⟨w₀, h₀, n₀, hR₀, hd₀, hn₀⟩ := R_exists σ v (Heap.fresh_empty 0)
  obtain ⟨r₀, h₀', n₀', e₀, -, -, y, hy⟩ := hm v w₀ h₀ ∅ n₀ hR₀ hd₀ hn₀
  refine ⟨y, fun w h F n hR hd hn => ?_⟩
  obtain ⟨r, h', n', e, hd', hn', y', hy'⟩ := hm v w h F n hR hd hn
  refine ⟨r, h', n', e, hd', hn', ?_⟩
  obtain ⟨β, hb, hw, hc⟩ := R_iso hR hR₀
  have hσ : Mem.Rel β ⟨h ⊎ F, n⟩ ⟨h₀ ⊎ ∅, n₀⟩ := by
    refine ⟨hb, fun hab => ?_, fun hab => ?_⟩
    · obtain ⟨_, _, e₁, e₂, -⟩ := hc hab
      exact ⟨hn.lt (Heap.subset_union_left _ _ _ _ e₁), hn₀.lt (Heap.subset_union_left _ _ _ _ e₂)⟩
    · obtain ⟨_, _, e₁, e₂, hcc⟩ := hc hab
      show Option.Rel _ ((h ⊎ F) _) ((h₀ ⊎ ∅) _)
      rw [Heap.subset_union_left _ _ _ _ e₁, Heap.subset_union_left _ _ _ _ e₂]
      exact .some hcc
  have H := hinv β w w₀ hw _ _ hσ
  rw [e, e₀] at H
  obtain ⟨β', -, hr, hσ'⟩ := H
  obtain ⟨k, hk, hks, -⟩ := R_transport hσ' hy' (Heap.subset_union_left h' F) hr
  obtain ⟨rfl, -⟩ := R_precise hk hy hks (Heap.subset_union_left h₀' ∅)
  exact hy'

/--
降下。
不変な計算 `m` が、`σ` の表現を `τ` の表現に移すとする。
このとき、`m` が計算する純粋な関数 `f : ⟦σ⟧ → ⟦τ⟧` がちょうど一つある。
`m` は、`v` を表すどの入力からも、フレームを保ち、何も漏らさずに、`f v` を表す結果を作る。
-/
theorem AddrInvariant.descent {σ τ : Ty} {m : Val → M Val} (hinv : AddrInvariant m)
    (hm : ∀ v w, Triple (R σ v w) (m w) (fun r => HProp.ex fun y => R τ y r)) :
    ∃ f : ⟦σ⟧ → ⟦τ⟧, (∀ v w, Triple (R σ v w) (m w) (R τ (f v))) ∧
      ∀ g : ⟦σ⟧ → ⟦τ⟧, (∀ v w, Triple (R σ v w) (m w) (R τ (g v))) → g = f :=
  have H := hinv.descent_value hm
  ⟨fun v => Classical.choose (H v), fun v => Classical.choose_spec (H v),
    fun _ hg => descent_unique hg fun v => Classical.choose_spec (H v)⟩

/--
info: 'SankhataTheory.AddrInvariant.descent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms AddrInvariant.descent

/--
機械が決める純粋な意味。
項 `e` の実行が `σ` の表現を `τ` の表現に移すなら、`e` が計算する純粋な関数がちょうど一つある。
`e` に型が付く必要はない。
-/
theorem run_descent {e : Tm} {σ τ : Ty}
    (he : ∀ v w, Triple (R σ v w) (run e [w]) (fun r => HProp.ex fun y => R τ y r)) :
    ∃ f : ⟦σ⟧ → ⟦τ⟧, (∀ v w, Triple (R σ v w) (run e [w]) (R τ (f v))) ∧
      ∀ g : ⟦σ⟧ → ⟦τ⟧, (∀ v w, Triple (R σ v w) (run e [w]) (R τ (g v))) → g = f :=
  (run_invariant e).descent he

/-- 型の付いた項では、機械が計算するただ一つの純粋な関数は、導出の純粋な意味である。 -/
theorem HasType.denote_unique {e : Tm} {σ τ : Ty} (d : HasType [σ] [true] e τ) {g : ⟦σ⟧ → ⟦τ⟧}
    (hg : ∀ v w, Triple (R σ v w) (run e [w]) (R τ (g v))) : g = fun v => d.denote (v, ()) :=
  descent_unique hg fun v w => by simpa [REnv] using fundamental d (v, ()) [w]

/-! ## 結果が置き場所による計算 -/

/-- アドレス `p` の領域を解放し、`p` を機械整数として返す。アドレスでない入力ではエラーで止まる。 -/
def addrOf : Val → M Val
  | .addr p => do
    let _ ← M.free p
    pure (.int (BitVec.ofNat 64 p))
  | _ => M.fail .stuck

/-- `addrOf` は、アドレス `p` にある値から、その値によらず `p` を表す結果を返す。 -/
theorem addrOf_triple (v : ⟦.own .u64⟧) (p : Addr) :
    Triple (R (.own .u64) v (.addr p)) (addrOf (.addr p)) (R .u64 (BitVec.ofNat 64 p)) := by
  rw [R_own_addr]
  refine .ex fun c => .bind (.frame _ (.free p c)) fun r => .pure fun h hP => ⟨rfl, ?_⟩
  obtain ⟨-, -, rfl⟩ := lift_sep.1 hP
  rfl

/-- `addrOf` は振る舞いが良い。エラーなく停止し、所有する領域を解放し、結果は機械整数を表す。 -/
theorem addrOf_spec (v : ⟦.own .u64⟧) (w : Val) :
    Triple (R (.own .u64) v w) (addrOf w) (fun w' => HProp.ex fun n => R .u64 n w') := by
  refine .pre fun h hP => ?_
  obtain ⟨p, _, rfl, -⟩ := hP
  exact .conseq (fun _ => id) (addrOf_triple v p) fun _ _ hQ => ⟨_, hQ⟩

/-- 入力が `0` を表すときでも、`addrOf` の結果が表す純粋な値は一つに決まらない。 -/
theorem addrOf_not_const :
    ¬ ∃ y : ⟦.u64⟧, ∀ w, Triple (R (.own .u64) 0 w) (addrOf w) (R .u64 y) := by
  rintro ⟨y, H⟩
  have r (p : Addr) : y = BitVec.ofNat 64 p := by
    have hP : R (.own .u64) 0 (.addr p) (.single p (.int 0)) :=
      ⟨p, .int 0, rfl, .single p (.int 0), ∅, by simp, by simp, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, e, -, -, rfl, -⟩ := H _ _ ∅ (p + 1) hP (by simp) (by simp)
    simp [addrOf, M.free, Pure.pure, M.pure] at e
    exact e.1.symm
  exact absurd ((r 0).symm.trans (r 1)) (by decide)

/-- `addrOf` は純粋な関数を計算しない。 -/
theorem addrOf_not_pure :
    ¬ ∃ g : ⟦.own .u64⟧ → ⟦.u64⟧,
      ∀ v w, Triple (R (.own .u64) v w) (addrOf w) (R .u64 (g v)) :=
  fun ⟨g, H⟩ => addrOf_not_const ⟨g 0, H 0⟩

/-- info: 'SankhataTheory.addrOf_not_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addrOf_not_pure

/-- `addrOf` は、アドレスの付け替えについて不変でない。 -/
theorem addrOf_not_addrInvariant : ¬ AddrInvariant addrOf :=
  fun h => addrOf_not_const (h.descent_value addrOf_spec 0)

/-- どの項の実行も `addrOf` と一致しない。項に型が付くかどうかによらない。 -/
theorem not_run_addrOf (e : Tm) : ¬ ∀ w, run e [w] = addrOf w :=
  fun he => addrOf_not_addrInvariant (funext he ▸ run_invariant e)

/-! ## 結果が次に確保するアドレスによる計算 -/

/-- 領域を確保してすぐ解放し、そのアドレスを機械整数として返す。入力は使わない。 -/
def freshAddr (_ : Val) : M Val := do
  let a ← M.alloc (.int 0)
  let _ ← M.free a
  pure (.int (BitVec.ofNat 64 a))

/--
次に確保するアドレス `n` に領域がなければ、`freshAddr` は `n` を機械整数として返し、
ヒープを変えずに `next` を一つ進める。
-/
theorem freshAddr_apply (w : Val) {h : Heap Val} {n : Addr} (hn : h n = none) :
    freshAddr w ⟨h, n⟩ = .ok (.int (BitVec.ofNat 64 n), ⟨h, n + 1⟩) := by
  have e : (h.insert n (.int 0)).erase n = h := by funext a; by_cases n = a <;> simp_all
  simp only [freshAddr, M.bind_apply, M.alloc, M.free, Heap.insert_apply, ↓reduceIte]
  rw [e]; rfl

/-- `freshAddr` も振る舞いが良い。確保した領域を解放し、結果は機械整数を表す。 -/
theorem freshAddr_spec (v : ⟦.u64⟧) (w : Val) :
    Triple (R .u64 v w) (freshAddr w) (fun w' => HProp.ex fun n => R .u64 n w') :=
  .bind (.conseq (fun _ hP => hP.2) (.alloc (.int 0)) fun _ _ hQ => hQ) fun a =>
    .bind (.free a (.int 0)) fun _ => .pure fun _ hP => ⟨BitVec.ofNat 64 a, rfl, hP.2⟩

/-- 入力が `0` を表すときでも、`freshAddr` の結果が表す純粋な値は一つに決まらない。 -/
theorem freshAddr_not_const :
    ¬ ∃ y : ⟦.u64⟧, ∀ w, Triple (R .u64 0 w) (freshAddr w) (R .u64 y) := by
  rintro ⟨y, H⟩
  have r (n : Addr) : y = BitVec.ofNat 64 n := by
    obtain ⟨_, _, _, e, -, -, rfl, -⟩ := H _ ∅ ∅ n ⟨rfl, rfl⟩ (by simp) (by simp)
    rw [freshAddr_apply _ rfl] at e
    simp only [Except.ok.injEq, Prod.mk.injEq, Val.int.injEq] at e
    exact e.1.symm
  exact absurd ((r 0).symm.trans (r 1)) (by decide)

/-- `freshAddr` は純粋な関数を計算しない。 -/
theorem freshAddr_not_pure :
    ¬ ∃ g : ⟦.u64⟧ → ⟦.u64⟧, ∀ v w, Triple (R .u64 v w) (freshAddr w) (R .u64 (g v)) :=
  fun ⟨g, H⟩ => freshAddr_not_const ⟨g 0, H 0⟩

/-- `freshAddr` は、アドレスの付け替えについて不変でない。 -/
theorem freshAddr_not_addrInvariant : ¬ AddrInvariant freshAddr :=
  fun h => freshAddr_not_const (h.descent_value freshAddr_spec 0)

/-! ## 結果がフレームによる計算 -/

/--
二つのメモリは、`β` で全体が付け替わる。
`Mem.Rel` に加えて、どちらの側の領域も、どれも `β` に結ばれている。
-/
def Mem.Iso (β : Ren) (σ₁ σ₂ : Mem) : Prop :=
  Mem.Rel β σ₁ σ₂ ∧ (∀ a c, σ₁.heap a = some c → ∃ b, β a b) ∧
    (∀ b c, σ₂.heap b = some c → ∃ a, β a b)

/--
メモリ全体の付け替えについての不変性。
`AddrInvariant` と違い、付け替えは両側のすべての領域を結ぶ。フレームも付け替えの対象になる。
-/
def GlobalAddrInvariant (m : Val → M Val) : Prop :=
  ∀ β w₁ w₂ σ₁ σ₂, Val.Rel β w₁ w₂ → Mem.Iso β σ₁ σ₂ →
    M.ResRel Mem.Iso Val.Rel β (m w₁ σ₁) (m w₂ σ₂)

/-- 次に確保するアドレスより前に領域が一つでもあれば `1` を、なければ `0` を返す。メモリには触れない。 -/
def anyLive : Val → M Val := fun _ σ =>
  .ok (.int (if (List.range σ.next).any fun a => (σ.heap a).isSome then 1 else 0), σ)

/-- `anyLive` は、全体の付け替えについて不変である。 -/
theorem anyLive_globalAddrInvariant : GlobalAddrInvariant anyLive := by
  intro β w₁ w₂ σ₁ σ₂ _ hσ
  have hs {a b} (hab : β a b) : (σ₁.heap a).isSome = (σ₂.heap b).isSome :=
    match σ₁.heap a, σ₂.heap b, hσ.1.heap hab with
    | _, _, .some _ => rfl
    | _, _, .none => rfl
  have e : ((List.range σ₁.next).any fun a => (σ₁.heap a).isSome) =
      (List.range σ₂.next).any fun b => (σ₂.heap b).isSome := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨a, -, ha⟩
      obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨b, hab⟩ := hσ.2.1 a c e
      exact ⟨b, (hσ.1.lt hab).2, (hs hab).symm.trans ha⟩
    · rintro ⟨b, -, hb⟩
      obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨a, hab⟩ := hσ.2.2 b c e
      exact ⟨a, (hσ.1.lt hab).1, (hs hab).trans hb⟩
  refine ⟨β, .refl β, ?_, hσ⟩
  show Val.Rel β (.int _) (.int _)
  rw [e]
  exact .int

/-- `anyLive` は振る舞いが良い。エラーなく停止し、メモリに触れず、結果は機械整数を表す。 -/
theorem anyLive_spec (v : ⟦.u64⟧) (w : Val) :
    Triple (R .u64 v w) (anyLive w) (fun r => HProp.ex fun y => R .u64 y r) :=
  fun h _ n hR hd hn => ⟨_, h, n, rfl, hd, hn, _, rfl, hR.2⟩

/-- 入力が `0` を表すときでも、`anyLive` の結果が表す純粋な値は一つに決まらない。 -/
theorem anyLive_not_const :
    ¬ ∃ y : ⟦.u64⟧, ∀ w, Triple (R .u64 0 w) (anyLive w) (R .u64 y) := by
  rintro ⟨y, H⟩
  obtain ⟨_, _, _, e₀, -, -, h₀, -⟩ := H (.int 0) ∅ ∅ 0 ⟨rfl, rfl⟩ (by simp) (by simp)
  obtain ⟨_, _, _, e₁, -, -, h₁, -⟩ :=
    H (.int 0) ∅ (.single 0 (.int 0)) 1 ⟨rfl, rfl⟩ (by simp) (by simp)
  have r₀ : anyLive (.int 0) ⟨∅ ⊎ ∅, 0⟩ = .ok (.int 0, ⟨∅ ⊎ ∅, 0⟩) := rfl
  have r₁ : anyLive (.int 0) ⟨∅ ⊎ .single 0 (.int 0), 1⟩ =
      .ok (.int 1, ⟨∅ ⊎ .single 0 (.int 0), 1⟩) := rfl
  rw [r₀] at e₀
  rw [r₁] at e₁
  simp only [Except.ok.injEq, Prod.mk.injEq] at e₀ e₁
  rw [← e₀.1] at h₀
  rw [← e₁.1] at h₁
  exact absurd ((Val.int.inj h₀).trans (Val.int.inj h₁).symm) (by decide)

/-- `anyLive` は純粋な関数を計算しない。 -/
theorem anyLive_not_pure :
    ¬ ∃ g : ⟦.u64⟧ → ⟦.u64⟧, ∀ v w, Triple (R .u64 v w) (anyLive w) (R .u64 (g v)) :=
  fun ⟨g, H⟩ => anyLive_not_const ⟨g 0, H 0⟩

/-- `anyLive` は、アドレスの付け替えについて不変でない。 -/
theorem anyLive_not_addrInvariant : ¬ AddrInvariant anyLive :=
  fun h => anyLive_not_const (h.descent_value anyLive_spec 0)

/-- メモリ全体の付け替えについて不変で、`u64` の表現を `u64` の表現に移す計算が、純粋な関数を計算するとは限らない。 -/
theorem not_descent_globalAddrInvariant :
    ¬ ∀ m : Val → M Val, GlobalAddrInvariant m →
      (∀ v w, Triple (R .u64 v w) (m w) (fun r => HProp.ex fun y => R .u64 y r)) →
      ∃ f : ⟦.u64⟧ → ⟦.u64⟧, ∀ v w, Triple (R .u64 v w) (m w) (R .u64 (f v)) :=
  fun H => anyLive_not_pure (H anyLive anyLive_globalAddrInvariant anyLive_spec)

/--
info: 'SankhataTheory.not_descent_globalAddrInvariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms not_descent_globalAddrInvariant

end SankhataTheory
