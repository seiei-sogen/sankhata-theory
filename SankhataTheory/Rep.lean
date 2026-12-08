import SankhataTheory.Pure
import SankhataTheory.HProp
import SankhataTheory.Machine

/-!
# 表現関係

`R τ v w h` は、機械の値 `w` が、ヒープの断片 `h` を所有して、純粋な値 `v : ⟦τ⟧` を表すことを言う。
`REnv` はそれを環境に広げる。
-/

namespace SankhataTheory

open HProp

/--
表現関係。
対は、断片を交わらない二つに分けて成分に渡す。
`own` では、`w` がアドレスで、断片が「`w` の指す領域」と「中身を表す断片」に分かれる。
-/
def R : (τ : Ty) → ⟦τ⟧ → Val → HProp Val
  | .u64, n, w => ⌜w = .int n⌝
  | .prod a b, v, w => fun h => ∃ w₁ w₂, w = .pair w₁ w₂ ∧ (R a v.1 w₁ ∗ R b v.2 w₂) h
  | .sum a b, v, w => fun h =>
    match v with
    | .inl x => ∃ w', w = .inl w' ∧ R a x w' h
    | .inr y => ∃ w', w = .inr w' ∧ R b y w' h
  | .own a, v, w => fun h => ∃ p w', w = .addr p ∧ (p ↦ w' ∗ R a v w') h

/--
環境の表現関係。README の `R Γ γ ρ h` に当たる。
環境 `ρ` が、断片 `h` を所有して、純粋な値の環境 `γ` を表す。
断片を所有するのは、`u` が `true` の変数だけである。
-/
def REnv : (Δ : List Ty) → Usage → Env Δ → List Val → HProp Val
  | [], [], _, [] => emp
  | τ :: Δ, b :: u, γ, w :: ρ => (if b then R τ γ.1 w else emp) ∗ REnv Δ u γ.2 ρ
  | _, _, _, _ => fun _ => False

theorem R_prod_pair {a b : Ty} {v : ⟦.prod a b⟧} {w₁ w₂ : Val} :
    R (.prod a b) v (.pair w₁ w₂) = R a v.1 w₁ ∗ R b v.2 w₂ := by
  funext h
  exact propext ⟨fun ⟨_, _, e, hR⟩ => by cases e; exact hR, fun hR => ⟨_, _, rfl, hR⟩⟩

theorem R_own_addr {a : Ty} {v : ⟦a⟧} {p : Addr} :
    R (.own a) v (.addr p) = HProp.ex fun w => p ↦ w ∗ R a v w := by
  funext h; simp [R, HProp.ex]

/-- `Ty.copy` の型の値は、ヒープを所有しない。 -/
theorem R_copy {τ : Ty} (hc : τ.copy = true) {v : ⟦τ⟧} {w : Val} {h : Heap Val} :
    R τ v w h → h = ∅ := by
  induction τ generalizing w h with
  | u64 => exact fun hR => hR.2
  | prod a b iha ihb =>
    simp only [Ty.copy, Bool.and_eq_true] at hc
    rintro ⟨w₁, w₂, -, h₁, h₂, -, rfl, hR₁, hR₂⟩
    simp [iha hc.1 hR₁, ihb hc.2 hR₂]
  | sum a b iha ihb =>
    simp only [Ty.copy, Bool.and_eq_true] at hc
    cases v with
    | inl x => exact fun ⟨_, _, hR⟩ => iha hc.1 hR
    | inr y => exact fun ⟨_, _, hR⟩ => ihb hc.2 hR
  | own a => simp [Ty.copy] at hc

/-- `Ty.copy` の型の値は複製できる。 -/
theorem R_dup {τ : Ty} (hc : τ.copy = true) {v : ⟦τ⟧} {w : Val} (h : Heap Val) (hR : R τ v w h) :
    (R τ v w ∗ R τ v w) h := by
  cases R_copy hc hR
  exact ⟨∅, ∅, by simp, by simp, hR, hR⟩

/-- 所有する変数を分けると、環境の断片も交わらない二つに分かれる。 -/
theorem REnv_split {Δ : List Ty} {u u₁ u₂ : Usage} (hs : Split Δ u u₁ u₂) :
    ∀ {γ : Env Δ} {ρ : List Val} (h : Heap Val),
      REnv Δ u γ ρ h → (REnv Δ u₁ γ ρ ∗ REnv Δ u₂ γ ρ) h := by
  induction hs with
  | nil =>
    intro γ ρ h hR
    cases ρ with
    | nil => simpa [REnv] using hR
    | cons => exact hR.elim
  | left _ ih | right _ ih | skip _ ih =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      simp only [REnv, ite_true, Bool.false_eq_true, ite_false] at hR ⊢
      sep_ac sep_mono (fun _ x => x) ih h hR
  | both hc _ ih =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      simp only [REnv, ite_true] at hR ⊢
      sep_ac sep_mono (R_dup hc) ih h hR

/-- 捨ててよい環境は、ヒープを所有しない。 -/
theorem REnv_discard {Δ : List Ty} {u : Usage} (hd : Discard Δ u) :
    ∀ {γ : Env Δ} {ρ : List Val} {h : Heap Val}, REnv Δ u γ ρ h → h = ∅ := by
  induction hd with
  | nil =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR
    | cons => exact hR.elim
  | skip _ ih =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      simp only [REnv, Bool.false_eq_true, ite_false, emp_sep] at hR
      exact ih hR
  | copy hc _ ih =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      obtain ⟨h₁, h₂, -, rfl, hR₁, hR₂⟩ := hR
      simp [R_copy hc hR₁, ih hR₂]

/-- 変数を使うと、環境の断片がそのままその値の断片になる。 -/
theorem REnv_var {Δ : List Ty} {u : Usage} {i : Nat} {τ : Ty} (x : Var Δ u i τ) :
    ∀ {γ : Env Δ} {ρ : List Val} {h : Heap Val},
      REnv Δ u γ ρ h → ∃ w, ρ[i]? = some w ∧ R τ (x.get γ) w h := by
  induction x with
  | here hd =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      obtain ⟨h₁, h₂, -, rfl, hR₁, hR₂⟩ := hR
      exact ⟨w, rfl, by simpa [REnv_discard hd hR₂, Var.get] using hR₁⟩
  | @there b σ _ _ _ _ hb x ih =>
    intro γ ρ h hR
    cases ρ with
    | nil => exact hR.elim
    | cons w ρ =>
      obtain ⟨h₁, h₂, -, rfl, hR₁, hR₂⟩ := hR
      have e : h₁ = ∅ := by
        cases b with
        | true => exact R_copy (hb rfl) hR₁
        | false => exact hR₁
      simpa [e, Var.get] using ih hR₂

end SankhataTheory
