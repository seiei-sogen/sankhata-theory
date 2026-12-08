import SankhataTheory.Typing

/-!
# 純粋な意味

型 `τ` に Lean の型 `⟦τ⟧` を、型の付いた項に Lean の関数を割り当てる。
ポインタもヒープも現れない。
-/

namespace SankhataTheory

/-- 型 `τ` の純粋な値の型 `⟦τ⟧`。`own` は消える。 -/
@[reducible] def Ty.denote : Ty → Type
  | .u64 => BitVec 64
  | .prod a b => a.denote × b.denote
  | .sum a b => a.denote ⊕ b.denote
  | .own a => a.denote

@[inherit_doc] scoped notation "⟦" τ "⟧" => Ty.denote τ

/-- 純粋な値の環境。`Δ` の変数すべてに値を持つ。 -/
def Env : List Ty → Type
  | [] => Unit
  | τ :: Δ => ⟦τ⟧ × Env Δ

/-- 変数の純粋な値を、環境から取り出す。 -/
def Var.get : Var Δ u i τ → Env Δ → ⟦τ⟧
  | .here _, γ => γ.1
  | .there _ x, γ => x.get γ.2

/-- 型の付いた項の純粋な意味 `⟦e⟧`。純粋な値の環境から純粋な値への関数である。 -/
def HasType.denote : HasType Δ u e τ → Env Δ → ⟦τ⟧
  | .var x, γ => x.get γ
  | .lit (n := n) _, _ => n
  | .binop (op := op) _ d₁ d₂, γ => op.eval (d₁.denote γ) (d₂.denote γ)
  | .pair _ d₁ d₂, γ => (d₁.denote γ, d₂.denote γ)
  | .letPair _ d₁ d₂, γ => d₂.denote ((d₁.denote γ).2, (d₁.denote γ).1, γ)
  | .inl d, γ => .inl (d.denote γ)
  | .inr d, γ => .inr (d.denote γ)
  | .case _ d d₁ d₂, γ =>
    match d.denote γ with
    | .inl x => d₁.denote (x, γ)
    | .inr y => d₂.denote (y, γ)
  | .letIn _ d₁ d₂, γ => d₂.denote (d₁.denote γ, γ)
  | .alloc d, γ => d.denote γ
  | .free d, γ => d.denote γ
  | .replace _ d₁ d₂, γ => (d₂.denote γ, d₁.denote γ)

end SankhataTheory
