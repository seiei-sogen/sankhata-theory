import SankhataTheory.Syntax

/-!
# 型付け

文脈を、型の並び `Δ` と使用 `u` の二つに分ける。
`Δ` はスコープにある変数すべての型で、純粋な意味の環境の形を決める。
`u` は、そのうち項が所有する変数を示す。
線形性は `u` の分け方 `Split` で表す。
項が二つの部分項を持つとき、所有する変数を二つに分けて一つずつ渡す。
`Ty.copy` の型の変数だけは、両方に渡すことも、どちらにも渡さないこともできる。
-/

namespace SankhataTheory

/-- 使用。`Δ` の各変数について、項がそれを所有するなら `true` である。 -/
abbrev Usage := List Bool

/--
所有する変数 `u` を、`u₁` と `u₂` に分ける。
`own` を含む型の変数は、ちょうど一方に渡る。
-/
inductive Split : List Ty → Usage → Usage → Usage → Prop where
  | nil : Split [] [] [] []
  | left : Split Δ u u₁ u₂ → Split (τ :: Δ) (true :: u) (true :: u₁) (false :: u₂)
  | right : Split Δ u u₁ u₂ → Split (τ :: Δ) (true :: u) (false :: u₁) (true :: u₂)
  | both : τ.copy = true → Split Δ u u₁ u₂ → Split (τ :: Δ) (true :: u) (true :: u₁) (true :: u₂)
  | skip : Split Δ u u₁ u₂ → Split (τ :: Δ) (false :: u) (false :: u₁) (false :: u₂)

/-- 所有する変数がどれも `Ty.copy` の型である。このときに限り、残りを暗黙に捨ててよい。 -/
inductive Discard : List Ty → Usage → Prop where
  | nil : Discard [] []
  | skip : Discard Δ u → Discard (τ :: Δ) (false :: u)
  | copy : τ.copy = true → Discard Δ u → Discard (τ :: Δ) (true :: u)

/--
添字 `i` の変数を型 `τ` で使う。
その変数を所有していて、ほかに所有する変数はどれも捨ててよい。
純粋な環境から値を取り出す再帰に使うので、`Type` に置く。
-/
inductive Var : List Ty → Usage → Nat → Ty → Type where
  | here : Discard Δ u → Var (τ :: Δ) (true :: u) 0 τ
  | there : (b = true → σ.copy = true) → Var Δ u i τ → Var (σ :: Δ) (b :: u) (i + 1) τ

/--
型付けの導出。`HasType Δ u e τ` は、型の並び `Δ` のもとで、項 `e` が `u` の変数を消費して
型 `τ` を持つことを表す。README の `Γ ⊢ e : τ` の `Γ` は、`Δ` と `u` の組に当たる。

純粋な意味を導出の上の再帰で定義するので、`Prop` ではなく `Type` に置く。
-/
inductive HasType : List Ty → Usage → Tm → Ty → Type where
  | var : Var Δ u i τ → HasType Δ u (.var i) τ
  | lit : Discard Δ u → HasType Δ u (.lit n) .u64
  | binop : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ .u64 → HasType Δ u₂ e₂ .u64 →
      HasType Δ u (.binop op e₁ e₂) .u64
  | pair : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ a → HasType Δ u₂ e₂ b →
      HasType Δ u (.pair e₁ e₂) (.prod a b)
  | letPair : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ (.prod a b) →
      HasType (b :: a :: Δ) (true :: true :: u₂) e₂ τ → HasType Δ u (.letPair e₁ e₂) τ
  | inl : HasType Δ u e a → HasType Δ u (.inl e) (.sum a b)
  | inr : HasType Δ u e b → HasType Δ u (.inr e) (.sum a b)
  | case : Split Δ u u₁ u₂ → HasType Δ u₁ e (.sum a b) →
      HasType (a :: Δ) (true :: u₂) e₁ τ → HasType (b :: Δ) (true :: u₂) e₂ τ →
      HasType Δ u (.case e e₁ e₂) τ
  | letIn : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ σ → HasType (σ :: Δ) (true :: u₂) e₂ τ →
      HasType Δ u (.letIn e₁ e₂) τ
  | alloc : HasType Δ u e τ → HasType Δ u (.alloc e) (.own τ)
  | free : HasType Δ u e (.own τ) → HasType Δ u (.free e) τ
  | replace : Split Δ u u₁ u₂ → HasType Δ u₁ e₁ (.own τ) → HasType Δ u₂ e₂ τ →
      HasType Δ u (.replace e₁ e₂) (.prod (.own τ) τ)

theorem Discard.length_eq (hd : Discard Δ u) : u.length = Δ.length := by
  induction hd <;> simp [*]

theorem Split.length_eq (hs : Split Δ u u₁ u₂) : u.length = Δ.length := by
  induction hs <;> simp [*]

theorem Var.length_eq : Var Δ u i τ → u.length = Δ.length
  | .here hd => by simp [hd.length_eq]
  | .there _ x => by simp [x.length_eq]

/-- 型の付く項では、使用 `u` と型の並び `Δ` の長さが等しい。 -/
theorem HasType.length_eq : HasType Δ u e τ → u.length = Δ.length
  | .var x => x.length_eq
  | .lit hd => hd.length_eq
  | .binop hs _ _ | .pair hs _ _ | .letPair hs _ _ | .case hs _ _ _ | .letIn hs _ _
  | .replace hs _ _ => hs.length_eq
  | .inl d | .inr d | .alloc d | .free d => d.length_eq

end SankhataTheory
