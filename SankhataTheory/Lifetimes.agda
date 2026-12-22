-- ライフタイムのある関数の、二つの読み方
--
-- 参照を受け取り、参照を返す関数を、ライフタイムごとに値をやりとりするものと読む。
-- 呼び出し側は、ライフタイム `β` の終わりに `I β` の値を渡す。
-- 関数は、ライフタイム `α` の終わりに `O α` の値を返す。
-- 呼び出した時点も、ライフタイムの一つとして数える。
-- `β ≤ α` は、`α` に返す値を決めるとき、`β` に渡された値を使ってよいことを表す。
--
-- 読み方は二つある。
--
-- - 予言。渡す値と返す値の全体の間の、関係 `R` である。どの値が先に決まるかには触れない。
-- - 後方関数。`α` ごとに、`α` までに渡された値から、返す値を決める関数 `Callee` である。
--
-- どの呼び出し側とも矛盾しない関係は、ちょうど後方関数の組のグラフである
-- (`callee-consistent`、`consistent-callee`)。
-- `consistent-callee` は、ライフタイムの順序と、返す値の等しさが決定でき、
-- 渡せる値が一つはあると仮定する。
-- 矛盾しないとは、関数と呼び出し側の両方の言うとおりになる値の組が、ちょうど一つあることをいう。
--
-- 参照の型は、`gives` と `owes` で、渡す値と返す値に読み替える。
module SankhataTheory.Lifetimes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isSetΠ; isPropΠ)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; discreteΣ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Induction.WellFounded using (Acc; acc; WellFounded)
open import Cubical.Relation.Nullary using (¬_; Dec; Discrete; yes; no; Discrete→isSet)
open import SankhataTheory.Dependency

-- 集合の上の族の全空間が命題なら、族の値も命題である。
fibre-prop : {A : Type} → isSet A → {P : A → Type} → isProp (Σ A P) → (a : A) → isProp (P a)
fibre-prop sA {P} h a p q =
  subst (λ r → PathP (λ i → P (r i)) p q) (sA _ _ _ refl) (cong snd (h (a , p) (a , q)))

module _ {L : Type} (_≤_ : L → L → Type) (I O : L → Type) where

  -- 関数。`α` に返す値を、`α` までに渡された値から決める。
  Callee : Type
  Callee = (α : L) → ((β : L) → β ≤ α → I β) → O α

  -- 関数 `f` の言うとおりに返す、という条件。
  graph : Callee → ((β : L) → I β) → ((α : L) → O α) → Type
  graph f i o = (α : L) → o α ≡ f α λ β _ → i β

  -- 呼び出し側。`β` に渡す値を、`use α β` である `α` に返された値から決める。
  -- 関数と合わせたときに、返す値が、めぐりめぐって自分に依存することはない。
  record Caller : Type₁ where
    field
      use : L → L → Type
      give : (β : L) → ((α : L) → use α β → O α) → I β
      wellFounded : WellFounded λ α' α → Σ[ β ∈ L ] use α' β × (β ≤ α)

  open Caller

  -- 条件 `R` は、どの呼び出し側とも矛盾しない。
  -- どの呼び出し側についても、両方の言うとおりになる値の組が、ちょうど一つある。
  Consistent : (((β : L) → I β) → ((α : L) → O α) → Type) → Type₁
  Consistent R = (k : Caller) → isContr (Σ[ o ∈ ((α : L) → O α) ] R (λ β → k .give β λ α _ → o α) o)

  callee-consistent : ((α : L) → isSet (O α)) → (f : Callee) → Consistent (graph f)
  callee-consistent sO f k = wellFounded→determined _ (k .wellFounded) sO
    λ α v → f α λ β p → k .give β λ α' u → v α' (β , u , p)

  module _ (_≤?_ : (β α : L) → Dec (β ≤ α)) (dO : (α : L) → Discrete (O α)) (i₀ : (β : L) → I β)
    {R : ((β : L) → I β) → ((α : L) → O α) → Type} (c : Consistent R) where

    private
      sO : isSet ((α : L) → O α)
      sO = isSetΠ λ α → Discrete→isSet (dO α)

      -- 返された値を見ずに `i` を渡す呼び出し側と合わせる。
      answer : (i : (β : L) → I β) → isContr (Σ[ o ∈ ((α : L) → O α) ] R i o)
      answer i = c record { use = λ _ _ → ⊥ ; give = λ β _ → i β ; wellFounded = λ _ → acc λ _ () }

      F : ((β : L) → I β) → (α : L) → O α
      F i = answer i .fst .fst

      sound : ∀ {i o} → R i o → (α : L) → F i α ≡ o α
      sound {i} {o} r α = cong (λ x → x .fst α) (answer i .snd (o , r))

      -- `α` に返す値は、`α` までに渡された値だけで決まる。
      -- そうでなければ、`α` に返された値を見て次の値を選び、矛盾を起こす呼び出し側がある。
      local : (α : L) (i i' : (β : L) → I β) → ((β : L) → β ≤ α → i β ≡ i' β) → F i α ≡ F i' α
      local α i i' agree with dO α (F i α) (F i' α)
      ... | yes e = e
      ... | no n = ⊥.rec (clash (dO α (o α) (F i α)))
        where
        switch : ∀ {β v} → Dec (β ≤ α) → Dec (v ≡ F i α) → I β
        switch {β} (no _) (yes _) = i' β
        switch {β} _ _ = i β

        first : Acc (λ α₁ α₂ → Σ[ β ∈ L ] ((α₁ ≡ α) × (¬ (β ≤ α))) × (β ≤ α₂)) α
        first = acc λ _ (_ , (_ , q) , p) → ⊥.rec (q p)

        k : Caller
        k .use α' β = (α' ≡ α) × (¬ (β ≤ α))
        k .give β v with β ≤? α
        ... | yes _ = i β
        ... | no q = switch (no q) (dO α (v α (refl , q)) (F i α))
        k .wellFounded _ = acc λ _ (_ , (e , _) , _) → subst (Acc _) (sym e) first

        o = c k .fst .fst
        r = c k .fst .snd

        same : (o α ≡ F i α) → (β : L) → k .give β (λ α _ → o α) ≡ i' β
        same e β with β ≤? α
        ... | yes p = agree β p
        ... | no _ with dO α (o α) (F i α)
        ... | yes _ = refl
        ... | no n = ⊥.rec (n e)

        other : ¬ (o α ≡ F i α) → (β : L) → k .give β (λ α _ → o α) ≡ i β
        other n β with β ≤? α
        ... | yes _ = refl
        ... | no _ with dO α (o α) (F i α)
        ... | yes e = ⊥.rec (n e)
        ... | no _ = refl

        clash : Dec (o α ≡ F i α) → ⊥
        clash (yes e) = n (sym e ∙ sym (sound (subst (λ i → R i o) (funExt (same e)) r) α))
        clash (no q) = q (sym (sound (subst (λ i → R i o) (funExt (other q)) r) α))

      -- `α` までの値に、残りの値を適当に補う。
      extend : (α : L) → ((β : L) → β ≤ α → I β) → (β : L) → I β
      extend α i β with β ≤? α
      ... | yes p = i β p
      ... | no _ = i₀ β

      extend-agree : (α : L) (i : (β : L) → I β) (β : L) → β ≤ α → extend α (λ β _ → i β) β ≡ i β
      extend-agree α i β p with β ≤? α
      ... | yes _ = refl
      ... | no n = ⊥.rec (n p)

    -- どの呼び出し側とも矛盾しない条件は、関数のグラフである。
    consistent-callee :
      Σ[ f ∈ Callee ] ((i : (β : L) → I β) (o : (α : L) → O α) → R i o ≃ graph f i o)
    consistent-callee = f , λ i o → propBiimpl→Equiv
      (fibre-prop sO (isContr→isProp (answer i)) o)
      (isPropΠ λ α → Discrete→isSet (dO α) _ _)
      (λ r α → sym (sound r α) ∙ sym (local α _ i (extend-agree α i)))
      (λ h → subst (R i) (funExt λ α → sym (h α ∙ local α _ i (extend-agree α i)))
        (answer i .fst .snd))
      where
      f : Callee
      f α i = F (extend α i) α

-- 参照を含む型。`val A` は、等しさの決定できる、空でない型 `A` の値である。
-- `mut γ T` は、ライフタイム `γ` の可変借用で、中身の型が `T` である。
data RefTy (L : Type) : Type₁ where
  val : (A : Type) → Discrete A → A → RefTy L
  _⊗_ : RefTy L → RefTy L → RefTy L
  mut : L → RefTy L → RefTy L

module _ {L : Type} (dL : Discrete L) where

  private
    at : ∀ {ℓ} {A : Type ℓ} {α β : L} → Dec (α ≡ β) → A → A → A
    at (yes _) a _ = a
    at (no _) _ b = b

  -- 型 `T` の値を `α` に渡すとき、渡す側は `β` に `gives T α β` の値を渡し、
  -- 受け取る側は `β` に `owes T α β` の値を返す。
  -- 可変借用 `mut γ T` を渡すとは、`T` の値を今渡し、`γ` に `T` の値を返してもらうことである。
  -- 返してもらうときは、渡す側と受け取る側が入れ替わる。
  -- 中身の `T` が借用を持つなら、そのライフタイムは `γ` より後に終わるものとする。
  gives owes : RefTy L → L → L → Type
  gives (val A _ _) α β = at (dL α β) A Unit
  gives (T ⊗ U) α β = gives T α β × gives U α β
  gives (mut γ T) α β = gives T α β × owes T γ β
  owes (val _ _ _) _ _ = Unit
  owes (T ⊗ U) α β = owes T α β × owes U α β
  owes (mut γ T) α β = owes T α β × gives T γ β

  private
    gives-discrete : ∀ T α β → Discrete (gives T α β)
    owes-discrete : ∀ T α β → Discrete (owes T α β)
    gives-discrete (val _ dA _) α β with dL α β
    ... | yes _ = dA
    ... | no _ = λ _ _ → yes refl
    gives-discrete (T ⊗ U) α β = discreteΣ (gives-discrete T α β) λ _ → gives-discrete U α β
    gives-discrete (mut γ T) α β = discreteΣ (gives-discrete T α β) λ _ → owes-discrete T γ β
    owes-discrete (val _ _ _) _ _ _ _ = yes refl
    owes-discrete (T ⊗ U) α β = discreteΣ (owes-discrete T α β) λ _ → owes-discrete U α β
    owes-discrete (mut γ T) α β = discreteΣ (owes-discrete T α β) λ _ → gives-discrete T γ β

    gives-any : ∀ T α β → gives T α β
    owes-any : ∀ T α β → owes T α β
    gives-any (val _ _ a) α β with dL α β
    ... | yes _ = a
    ... | no _ = tt
    gives-any (T ⊗ U) α β = gives-any T α β , gives-any U α β
    gives-any (mut γ T) α β = gives-any T α β , owes-any T γ β
    owes-any (val _ _ _) _ _ = tt
    owes-any (T ⊗ U) α β = owes-any T α β , owes-any U α β
    owes-any (mut γ T) α β = owes-any T α β , gives-any T γ β

  -- `T` を受け取って `U` を返す関数を `now` に呼び出すときの、渡す値と返す値。
  In Out : L → RefTy L → RefTy L → L → Type
  In now T U β = gives T now β × owes U now β
  Out now T U α = owes T now α × gives U now α

  -- 参照の型で書いたどの関数でも、矛盾しない予言の関係は、後方関数の組である。
  prophecy-backward :
    (_≤_ : L → L → Type) → ((β α : L) → Dec (β ≤ α)) → (now : L) (T U : RefTy L) →
    {R : ((β : L) → In now T U β) → ((α : L) → Out now T U α) → Type} →
    Consistent _≤_ (In now T U) (Out now T U) R →
    Σ[ f ∈ Callee _≤_ (In now T U) (Out now T U) ] (∀ i o → R i o ≃ graph _≤_ _ _ f i o)
  prophecy-backward _≤_ _≤?_ now T U = consistent-callee _≤_ _ _ _≤?_
    (λ α → discreteΣ (owes-discrete T now α) λ _ → gives-discrete U now α)
    (λ β → gives-any T now β , owes-any U now β)

-- 読み替えの確認。`0` に呼び出し、ライフタイム `1` と `2` がこの順に終わるとする。
module _ (A : Type) (dA : Discrete A) (a : A) where
  private
    X : RefTy ℕ
    X = val A dA a

    I₁ O₁ I₂ O₂ : ℕ → Type
    I₁ = In discreteℕ 0 (mut 1 X) (mut 1 X)
    O₁ = Out discreteℕ 0 (mut 1 X) (mut 1 X)
    I₂ = In discreteℕ 0 (mut 1 (mut 2 X)) X
    O₂ = Out discreteℕ 0 (mut 1 (mut 2 X)) X

    -- 参照を受け取って参照を返す関数。
    -- `0` に受け取った参照の今の中身を渡され、返す参照の今の中身を返す。
    -- `1` に返した参照の最後の中身を渡され、受け取った参照の最後の中身を返す。
    -- 後方関数の組は、`A → A` と `A → A → A` の組、つまりレンズになる。
    _ : (I₁ 0 ≡ (A × Unit) × (Unit × Unit)) × (O₁ 0 ≡ (Unit × Unit) × (A × Unit))
    _ = refl , refl
    _ : (I₁ 1 ≡ (Unit × Unit) × (Unit × A)) × (O₁ 1 ≡ (Unit × A) × (Unit × Unit))
    _ = refl , refl

    -- 借用を中身に持つ借用を受け取る関数。内側の参照は、差し替えられることがある。
    -- `1` に、最後に入っている内側の参照の、そのときの中身を返す。
    -- `2` に、その参照の最後の中身を渡され、はじめに入っていた内側の参照の最後の中身を返す。
    _ : (I₂ 0 ≡ ((A × Unit) × (Unit × Unit)) × Unit) × (O₂ 0 ≡ ((Unit × Unit) × (Unit × Unit)) × A)
    _ = refl , refl
    _ : O₂ 1 ≡ ((Unit × Unit) × (A × Unit)) × Unit
    _ = refl
    _ : (I₂ 2 ≡ ((Unit × Unit) × (Unit × A)) × Unit) × (O₂ 2 ≡ ((Unit × A) × (Unit × Unit)) × Unit)
    _ = refl , refl
