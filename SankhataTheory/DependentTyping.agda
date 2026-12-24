-- 依存する対を持つ型付け
--
-- 下書きである。まだ検査が通らないので、`SankhataTheory.agda` からは import していない。
-- 手続きの型付けの導出で場合分けする関数 (`allocsCmdD`) の所で、検査が終わらない。
--
-- 足場の言語の項 `Tm`、手続き `Cmd`、機械は変えずに、型付けだけを、型が純粋な値に依存するものに替える。
-- 型は、意味としての型 `Sem` (純粋な値の型と表現関係の組) である。
-- 文脈 `Ctx` は、前の変数の純粋な値に依存する型の並びである。
-- 文脈には、機械の環境に現れない変数 (`_▹ᵍ_`) も置ける。型が依存してよいが、プログラムは使えない。
-- 型も、この変数も、機械には現れない。項は型の注釈を持たないので、はじめから消えている。
--
-- 型付け `HasTypeD Γ u e T f` は、項 `e` が、文脈 `Γ` のうち `u` の変数を消費して、型 `T` を持ち、
-- 純粋な関数 `f` を計算することを表す。純粋な意味は、導出の上の再帰ではなく、型付けの添字に書く。
-- 手続きの型付け `HasCmdD Γ u A c A' T f` は、場所の型を、借りたときの型 `A` と、返したときの型 `A'` に分けて書く。
-- `A'` と結果の型 `T` は、借りたときの場所の純粋な値に依存してよい。
--
-- このモジュールは、定義と、予想の型を置く。
-- 予想は、適合性 (`Adequate`、`AdequateCmd`)、添字を書き換える手続きの規則 (`RewriteIndex`)、
-- 条件を落とした規則 (`NaiveRewrite`) である。
module SankhataTheory.DependentTyping where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At)

private variable
  X Y : Type
  h : Heap Val

-- 意味としての型の、和と領域

-- 機械の和。
data Sum (P : X → Val → HProp Val) (Q : Y → Val → HProp Val) : X ⊎ Y → Val → HProp Val where
  inl : ∀ {x w} → P x w h → Sum P Q (inl x) (inl w) h
  inr : ∀ {y w} → Q y w h → Sum P Q (inr y) (inr w) h

infixr 3 _⊕_

-- 和の型。
_⊕_ : Sem → Sem → Sem
(A ⊕ B) .Pure = A .Pure ⊎ B .Pure
(A ⊕ B) .Rep = Sum (A .Rep) (B .Rep)

-- 領域を一つ所有し、その中身が `P` を満たす。
data Owned (P : Val → HProp Val) : Val → HProp Val where
  own : ∀ {p w} → (p ↦ w ∗ P w) h → Owned P (addr p) h

-- ヒープ上の領域を一意に所有する型。純粋な値は、中身の純粋な値である。
Own : Sem → Sem
Own A .Pure = A .Pure
Own A .Rep x = Owned (A .Rep x)

-- 複製も破棄も暗黙にできる型。どの値の表現も、ヒープを所有しない。
CopyS : Sem → Type
CopyS A = ∀ {x w} → A .Rep x w ⊢ emp

-- 文脈

data Ctx : Type₁

-- 文脈の、純粋な値の環境の型。
⟪_⟫ : Ctx → Type

infixl 5 _▹_ _▹ᵍ_

-- 文脈。あとの変数の型は、前の変数の純粋な値に依存してよい。
data Ctx where
  ◇ : Ctx
  -- プログラムの変数。機械の環境に、値を一つ持つ。
  _▹_ : (Γ : Ctx) → (⟪ Γ ⟫ → Sem) → Ctx
  -- 証明の層だけにある変数。機械の環境には現れない。
  _▹ᵍ_ : (Γ : Ctx) → (⟪ Γ ⟫ → Type) → Ctx

⟪ ◇ ⟫ = Unit
⟪ Γ ▹ S ⟫ = Σ[ γ ∈ ⟪ Γ ⟫ ] S γ .Pure
⟪ Γ ▹ᵍ P ⟫ = Σ[ γ ∈ ⟪ Γ ⟫ ] P γ

private variable
  Γ : Ctx
  u u₁ u₂ : Usage
  o : Bool
  i : ℕ
  n : Word64
  op : BinOp
  e e₁ e₂ : Tm
  c c₁ c₂ : Cmd

-- 所有する変数 `u` を、`u₁` と `u₂` に分ける。使用の並びは、プログラムの変数だけに対応する。
data SplitD : (Γ : Ctx) → Usage → Usage → Usage → Type₁ where
  nil : SplitD ◇ [] [] []
  left : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (true ∷ u₁) (false ∷ u₂)
  right : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (false ∷ u₁) (true ∷ u₂)
  both : {S : ⟪ Γ ⟫ → Sem} → (∀ γ → CopyS (S γ)) → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (true ∷ u) (true ∷ u₁) (true ∷ u₂)
  skip : {S : ⟪ Γ ⟫ → Sem} → SplitD Γ u u₁ u₂ →
    SplitD (Γ ▹ S) (false ∷ u) (false ∷ u₁) (false ∷ u₂)
  ghost : {P : ⟪ Γ ⟫ → Type} → SplitD Γ u u₁ u₂ → SplitD (Γ ▹ᵍ P) u u₁ u₂

-- 所有する変数が、どれも `CopyS` の型である。
data DiscardD : (Γ : Ctx) → Usage → Type₁ where
  nil : DiscardD ◇ []
  skip : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u → DiscardD (Γ ▹ S) (false ∷ u)
  copy : {S : ⟪ Γ ⟫ → Sem} → (∀ γ → CopyS (S γ)) → DiscardD Γ u → DiscardD (Γ ▹ S) (true ∷ u)
  ghost : {P : ⟪ Γ ⟫ → Type} → DiscardD Γ u → DiscardD (Γ ▹ᵍ P) u

-- 型 `S` の変数を使わずに通り過ぎてよい。
DroppableD : Bool → (⟪ Γ ⟫ → Sem) → Type
DroppableD false _ = Unit
DroppableD true S = ∀ γ → CopyS (S γ)

-- 添字 `i` の変数を使う。型は `T` で、純粋な値は、環境からの射影 `f` である。
data VarD : (Γ : Ctx) → Usage → ℕ → (T : ⟪ Γ ⟫ → Sem) → ((γ : ⟪ Γ ⟫) → T γ .Pure) → Type₁ where
  here : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u →
    VarD (Γ ▹ S) (true ∷ u) 0 (λ γ → S (γ .fst)) (λ γ → γ .snd)
  there : {S T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} → DroppableD o S → VarD Γ u i T f →
    VarD (Γ ▹ S) (o ∷ u) (suc i) (λ γ → T (γ .fst)) (λ γ → f (γ .fst))
  ghost : {P : ⟪ Γ ⟫ → Type} {T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} → VarD Γ u i T f →
    VarD (Γ ▹ᵍ P) u i (λ γ → T (γ .fst)) (λ γ → f (γ .fst))

-- 和の値で分ける。枝は、値が `inl x` か `inr y` に等しいことの証明を受け取る。
split : {Z : Type} (v : X ⊎ Y) → ((x : X) → v ≡ inl x → Z) → ((y : Y) → v ≡ inr y → Z) → Z
split (inl x) k₁ _ = k₁ x refl
split (inr y) _ k₂ = k₂ y refl

-- 型付け

-- 型付けの導出。`HasTypeD Γ u e T f` は、項 `e` が、`u` の変数を消費して、型 `T γ` を持ち、
-- 純粋な値 `f γ` を計算することを表す。
data HasTypeD : (Γ : Ctx) → Usage → Tm → (T : ⟪ Γ ⟫ → Sem) → ((γ : ⟪ Γ ⟫) → T γ .Pure) → Type₁

-- 借りた場所を使う手続きの型付け。
-- `HasCmdD Γ u A c A' T f` は、型 `A γ` の値 `x` がある場所を借りた手続き `c` が、`u` の変数を消費して、
-- 場所に型 `A' γ x` の値 `f γ x .fst` を残し、型 `T γ x` の値 `f γ x .snd` を返すことを表す。
data HasCmdD : (Γ : Ctx) → Usage → (A : ⟪ Γ ⟫ → Sem) → Cmd →
  (A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem) →
  ((γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure) → Type₁

data HasTypeD where
  var : {T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} → VarD Γ u i T f → HasTypeD Γ u (var i) T f
  lit : DiscardD Γ u → HasTypeD Γ u (lit n) (λ _ → ⌜ u64 ⌝) (λ _ → n)
  binop : {f₁ f₂ : ⟪ Γ ⟫ → Word64} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ _ → ⌜ u64 ⌝) f₁ → HasTypeD Γ u₂ e₂ (λ _ → ⌜ u64 ⌝) f₂ →
    HasTypeD Γ u (binop op e₁ e₂) (λ _ → ⌜ u64 ⌝) (λ γ → eval op (f₁ γ) (f₂ γ))
  -- 第二成分の型は、第一成分の純粋な値で決まる。
  pair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {f₂ : (γ : ⟪ Γ ⟫) → B γ (f₁ γ) .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ A f₁ → HasTypeD Γ u₂ e₂ (λ γ → B γ (f₁ γ)) f₂ →
    HasTypeD Γ u (pair e₁ e₂) (λ γ → A γ ▸ B γ) (λ γ → f₁ γ , f₂ γ)
  -- 本体の文脈では、第二成分の変数の型が、第一成分の変数の純粋な値に依存する。
  letPair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure}
    {T : ⟪ Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd)) ⟫ → Sem}
    {f₂ : (γ : ⟪ Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd)) ⟫) → T γ .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → A γ ▸ B γ) f₁ →
    HasTypeD (Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd))) (true ∷ true ∷ u₂) e₂ T f₂ →
    HasTypeD Γ u (letPair e₁ e₂) (λ γ → T ((γ , f₁ γ .fst) , f₁ γ .snd))
      (λ γ → f₂ ((γ , f₁ γ .fst) , f₁ γ .snd))
  inl : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} → HasTypeD Γ u e A f →
    HasTypeD Γ u (inl e) (λ γ → A γ ⊕ B γ) (λ γ → inl (f γ))
  inr : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → B γ .Pure} → HasTypeD Γ u e B f →
    HasTypeD Γ u (inr e) (λ γ → A γ ⊕ B γ) (λ γ → inr (f γ))
  -- 枝の文脈には、和の純粋な値が `inl x` か `inr y` に等しいことが、証明の層の変数として入る。
  case : {A B T : ⟪ Γ ⟫ → Sem} {s : (γ : ⟪ Γ ⟫) → (A γ ⊕ B γ) .Pure}
    {g₁ : (γ : ⟪ Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd)) ⟫) → T (γ .fst .fst) .Pure}
    {g₂ : (γ : ⟪ Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd)) ⟫) → T (γ .fst .fst) .Pure} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e (λ γ → A γ ⊕ B γ) s →
    HasTypeD (Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd))) (true ∷ u₂) e₁
      (λ γ → T (γ .fst .fst)) g₁ →
    HasTypeD (Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd))) (true ∷ u₂) e₂
      (λ γ → T (γ .fst .fst)) g₂ →
    HasTypeD Γ u (case e e₁ e₂) T
      (λ γ → split (s γ) (λ x p → g₁ ((γ , x) , p)) (λ y p → g₂ ((γ , y) , p)))
  letIn : {S : ⟪ Γ ⟫ → Sem} {f₁ : (γ : ⟪ Γ ⟫) → S γ .Pure} {T : ⟪ Γ ▹ S ⟫ → Sem}
    {f₂ : (γ : ⟪ Γ ▹ S ⟫) → T γ .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ S f₁ → HasTypeD (Γ ▹ S) (true ∷ u₂) e₂ T f₂ →
    HasTypeD Γ u (letIn e₁ e₂) (λ γ → T (γ , f₁ γ)) (λ γ → f₂ (γ , f₁ γ))
  alloc : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} → HasTypeD Γ u e A f →
    HasTypeD Γ u (alloc e) (λ γ → Own (A γ)) f
  free : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} → HasTypeD Γ u e (λ γ → Own (A γ)) f →
    HasTypeD Γ u (free e) A f
  -- 新しい中身の型 `B` は、古い中身の型 `A` と違ってよい。
  replace : {A B : ⟪ Γ ⟫ → Sem} {f₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {f₂ : (γ : ⟪ Γ ⟫) → B γ .Pure} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e₁ (λ γ → Own (A γ)) f₁ → HasTypeD Γ u₂ e₂ B f₂ →
    HasTypeD Γ u (replace e₁ e₂) (λ γ → Own (B γ) ▸ λ _ → A γ) (λ γ → f₂ γ , f₁ γ)
  -- 返ってきた `own` の値の中身の型は、手続きが返したときの型である。
  borrow : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {g : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e (λ γ → Own (A γ)) f → HasCmdD Γ u₂ A c A' T g →
    HasTypeD Γ u (borrow e c) (λ γ → Own (A' γ (f γ)) ▸ λ _ → T γ (f γ)) (λ γ → g γ (f γ))
  -- 読み替え。同じ機械の値と断片が、型 `T'` の値 `g γ` も表すなら、型を `T'` に替えてよい。
  -- 条件は、項が実際に計算する値 `f γ` についてだけ要る。
  sub : {T T' : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} (g : (γ : ⟪ Γ ⟫) → T' γ .Pure) →
    HasTypeD Γ u e T f → (∀ γ {w} → T γ .Rep (f γ) w ⊢ T' γ .Rep (g γ) w) → HasTypeD Γ u e T' g

data HasCmdD where
  -- 新しい中身の型 `B` は、古い中身の型 `A` と違ってよい。
  exchange : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → B γ .Pure} → HasTypeD Γ u e B f →
    HasCmdD Γ u A (exchange e) (λ γ _ → B γ) (λ γ _ → A γ) (λ γ x → f γ , x)
  ret : {A T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} → HasTypeD Γ u e T f →
    HasCmdD Γ u A (ret e) (λ γ _ → A γ) (λ γ _ → T γ) (λ γ x → x , f γ)
  -- `c₂` の文脈には、借りたときの場所の純粋な値が、証明の層の変数として入る。
  -- `c₁` が返したときの場所の型は、その値に依存してよい。
  seq : {A : ⟪ Γ ⟫ → Sem} {A₁ S₁ : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A₁ γ x .Pure × S₁ γ x .Pure}
    {A₂ T : (γ : ⟪ Γ ▹ᵍ (λ γ → A γ .Pure) ▹ (λ γ → S₁ (γ .fst) (γ .snd)) ⟫) →
      A₁ (γ .fst .fst) (γ .fst .snd) .Pure → Sem}
    {f₂ : (γ : ⟪ Γ ▹ᵍ (λ γ → A γ .Pure) ▹ (λ γ → S₁ (γ .fst) (γ .snd)) ⟫)
      (x : A₁ (γ .fst .fst) (γ .fst .snd) .Pure) → A₂ γ x .Pure × T γ x .Pure} →
    SplitD Γ u u₁ u₂ → HasCmdD Γ u₁ A c₁ A₁ S₁ f₁ →
    HasCmdD (Γ ▹ᵍ (λ γ → A γ .Pure) ▹ (λ γ → S₁ (γ .fst) (γ .snd))) (true ∷ u₂)
      (λ γ → A₁ (γ .fst .fst) (γ .fst .snd)) c₂ A₂ T f₂ →
    HasCmdD Γ u A (seq c₁ c₂)
      (λ γ x → A₂ ((γ , x) , f₁ γ x .snd) (f₁ γ x .fst))
      (λ γ x → T ((γ , x) , f₁ γ x .snd) (f₁ γ x .fst))
      (λ γ x → f₂ ((γ , x) , f₁ γ x .snd) (f₁ γ x .fst))
  -- 添字を貸す。返したときの対は、依存しない対である。
  -- 第二成分は、もとの添字 `v .fst` で決まる型 `B γ (v .fst)` の値のままである。
  onFst : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure} → HasCmdD Γ u A c A' T f →
    HasCmdD Γ u (λ γ → A γ ▸ B γ) (onFst c)
      (λ γ v → A' γ (v .fst) ▸ λ _ → B γ (v .fst))
      (λ γ v → T γ (v .fst))
      (λ γ v → (f γ (v .fst) .fst , v .snd) , f γ (v .fst) .snd)
  -- 第二成分を貸す。`c` の文脈には、第一成分の純粋な値が、証明の層の変数として入る。
  onSnd : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {B' T : (γ : ⟪ Γ ▹ᵍ (λ γ → A γ .Pure) ⟫) → B (γ .fst) (γ .snd) .Pure → Sem}
    {f : (γ : ⟪ Γ ▹ᵍ (λ γ → A γ .Pure) ⟫) (y : B (γ .fst) (γ .snd) .Pure) →
      B' γ y .Pure × T γ y .Pure} →
    HasCmdD (Γ ▹ᵍ (λ γ → A γ .Pure)) u (λ γ → B (γ .fst) (γ .snd)) c B' T f →
    HasCmdD Γ u (λ γ → A γ ▸ B γ) (onSnd c)
      (λ γ v → A γ ▸ λ _ → B' (γ , v .fst) (v .snd))
      (λ γ v → T (γ , v .fst) (v .snd))
      (λ γ v → (v .fst , f (γ , v .fst) (v .snd) .fst) , f (γ , v .fst) (v .snd) .snd)
  onOwn : {A : ⟪ Γ ⟫ → Sem} {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure} → HasCmdD Γ u A c A' T f →
    HasCmdD Γ u (λ γ → Own (A γ)) (onOwn c) (λ γ x → Own (A' γ x)) T f
  -- 返したときの和は、動いた枝の側だけ、型が変わる。
  onSum : {A B : ⟪ Γ ⟫ → Sem} {A' T₁ : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {B' T₂ : (γ : ⟪ Γ ⟫) → B γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T₁ γ x .Pure}
    {f₂ : (γ : ⟪ Γ ⟫) (y : B γ .Pure) → B' γ y .Pure × T₂ γ y .Pure} →
    HasCmdD Γ u A c₁ A' T₁ f₁ → HasCmdD Γ u B c₂ B' T₂ f₂ →
    HasCmdD Γ u (λ γ → A γ ⊕ B γ) (onSum c₁ c₂)
      (λ γ → ⊎.rec (λ x → A' γ x ⊕ B γ) (λ y → A γ ⊕ B' γ y))
      (λ γ → ⊎.rec (T₁ γ) (T₂ γ))
      (λ γ → ⊎.elim
        {C = λ v → ⊎.rec (λ x → A' γ x ⊕ B γ) (λ y → A γ ⊕ B' γ y) v .Pure ×
          ⊎.rec (T₁ γ) (T₂ γ) v .Pure}
        (λ x → inl (f₁ γ x .fst) , f₁ γ x .snd) (λ y → inr (f₂ γ y .fst) , f₂ γ y .snd))
  -- 返したときの場所の型と、結果の型の読み替え。条件は、手続きが実際に残す値と返す値についてだけ要る。
  subCmd : {A : ⟪ Γ ⟫ → Sem} {A' T A″ T' : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure}
    (g : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A″ γ x .Pure × T' γ x .Pure) → HasCmdD Γ u A c A' T f →
    (∀ γ x {w} → A' γ x .Rep (f γ x .fst) w ⊢ A″ γ x .Rep (g γ x .fst) w) →
    (∀ γ x {w} → T γ x .Rep (f γ x .snd) w ⊢ T' γ x .Rep (g γ x .snd) w) →
    HasCmdD Γ u A c A″ T' g
  -- 借りたときの場所の型の読み替え。条件は、場所のどの値についても要る。
  pre : {A₀ A : ⟪ Γ ⟫ → Sem} {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure}
    (k : (γ : ⟪ Γ ⟫) → A₀ γ .Pure → A γ .Pure) →
    (∀ γ {x w} → A₀ γ .Rep x w ⊢ A γ .Rep (k γ x) w) → HasCmdD Γ u A c A' T f →
    HasCmdD Γ u A₀ c (λ γ x → A' γ (k γ x)) (λ γ x → T γ (k γ x)) (λ γ x → f γ (k γ x))

-- 確保の回数。導出と、純粋な値の環境だけで決まる。
allocsD : {T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure} → HasTypeD Γ u e T f → ⟪ Γ ⟫ → ℕ

allocsCmdD : {A : ⟪ Γ ⟫ → Sem} {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
  {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure} →
  HasCmdD Γ u A c A' T f → (γ : ⟪ Γ ⟫) → A γ .Pure → ℕ

allocsD (var _) _ = 0
allocsD (lit _) _ = 0
allocsD (binop _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (pair _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (letPair {f₁ = f₁} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ ((γ , f₁ γ .fst) , f₁ γ .snd)
allocsD (inl d) γ = allocsD d γ
allocsD (inr d) γ = allocsD d γ
allocsD (case {s = s} _ d d₁ d₂) γ =
  allocsD d γ + split (s γ) (λ x p → allocsD d₁ ((γ , x) , p)) (λ y p → allocsD d₂ ((γ , y) , p))
allocsD (letIn {f₁ = f₁} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ (γ , f₁ γ)
allocsD (alloc d) γ = suc (allocsD d γ)
allocsD (free d) γ = allocsD d γ
allocsD (replace _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (borrow {f = f} _ d c) γ = allocsD d γ + allocsCmdD c γ (f γ)
allocsD (sub _ d _) γ = allocsD d γ

allocsCmdD (exchange d) γ _ = allocsD d γ
allocsCmdD (ret d) γ _ = allocsD d γ
allocsCmdD (seq {f₁ = f₁} _ c₁ c₂) γ x =
  allocsCmdD c₁ γ x + allocsCmdD c₂ ((γ , x) , f₁ γ x .snd) (f₁ γ x .fst)
allocsCmdD (onFst c) γ v = allocsCmdD c γ (v .fst)
allocsCmdD (onSnd c) γ v = allocsCmdD c (γ , v .fst) (v .snd)
allocsCmdD (onOwn c) γ x = allocsCmdD c γ x
allocsCmdD (onSum c₁ c₂) γ (inl x) = allocsCmdD c₁ γ x
allocsCmdD (onSum c₁ c₂) γ (inr y) = allocsCmdD c₂ γ y
allocsCmdD (subCmd _ c _ _) γ x = allocsCmdD c γ x
allocsCmdD (pre k _ c) γ x = allocsCmdD c γ (k γ x)

-- 環境の表現関係。断片を所有するのは、プログラムの変数のうち、`u` が `true` のものだけである。
-- 証明の層だけにある変数は、機械の環境 `ρ` にも、使用 `u` にも現れない。
REnvD : (Γ : Ctx) → Usage → ⟪ Γ ⟫ → List Val → HProp Val
REnvD ◇ [] _ [] = emp
REnvD (Γ ▹ S) (true ∷ u) (γ , x) (w ∷ ρ) = S γ .Rep x w ∗ REnvD Γ u γ ρ
REnvD (Γ ▹ S) (false ∷ u) (γ , _) (_ ∷ ρ) = REnvD Γ u γ ρ
REnvD (Γ ▹ᵍ P) u (γ , _) ρ = REnvD Γ u γ ρ
REnvD _ _ _ _ = λ _ → ⊥

-- 予想。機械の計算についての主張で、割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  -- 予想 1 (項)。型の付いた項を機械で動かすと、環境の断片を消費して、エラーなく停止し、
  -- 結果が、型付けに書いた純粋な値 `f γ` を、型 `T γ` の値として表す。確保の回数は `allocsD d γ` である。
  Adequate : Type₁
  Adequate = ∀ {Γ u e} {T : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → T γ .Pure}
    (d : HasTypeD Γ u e T f) (γ : ⟪ Γ ⟫) (ρ : List Val) →
    CountedTriple (allocsD d γ) (REnvD Γ u γ ρ) (run e ρ) (T γ .Rep (f γ))

  -- 予想 1 (手続き)。型の付いた手続きは、型 `A γ` の値 `x` がある場所を、型 `A' γ x` の値 `f γ x .fst` に書き換え、
  -- 型 `T γ x` の値 `f γ x .snd` を表す結果を作る。確保の回数は `allocsCmdD d γ x` である。
  AdequateCmd : Type₁
  AdequateCmd = ∀ {Γ u c o} {A : ⟪ Γ ⟫ → Sem} {A' T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A' γ x .Pure × T γ x .Pure}
    (d : HasCmdD Γ u A c A' T f) (γ : ⟪ Γ ⟫) (x : A γ .Pure) (ρ : List Val) (p : Addr)
    (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ x) (At p C (A γ) x ∗ REnvD Γ u γ ρ) (runCmd c (p , o) ρ)
      (λ r → At p C (A' γ x) (f γ x .fst) ∗ T γ x .Rep (f γ x .snd) r)

  -- 予想 5。予想 4 の規則 (`RewriteIndex`) から、残った第二成分についての条件を落としても、健全である。
  -- つまり、添字を貸した手続きが終わると、場所は、いつでも、新しい添字の型の何かの値 `y'` との対を表す。
  NaiveRewrite : Type₁
  NaiveRewrite = ∀ {Γ u c o} {A A₁ : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {B₁ : (γ : ⟪ Γ ⟫) → A₁ γ .Pure → Sem} {T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A₁ γ .Pure × T γ x .Pure}
    (d : HasCmdD Γ u A c (λ γ _ → A₁ γ) T f) (γ : ⟪ Γ ⟫) (v : (A γ ▸ B γ) .Pure) (ρ : List Val)
    (p : Addr) (C : Val → Val) → Hole o C →
    Σ[ y' ∈ B₁ γ (f γ (v .fst) .fst) .Pure ]
      CountedTriple (allocsCmdD d γ (v .fst)) (At p C (A γ ▸ B γ) v ∗ REnvD Γ u γ ρ)
        (runCmd (onFst c) (p , o) ρ)
        (λ r → At p C (A₁ γ ▸ B₁ γ) (f γ (v .fst) .fst , y') ∗
          T γ (v .fst) .Rep (f γ (v .fst) .snd) r)

-- 予想 4。添字を書き換える手続きの規則。
-- 添字を貸した手続き `c` が、添字を型 `A₁ γ` の値に書き換えるとする。
-- 残った第二成分の表現が、新しい添字の型 `B₁ γ (f γ x .fst)` の値 `k γ x y` も表すなら、
-- `onFst c` は、対 `A γ ▸ B γ` のある場所を、対 `A₁ γ ▸ B₁ γ` のある場所に書き換える手続きとして、型が付く。
-- 返したときの型は、型付けに書いてある。条件は、手続きが実際に残す添字についてだけ要る。
RewriteIndex : Type₁
RewriteIndex = ∀ {Γ u c} {A A₁ : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
  {B₁ : (γ : ⟪ Γ ⟫) → A₁ γ .Pure → Sem} {T : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
  {f : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → A₁ γ .Pure × T γ x .Pure} →
  HasCmdD Γ u A c (λ γ _ → A₁ γ) T f →
  (k : (γ : ⟪ Γ ⟫) (x : A γ .Pure) → B γ x .Pure → B₁ γ (f γ x .fst) .Pure) →
  (∀ γ x {y w} → B γ x .Rep y w ⊢ B₁ γ (f γ x .fst) .Rep (k γ x y) w) →
  HasCmdD Γ u (λ γ → A γ ▸ B γ) (onFst c) (λ γ _ → A₁ γ ▸ B₁ γ) (λ γ v → T γ (v .fst))
    (λ γ v → (f γ (v .fst) .fst , k γ (v .fst) (v .snd)) , f γ (v .fst) .snd)
