-- 依存する対を持つ型付け
--
-- 足場の言語の項 `Tm`、手続き `Cmd`、機械は変えずに、型付けだけを、型が純粋な値に依存するものに替える。
-- 型は、意味としての型 `Sem` (純粋な値の型と表現関係の組) である。
-- 文脈 `Ctx` は、前の変数の純粋な値に依存する型の並びである。
-- 文脈には、機械の環境に現れない変数 (`_▹ᵍ_`) も置ける。型が依存してよいが、プログラムは使えない。
-- 型も、この変数も、機械には現れない。項は型の注釈を持たないので、はじめから消えている。
--
-- 型付け `HasTypeD Γ u e P` は、項 `e` が、文脈 `Γ` のうち `u` の変数を消費して、
-- 型 `P γ .ty` の純粋な値 `P γ .val` を計算することを表す。
-- 型と純粋な値は、組 `Typed` にして、型付けの添字に書く。純粋な意味を、導出の上の再帰にはしない。
-- 手続きの型付け `HasCmdD Γ u P c P' Q` は、場所の型と中身を、借りたときの `P` と、返したときの `P'` に分けて書く。
-- 借りたときの型と、返したときの型は、違ってよい。
--
-- このモジュールは、定義と、適合性の予想の型 (`Adequate`、`AdequateCmd`) を置く。
module SankhataTheory.DependentTyping where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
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

-- 型と、その型の純粋な値の組。
record Typed : Type₁ where
  constructor _∋_
  field
    ty : Sem
    val : ty .Pure

open Typed public

infix 2 _∋_

-- 機械の値が、型 `P .ty` の値 `P .val` を表す。
rep : Typed → Val → HProp Val
rep P = P .ty .Rep (P .val)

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
⟪ Γ ▹ᵍ G ⟫ = Σ[ γ ∈ ⟪ Γ ⟫ ] G γ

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
  ghost : {G : ⟪ Γ ⟫ → Type} → SplitD Γ u u₁ u₂ → SplitD (Γ ▹ᵍ G) u u₁ u₂

-- 所有する変数が、どれも `CopyS` の型である。
data DiscardD : (Γ : Ctx) → Usage → Type₁ where
  nil : DiscardD ◇ []
  skip : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u → DiscardD (Γ ▹ S) (false ∷ u)
  copy : {S : ⟪ Γ ⟫ → Sem} → (∀ γ → CopyS (S γ)) → DiscardD Γ u → DiscardD (Γ ▹ S) (true ∷ u)
  ghost : {G : ⟪ Γ ⟫ → Type} → DiscardD Γ u → DiscardD (Γ ▹ᵍ G) u

-- 型 `S` の変数を使わずに通り過ぎてよい。所有していないか、`CopyS` の型である。
DroppableD : (Γ : Ctx) → Bool → (⟪ Γ ⟫ → Sem) → Type
DroppableD Γ false _ = Unit
DroppableD Γ true S = ∀ γ → CopyS (S γ)

-- 添字 `i` の変数を使う。型と純粋な値は `P` で、純粋な値は、環境からの射影である。
-- 添字は、プログラムの変数だけを数える。
data VarD : (Γ : Ctx) → Usage → ℕ → (⟪ Γ ⟫ → Typed) → Type₁ where
  here : {S : ⟪ Γ ⟫ → Sem} → DiscardD Γ u →
    VarD (Γ ▹ S) (true ∷ u) 0 (λ γ → S (γ .fst) ∋ γ .snd)
  there : {S : ⟪ Γ ⟫ → Sem} {P : ⟪ Γ ⟫ → Typed} → DroppableD Γ o S → VarD Γ u i P →
    VarD (Γ ▹ S) (o ∷ u) (suc i) (λ γ → P (γ .fst))
  ghost : {G : ⟪ Γ ⟫ → Type} {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P →
    VarD (Γ ▹ᵍ G) u i (λ γ → P (γ .fst))

-- 和の値で分ける。枝は、値が `inl x` か `inr y` に等しいことの証明を受け取る。
split : ∀ {ℓ} {Z : Type ℓ} (v : X ⊎ Y) → ((x : X) → v ≡ inl x → Z) → ((y : Y) → v ≡ inr y → Z) → Z
split (inl x) k₁ _ = k₁ x refl
split (inr y) _ k₂ = k₂ y refl

-- 型付け

-- 型付けの導出。`HasTypeD Γ u e P` は、項 `e` が、`u` の変数を消費して、
-- 型 `P γ .ty` の純粋な値 `P γ .val` を計算することを表す。
data HasTypeD (Γ : Ctx) (u : Usage) : Tm → (⟪ Γ ⟫ → Typed) → Type₁

-- 借りた場所を使う手続きの型付け。
-- `HasCmdD Γ u P c P' Q` は、型 `P γ .ty` の値 `P γ .val` がある場所を借りた手続き `c` が、`u` の変数を消費して、
-- 場所に型 `P' γ .ty` の値 `P' γ .val` を残し、型 `Q γ .ty` の値 `Q γ .val` を返すことを表す。
-- 借りたときの場所の型と、返したときの場所の型は、違ってよい。
data HasCmdD (Γ : Ctx) (u : Usage) :
  (⟪ Γ ⟫ → Typed) → Cmd → (⟪ Γ ⟫ → Typed) → (⟪ Γ ⟫ → Typed) → Type₁

data HasTypeD Γ u where
  var : {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P → HasTypeD Γ u (var i) P
  lit : DiscardD Γ u → HasTypeD Γ u (lit n) (λ _ → ⌜ u64 ⌝ ∋ n)
  binop : {f₁ f₂ : ⟪ Γ ⟫ → Word64} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → ⌜ u64 ⌝ ∋ f₁ γ) → HasTypeD Γ u₂ e₂ (λ γ → ⌜ u64 ⌝ ∋ f₂ γ) →
    HasTypeD Γ u (binop op e₁ e₂) (λ γ → ⌜ u64 ⌝ ∋ eval op (f₁ γ) (f₂ γ))
  -- 第二成分の型は、第一成分の純粋な値で決まる。
  pair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {f₂ : (γ : ⟪ Γ ⟫) → B γ (f₁ γ) .Pure} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → A γ ∋ f₁ γ) → HasTypeD Γ u₂ e₂ (λ γ → B γ (f₁ γ) ∋ f₂ γ) →
    HasTypeD Γ u (pair e₁ e₂) (λ γ → (A γ ▸ B γ) ∋ (f₁ γ , f₂ γ))
  -- 本体の文脈では、第二成分の変数の型が、第一成分の変数の純粋な値に依存する。
  letPair : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {f : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure}
    {Q : ⟪ Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd)) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ (λ γ → (A γ ▸ B γ) ∋ f γ) →
    HasTypeD (Γ ▹ A ▹ (λ γ → B (γ .fst) (γ .snd))) (true ∷ true ∷ u₂) e₂ Q →
    HasTypeD Γ u (letPair e₁ e₂) (λ γ → Q ((γ , f γ .fst) , f γ .snd))
  inl : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} → HasTypeD Γ u e (λ γ → A γ ∋ f γ) →
    HasTypeD Γ u (inl e) (λ γ → (A γ ⊕ B γ) ∋ inl (f γ))
  inr : {A B : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → B γ .Pure} → HasTypeD Γ u e (λ γ → B γ ∋ f γ) →
    HasTypeD Γ u (inr e) (λ γ → (A γ ⊕ B γ) ∋ inr (f γ))
  -- 枝の文脈には、和の純粋な値が `inl x` か `inr y` に等しいことが、証明の層の変数として入る。
  -- 二つの枝の型は、違ってよい。結果の型と純粋な値は、和の純粋な値で分けて決まる。
  case : {A B : ⟪ Γ ⟫ → Sem} {s : (γ : ⟪ Γ ⟫) → (A γ ⊕ B γ) .Pure}
    {Q₁ : ⟪ Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd)) ⟫ → Typed}
    {Q₂ : ⟪ Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd)) ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e (λ γ → (A γ ⊕ B γ) ∋ s γ) →
    HasTypeD (Γ ▹ A ▹ᵍ (λ γ → s (γ .fst) ≡ inl (γ .snd))) (true ∷ u₂) e₁ Q₁ →
    HasTypeD (Γ ▹ B ▹ᵍ (λ γ → s (γ .fst) ≡ inr (γ .snd))) (true ∷ u₂) e₂ Q₂ →
    HasTypeD Γ u (case e e₁ e₂)
      (λ γ → split (s γ) (λ x p → Q₁ ((γ , x) , p)) (λ y p → Q₂ ((γ , y) , p)))
  letIn : {P : ⟪ Γ ⟫ → Typed} {Q : ⟪ Γ ▹ (λ γ → P γ .ty) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasTypeD Γ u₁ e₁ P → HasTypeD (Γ ▹ (λ γ → P γ .ty)) (true ∷ u₂) e₂ Q →
    HasTypeD Γ u (letIn e₁ e₂) (λ γ → Q (γ , P γ .val))
  alloc : {P : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P →
    HasTypeD Γ u (alloc e) (λ γ → Own (P γ .ty) ∋ P γ .val)
  free : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} →
    HasTypeD Γ u e (λ γ → Own (A γ) ∋ f γ) → HasTypeD Γ u (free e) (λ γ → A γ ∋ f γ)
  -- 新しい中身の型は、古い中身の型と違ってよい。
  replace : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} {Q : ⟪ Γ ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e₁ (λ γ → Own (A γ) ∋ f γ) → HasTypeD Γ u₂ e₂ Q →
    HasTypeD Γ u (replace e₁ e₂) (λ γ → (Own (Q γ .ty) ▸ λ _ → A γ) ∋ (Q γ .val , f γ))
  -- 手続きに貸す場所の中身は、`e` の純粋な値である。
  -- 返ってきた領域の中身の型は、手続きが返したときの場所の型である。
  borrow : {A : ⟪ Γ ⟫ → Sem} {f : (γ : ⟪ Γ ⟫) → A γ .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    SplitD Γ u u₁ u₂ → HasTypeD Γ u₁ e (λ γ → Own (A γ) ∋ f γ) →
    HasCmdD Γ u₂ (λ γ → A γ ∋ f γ) c P' Q →
    HasTypeD Γ u (borrow e c) (λ γ → (Own (P' γ .ty) ▸ λ _ → Q γ .ty) ∋ (P' γ .val , Q γ .val))
  -- 読み替え。同じ機械の値と断片が、型 `P' γ .ty` の値 `P' γ .val` も表すなら、型と値を `P'` に替えてよい。
  -- 条件は、項が実際に計算する値についてだけ要る。
  sub : {P P' : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P → (∀ γ {w} → rep (P γ) w ⊢ rep (P' γ) w) →
    HasTypeD Γ u e P'

data HasCmdD Γ u where
  -- 場所の中身を、`e` の値と取り替える。新しい中身の型は、古い中身の型と違ってよい。
  exchange : {P Q : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e Q → HasCmdD Γ u P (exchange e) Q P
  ret : {P Q : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e Q → HasCmdD Γ u P (ret e) P Q
  -- `c₂` は、`c₁` が返したときの場所を借りる。`c₁` の結果は、`c₂` の文脈の変数になる。
  seq : {P P₁ S : ⟪ Γ ⟫ → Typed} {P₂ Q : ⟪ Γ ▹ (λ γ → S γ .ty) ⟫ → Typed} → SplitD Γ u u₁ u₂ →
    HasCmdD Γ u₁ P c₁ P₁ S →
    HasCmdD (Γ ▹ (λ γ → S γ .ty)) (true ∷ u₂) (λ γ → P₁ (γ .fst)) c₂ P₂ Q →
    HasCmdD Γ u P (seq c₁ c₂) (λ γ → P₂ (γ , S γ .val)) (λ γ → Q (γ , S γ .val))
  -- 添字を貸す。返したときの対は、依存しない対である。
  -- 第二成分は、もとの添字 `v γ .fst` で決まる型の値のままである。
  onFst : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P' Q →
    HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onFst c)
      (λ γ → (P' γ .ty ▸ λ _ → B γ (v γ .fst)) ∋ (P' γ .val , v γ .snd)) Q
  -- 第二成分を貸す。その型は、第一成分の純粋な値 `v γ .fst` で決まる。
  onSnd : {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → B γ (v γ .fst) ∋ v γ .snd) c P' Q →
    HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onSnd c)
      (λ γ → (A γ ▸ λ _ → P' γ .ty) ∋ (v γ .fst , P' γ .val)) Q
  onOwn : {A : ⟪ Γ ⟫ → Sem} {x : (γ : ⟪ Γ ⟫) → A γ .Pure} {P' Q : ⟪ Γ ⟫ → Typed} →
    HasCmdD Γ u (λ γ → A γ ∋ x γ) c P' Q →
    HasCmdD Γ u (λ γ → Own (A γ) ∋ x γ) (onOwn c) (λ γ → Own (P' γ .ty) ∋ P' γ .val) Q
  -- 枝の文脈には、和の中身と、場所の値がその `inl` か `inr` に等しいことの証明が、
  -- 証明の層の変数として入る。動かなかった側の型は、もとのままである。
  onSum : {A B : ⟪ Γ ⟫ → Sem} {s : (γ : ⟪ Γ ⟫) → (A γ ⊕ B γ) .Pure}
    {P₁ Q₁ : ⟪ Γ ▹ᵍ (λ γ → Σ[ x ∈ A γ .Pure ] s γ ≡ inl x) ⟫ → Typed}
    {P₂ Q₂ : ⟪ Γ ▹ᵍ (λ γ → Σ[ y ∈ B γ .Pure ] s γ ≡ inr y) ⟫ → Typed} →
    HasCmdD (Γ ▹ᵍ (λ γ → Σ[ x ∈ A γ .Pure ] s γ ≡ inl x)) u
      (λ γ → A (γ .fst) ∋ γ .snd .fst) c₁ P₁ Q₁ →
    HasCmdD (Γ ▹ᵍ (λ γ → Σ[ y ∈ B γ .Pure ] s γ ≡ inr y)) u
      (λ γ → B (γ .fst) ∋ γ .snd .fst) c₂ P₂ Q₂ →
    HasCmdD Γ u (λ γ → (A γ ⊕ B γ) ∋ s γ) (onSum c₁ c₂)
      (λ γ → split (s γ)
        (λ x p → (P₁ (γ , x , p) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , p) .val))
        (λ y p → (A γ ⊕ P₂ (γ , y , p) .ty) ∋ inr (P₂ (γ , y , p) .val)))
      (λ γ → split (s γ) (λ x p → Q₁ (γ , x , p)) (λ y p → Q₂ (γ , y , p)))
  -- 返したときの場所と、結果の読み替え。条件は、手続きが実際に残す値と返す値についてだけ要る。
  post : {P P' P″ Q Q' : ⟪ Γ ⟫ → Typed} → HasCmdD Γ u P c P' Q →
    (∀ γ {w} → rep (P' γ) w ⊢ rep (P″ γ) w) → (∀ γ {w} → rep (Q γ) w ⊢ rep (Q' γ) w) →
    HasCmdD Γ u P c P″ Q'
  -- 借りたときの場所の読み替え。条件は、場所に実際にある値についてだけ要る。
  pre : {P₀ P P' Q : ⟪ Γ ⟫ → Typed} → (∀ γ {w} → rep (P₀ γ) w ⊢ rep (P γ) w) →
    HasCmdD Γ u P c P' Q → HasCmdD Γ u P₀ c P' Q

-- 確保の回数。導出と、純粋な値の環境だけで決まる。
allocsD : {P : ⟪ Γ ⟫ → Typed} → HasTypeD Γ u e P → ⟪ Γ ⟫ → ℕ

allocsCmdD : {P P' Q : ⟪ Γ ⟫ → Typed} → HasCmdD Γ u P c P' Q → ⟪ Γ ⟫ → ℕ

allocsD (var _) _ = 0
allocsD (lit _) _ = 0
allocsD (binop _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (pair _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (letPair {f = f} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ ((γ , f γ .fst) , f γ .snd)
allocsD (inl d) γ = allocsD d γ
allocsD (inr d) γ = allocsD d γ
allocsD (case {s = s} _ d d₁ d₂) γ =
  allocsD d γ + split (s γ) (λ x p → allocsD d₁ ((γ , x) , p)) (λ y p → allocsD d₂ ((γ , y) , p))
allocsD (letIn {P = P} _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ (γ , P γ .val)
allocsD (alloc d) γ = suc (allocsD d γ)
allocsD (free d) γ = allocsD d γ
allocsD (replace _ d₁ d₂) γ = allocsD d₁ γ + allocsD d₂ γ
allocsD (borrow _ d c) γ = allocsD d γ + allocsCmdD c γ
allocsD (sub d _) γ = allocsD d γ

allocsCmdD (exchange d) γ = allocsD d γ
allocsCmdD (ret d) γ = allocsD d γ
allocsCmdD (seq {S = S} _ c₁ c₂) γ = allocsCmdD c₁ γ + allocsCmdD c₂ (γ , S γ .val)
allocsCmdD (onFst c) γ = allocsCmdD c γ
allocsCmdD (onSnd c) γ = allocsCmdD c γ
allocsCmdD (onOwn c) γ = allocsCmdD c γ
allocsCmdD (onSum {s = s} c₁ c₂) γ =
  split (s γ) (λ x p → allocsCmdD c₁ (γ , x , p)) (λ y p → allocsCmdD c₂ (γ , y , p))
allocsCmdD (post c _ _) γ = allocsCmdD c γ
allocsCmdD (pre _ c) γ = allocsCmdD c γ

-- 環境の表現関係。断片を所有するのは、プログラムの変数のうち、`u` が `true` のものだけである。
-- 証明の層だけにある変数は、機械の環境 `ρ` にも、使用 `u` にも現れない。
REnvD : (Γ : Ctx) → Usage → ⟪ Γ ⟫ → List Val → HProp Val
REnvD ◇ [] _ [] = emp
REnvD (Γ ▹ S) (true ∷ u) (γ , x) (w ∷ ρ) = S γ .Rep x w ∗ REnvD Γ u γ ρ
REnvD (Γ ▹ S) (false ∷ u) (γ , _) (_ ∷ ρ) = REnvD Γ u γ ρ
REnvD (Γ ▹ᵍ G) u (γ , _) ρ = REnvD Γ u γ ρ
REnvD _ _ _ _ = λ _ → ⊥

-- 予想。機械の計算についての主張で、割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  -- 項の適合性。型の付いた項を機械で動かすと、環境の断片を消費して、エラーなく停止し、
  -- 結果が、型付けに書いた純粋な値 `P γ .val` を、型 `P γ .ty` の値として表す。
  -- 確保の回数は `allocsD d γ` である。
  Adequate : Type₁
  Adequate = ∀ {Γ u e} {P : ⟪ Γ ⟫ → Typed} (d : HasTypeD Γ u e P) (γ : ⟪ Γ ⟫) (ρ : List Val) →
    CountedTriple (allocsD d γ) (REnvD Γ u γ ρ) (run e ρ) (rep (P γ))

  -- 手続きの適合性。型の付いた手続きは、型 `P γ .ty` の値 `P γ .val` がある場所を、
  -- 型 `P' γ .ty` の値 `P' γ .val` に書き換え、型 `Q γ .ty` の値 `Q γ .val` を表す結果を作る。
  -- 確保の回数は `allocsCmdD d γ` である。
  AdequateCmd : Type₁
  AdequateCmd = ∀ {Γ u c o} {P P' Q : ⟪ Γ ⟫ → Typed} (d : HasCmdD Γ u P c P' Q) (γ : ⟪ Γ ⟫)
    (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ) (At p C (P γ .ty) (P γ .val) ∗ REnvD Γ u γ ρ)
      (runCmd c (p , o) ρ) (λ r → At p C (P' γ .ty) (P' γ .val) ∗ rep (Q γ) r)
