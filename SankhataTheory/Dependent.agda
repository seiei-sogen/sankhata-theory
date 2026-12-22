-- 純粋な値に依存する型
--
-- 対象言語の型 `Ty` は、実行時の値に依存しない。
-- ここでは `Ty` を変えずに、純粋な値の型と表現関係の組 `Sem` を型として使い、
-- 第二成分の型が第一成分の純粋な値に依存する対 `A ▸ B` を定義する。
-- 第一成分は、領域を所有する値でもよい。型が依存するのは、その純粋な値だけである。
-- 長さを隣に持つ配列 `Array` と、領域を持つかどうかが札で決まる値 `MaybeBoxed` が例になる。
--
-- 対を作る規則と分解する規則は、依存する対でも成り立つ (`triple-pair`、`triple-unpair`)。
-- 対象言語のどの型も付かないのに、依存する型を使えば仕様が書ける項がある
-- (`freeIfBoxed-untypable`、`freeIfBoxed-triple`)。
--
-- 出力の型が入力の純粋な値に依存する計算でも、計算する純粋な関数は、あれば一つしかない
-- (`dependent-unique`)。
-- 使うのは、出力の表現が純粋な値をただ一つに決めること (`Functional`) と、
-- 入力のどの純粋な値にも表現があること (`Represented`) である。
-- 出力の型が `Ty` の族なら、`Descent` と同じ仮定から、その関数があることも言える (`dependent-descent`)。
--
-- 成分が `Functional` でも、対が `Functional` とは限らない。依存しない対でも同じである
-- (`Presence-pair-not-functional`)。
-- 断片まで決まるという条件 `Precise` なら、成分から依存する対に伝わる (`▸-precise`)。
module SankhataTheory.Dependent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (nothing; just; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator
open import SankhataTheory.Renaming using (Renamable)

-- 意味としての型。純粋な値の型と、その表現関係の組である。
record Sem : Type₁ where
  field
    Pure : Type
    Rep : Pure → Val → HProp Val

open Sem public

-- 対象言語の型の意味。
⌜_⌝ : Ty → Sem
⌜ τ ⌝ .Pure = ⟦ τ ⟧
⌜ τ ⌝ .Rep = R τ

private variable
  A : Sem
  a b σ τ : Ty
  Δ : List Ty
  u : Usage
  h : Heap Val

-- 機械の対。断片を交わらない二つに分けて成分に渡す。
data Pair (P Q : Val → HProp Val) : Val → HProp Val where
  pair : ∀ {w₁ w₂} → (P w₁ ∗ Q w₂) h → Pair P Q (pair w₁ w₂) h

infixr 4 _▸_

-- 依存する対。第二成分の型は、第一成分の純粋な値で決まる。
_▸_ : (A : Sem) → (A .Pure → Sem) → Sem
(A ▸ B) .Pure = Σ[ x ∈ A .Pure ] B x .Pure
(A ▸ B) .Rep (x , y) = Pair (A .Rep x) (B x .Rep y)

-- 第二成分の型が第一成分によらなければ、対象言語の対と同じ表現になる。
▸-prod : ∀ {v w} → (R (prod a b) v w ⊢ (⌜ a ⌝ ▸ λ _ → ⌜ b ⌝) .Rep v w) ×
  ((⌜ a ⌝ ▸ λ _ → ⌜ b ⌝) .Rep v w ⊢ R (prod a b) v w)
▸-prod = (λ { (prod r) → pair r }) , λ { (pair r) → prod r }

-- 長さ `n` の配列。`n` 個の値を入れ子の対に並べ、機械整数で終える。
Vec : Sem → ℕ → Sem
Vec A zero = ⌜ u64 ⌝
Vec A (suc n) = A ▸ λ _ → Vec A n

-- 長さを隣に持つ配列。
Array : Sem → Sem
Array A = ⌜ u64 ⌝ ▸ λ n → Vec A (toℕ n)

-- 札が `inl` なら機械整数を領域に入れて所有し、`inr` ならそのまま持つ。
MaybeBoxed : ⟦ sum u64 u64 ⟧ → Sem
MaybeBoxed (inl _) = ⌜ own u64 ⌝
MaybeBoxed (inr _) = ⌜ u64 ⌝

-- 対を分解し、札が `inl` のときに限り、第二成分の領域を解放する項。
freeIfBoxed : Tm
freeIfBoxed = letPair (var 0) (case (var 1) (free (var 1)) (var 1))

-- `freeIfBoxed` には、どの型も付かない。二つの枝が、第二成分に違う型を求める。
freeIfBoxed-untypable : HasType Δ u freeIfBoxed τ → ⊥
freeIfBoxed-untypable
  (letPair _ _ (case _ _ (free (var (there _ (here _)))) (var (there _ ()))))

-- `freeIfBoxed` が計算する純粋な関数。
content : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure → Word64
content (inl _ , n) = n
content (inr _ , n) = n

-- 表現が純粋な値を決めること

-- 同じ断片の上の同じ機械の値は、ただ一つの純粋な値を表す。
Functional : Sem → Type
Functional A = ∀ {x x' w h} → A .Rep x w h → A .Rep x' w h → x ≡ x'

-- 一つのヒープ `H` の部分の上で同じ機械の値が表す純粋な値は等しく、その部分も等しい。
Precise : Sem → Type
Precise A = ∀ {x x' w h₁ h₂ H} → A .Rep x w h₁ → A .Rep x' w h₂ → h₁ ⊆ H → h₂ ⊆ H →
  (x ≡ x') × (h₁ ≡ h₂)

precise→functional : Precise A → Functional A
precise→functional pA {h = h} r r' = pA r r' (subset-refl h) (subset-refl h) .fst

-- 成分の表現関係が精密なら、依存する対の表現関係も精密である。
▸-precise : {B : A .Pure → Sem} → Precise A → (∀ x → Precise (B x)) → Precise (A ▸ B)
▸-precise {B = B} pA pB (pair (sep d r₁ r₂)) (pair (sep d' r₁' r₂')) s s' =
  let (s₁ , s₂) = union-subset-inv d s
      (s₁' , s₂') = union-subset-inv d' s'
      (e₁ , p₁) = pA r₁ r₁' s₁ s₁'
      (e₂ , p₂) = second e₁ r₂ r₂' s₂ s₂'
  in (λ i → e₁ i , e₂ i) , cong₂ _∪_ p₁ p₂
  where
  second : ∀ {x x' y w h₁ h₂ H} (e : x ≡ x') → ∀ {y'} → B x .Rep y w h₁ → B x' .Rep y' w h₂ →
    h₁ ⊆ H → h₂ ⊆ H → PathP (λ i → B (e i) .Pure) y y' × (h₁ ≡ h₂)
  second {x = x} {y = y} {w = w} {h₁} {h₂} {H} =
    J (λ x' e → ∀ {y'} → B x .Rep y w h₁ → B x' .Rep y' w h₂ →
      h₁ ⊆ H → h₂ ⊆ H → PathP (λ i → B (e i) .Pure) y y' × (h₁ ≡ h₂)) (pB x)

Vec-precise : Precise A → (n : ℕ) → Precise (Vec A n)
Vec-precise pA zero = R-precise
Vec-precise pA (suc n) = ▸-precise pA λ _ → Vec-precise pA n

Array-precise : Precise A → Precise (Array A)
Array-precise pA = ▸-precise R-precise λ n → Vec-precise pA (toℕ n)

-- 領域を持つかどうかだけで純粋な値が決まる型。機械の値は、領域のアドレスを持たない。
Presence : Sem
Presence .Pure = Bool
Presence .Rep true w = ex λ p → p ↦ w
Presence .Rep false _ = emp

private
  cell≢emp : ∀ {p w} → (p ↦ w) h → ¬ emp h
  cell≢emp {p = p} {w = w} q e = ¬nothing≡just (sym (absent e) ∙ present q)
    where
    absent : ∀ {h} → emp h → h p ≡ nothing
    absent ε = refl
    present : ∀ {h} → (p ↦ w) h → h p ≡ just w
    present pts = single-same p w

Presence-functional : Functional Presence
Presence-functional {true} {true} _ _ = refl
Presence-functional {false} {false} _ _ = refl
Presence-functional {true} {false} (_ , q) e = ⊥.rec (cell≢emp q e)
Presence-functional {false} {true} e (_ , q) = ⊥.rec (cell≢emp q e)

-- 領域が一つだけある断片は、どちらの成分のものとも読める。
Presence-pair-not-functional : ¬ Functional (Presence ▸ λ _ → Presence)
Presence-pair-not-functional f = true≢false (cong fst (f {x = true , false} {x' = false , true}
  (pair {w₁ = w} {w₂ = w} (sep-emp⁻ {P = Presence .Rep true w} (0 , pts)))
  (pair (emp-sep⁻ (0 , pts)))))
  where
  w = int (fromℕ 0)

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Adequacy L using (triple-free-own)
  open import SankhataTheory.Symbolic L using (layout; layout-triple)
  open import SankhataTheory.Descent L using (descent-value)
  open M using (_>>=_)

  private variable
    X : Type
    i j k : ℕ
    P P₁ P₂ E : HProp Val
    Q : X → HProp Val
    m₁ m₂ : M Val

  -- 対を作る規則。`run (pair e₁ e₂)` は、この形の計算である。
  triple-pair : {B : A .Pure → Sem} → ∀ {x y} → P ⊢ P₁ ∗ P₂ →
    CountedTriple i P₁ m₁ (A .Rep x) → CountedTriple j P₂ m₂ (B x .Rep y) →
    CountedTriple (i + j) P (m₁ >>= λ w₁ → m₂ >>= λ w₂ → M.pure (pair w₁ w₂))
      ((A ▸ B) .Rep (x , y))
  triple-pair hP h₁ h₂ = triple-bind₂ hP h₁ h₂ λ _ _ → triple-pure pair

  -- 対を分解する規則。第二成分は、第一成分の純粋な値 `x` で決まる型 `B x` の値を表す。
  triple-unpair : {B : A .Pure → Sem} → ∀ {x y} {g : Val → Val → M X} (w : Val) →
    (∀ w₁ w₂ → CountedTriple k (B x .Rep y w₂ ∗ A .Rep x w₁ ∗ E) (g w₁ w₂) Q) →
    CountedTriple k ((A ▸ B) .Rep (x , y) w ∗ E) (matchPair w g) Q
  triple-unpair _ H .spec _ f s (sep d (pair r) hE) =
    H _ _ .spec _ f s (sep-assoc (sep-mono sep-comm (λ x → x) (sep d r hE)))

  -- `freeIfBoxed` は、エラーなく停止し、札がどちらでも何も漏らさず、第二成分の機械整数を返す。
  freeIfBoxed-triple : (v : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure) (w : Val) →
    CountedTriple 0 ((⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Rep v w) (run freeIfBoxed (w ∷ []))
      (R u64 (content v))
  freeIfBoxed-triple (inl _ , _) _ .spec _ f s (pair (sep _ (inl (u64 ε)) r)) =
    triple-free-own _ .spec _ f s r
  freeIfBoxed-triple (inr _ , _) _ .spec _ f s (pair (sep _ (inr (u64 ε)) r)) =
    triple-pure (λ r → r) .spec _ f s r

  -- どの純粋な値にも、何もないところからその表現を作る計算がある。`k` は確保の回数である。
  Represented : Sem → Type
  Represented A = (x : A .Pure) → Σ[ m ∈ M Val ] Σ[ k ∈ ℕ ] CountedTriple k emp m (A .Rep x)

  ⌜⌝-represented : (τ : Ty) → Represented ⌜ τ ⌝
  ⌜⌝-represented τ v = layout word64 τ v , cells τ v , layout-triple τ v

  -- 成分のどの純粋な値にも表現があれば、依存する対のどの純粋な値にも表現がある。
  ▸-represented : {B : A .Pure → Sem} → Represented A → (∀ x → Represented (B x)) →
    Represented (A ▸ B)
  ▸-represented {A = A} {B = B} rA rB (x , y) =
    _ , _ , triple-pair {A = A} {B = B} emp-sep⁻ (rA x .snd .snd) (rB x y .snd .snd)

  Vec-represented : Represented A → (n : ℕ) → Represented (Vec A n)
  Vec-represented rA zero = ⌜⌝-represented u64
  Vec-represented rA (suc n) = ▸-represented rA λ _ → Vec-represented rA n

  Array-represented : Represented A → Represented (Array A)
  Array-represented rA = ▸-represented (⌜⌝-represented u64) λ n → Vec-represented rA (toℕ n)

  Presence-represented : Represented Presence
  Presence-represented true =
    _ , 1 , triple-then (triple-alloc (int (fromℕ 0))) λ p → triple-pure λ q → p , q
  Presence-represented false = M.pure (int (fromℕ 0)) , 0 , triple-pure (λ e → e)

  -- 割り当て器の状態がフレーム `f` に合っていれば、表現を `f` と交わらないところに置ける。
  place : Represented A → (x : A .Pure) → ∀ {f s} → Valid f s →
    Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s' ∈ State ] A .Rep x w h × Disjoint h f × Valid (h ∪ f) s'
  place rA x {f} {s} hv =
    let (w , h , s' , _ , d , hv' , r , _) = rA x .snd .snd .spec ∅ f s ε (disjoint-empty-left f) hv
    in w , h , s' , r , d , hv'

  -- 同じ計算が計算する二つの純粋な関数は等しい。出力の型は、入力の純粋な値に依存してよい。
  dependent-unique : {B : A .Pure → Sem} → Represented A → (∀ x → Functional (B x)) →
    {m : Val → M Val} {f g : (x : A .Pure) → B x .Pure} →
    (∀ x w → Triple (A .Rep x w) (m w) (B x .Rep (f x))) →
    (∀ x w → Triple (A .Rep x w) (m w) (B x .Rep (g x))) → f ≡ g
  dependent-unique {B = B} rA fB {g = g} hf hg = funExt λ x →
    let (w , h , s , r , hd , hv) = place rA x start-valid
        (_ , h₁ , _ , e₁ , _ , _ , r₁) = hf x w .spec h ∅ s r hd hv
        (_ , h₂ , _ , e₂ , _ , _ , r₂) = hg x w .spec h ∅ s r hd hv
        e = sym e₂ ∙ e₁
    in fB x r₁ (subst2 (B x .Rep (g x)) (ok-inj-val e)
         (sym (union-empty h₂) ∙ cong heap (ok-inj-mem e) ∙ union-empty h₁) r₂)

  module _ (E : Renamable L) where

    open import SankhataTheory.Invariance L E using (AddrInvariant)

    -- 降下も、出力の型が入力の純粋な値に依存する場合に成り立つ。
    -- 不変な計算が、`σ` のどの値 `v` の表現も `τ v` の表現に移すなら、
    -- それが計算する純粋な関数がちょうど一つある。
    dependent-descent : {τ : ⟦ σ ⟧ → Ty} {m : Val → M Val} → AddrInvariant m →
      (∀ v w → Triple (R σ v w) (m w) (λ r → ex λ y → R (τ v) y r)) →
      Σ[ f ∈ ((v : ⟦ σ ⟧) → ⟦ τ v ⟧) ] (∀ v w → Triple (R σ v w) (m w) (R (τ v) (f v))) ×
        (∀ g → (∀ v w → Triple (R σ v w) (m w) (R (τ v) (g v))) → g ≡ f)
    dependent-descent {σ = σ} {τ = τ} {m = m} hinv hm =
      (λ v → value v .fst) , (λ v → value v .snd) ,
      λ _ hg → dependent-unique {A = ⌜ σ ⌝} {B = λ v → ⌜ τ v ⌝} (⌜⌝-represented σ)
        (λ v → precise→functional {A = ⌜ τ v ⌝} R-precise) hg λ v → value v .snd
      where
      value : (v : ⟦ σ ⟧) → Σ[ y ∈ ⟦ τ v ⟧ ] (∀ w → Triple (R σ v w) (m w) (R (τ v) y))
      value v = descent-value E hinv v (hm v)
