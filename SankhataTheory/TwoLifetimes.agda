-- 二つのライフタイムを持つ参照
--
-- `FirstClass` の言語 `Fn` を、ライフタイムが二つの場合に広げる。
-- ライフタイムは `short` と `long` で、`short` が先に終わる。
-- 参照の型 `ref ℓ a` は、ライフタイム `ℓ` を持つ。
-- `shorten` は、`long` の参照を、`short` の参照として借り直す。
-- 言語は、部品 `Prim` をつなぐ形で与える。参照を入れる変数はない。参照の指す先に、参照は入らない。
-- 部品は、どれも、ライフタイムごとに別々に動く。
-- 二つのライフタイムの段をまたぐのは、`shorten` と、`long` で貸す `lend` である。
--
-- 型の純粋な意味は、二つの部分からなる。
-- `gives` は、今の値の型である。参照は、指す先の今の中身を与える。
-- `owes σ x ℓ` は、ライフタイム `ℓ` の終わりに返す値の型である。
-- ライフタイム `ℓ` の参照は、`ℓ` の終わりに、指す先の最後の中身を返す。
--
-- 関数 `f` の純粋な意味 `⟦ f ⟧ᶠ` は、前向きの関数と、二つの後方関数の組である。
-- `long` の後方関数は、`short` の終わりに渡された値も使ってよい。
-- `shorten` では、`long` の参照が返す値は、`short` の参照が返した値である。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
-- どの定理も、割り当て器 `L` が何であっても成り立つ。
--
-- `runs` (予想 `Runs`)。引数の表現から始めた実行 `exec f` は、メモリエラーを起こさずに停止し、
-- ちょうど `cost f x` 回だけ確保し、結果は `⟦ f ⟧ᶠ x` の前向きの値を表す。
-- 残る断片は、`short`、`long` の順に使える、入れ子の分離含意である。
-- 一つ目は、結果の中の `short` の参照の持つ断片を受け取り、引数の中の `short` の参照の持つ断片と、二つ目を返す。
-- 二つ目は、`long` について、同じことをする。返る中身は、`⟦ f ⟧ᶠ x` の二つの後方関数が決める。
-- 分離含意を使うとき、機械は動かない。
--
-- `plain-runs` (予想 `PlainRuns`)。`lend` の外に `shorten` のない関数は、ライフタイムごとに別々の後方関数を持ち、
-- 実行は、別々の二つの分離含意を残す (`AfterAny`)。
-- 別々の二つの分離含意は、どちらの順でも使える (`any-after`、`any-rev`)。
--
-- `plain-exactly-fails` (予想 `PlainExactly` の否定)。逆向きは成り立たない。
-- `ended` は、`lend` の外で `shorten` を使うが、後方関数はライフタイムごとに分かれ、
-- 実行は、別々の二つの分離含意を残す (`ended-any`)。
-- `plain-only-fails` (予想 `PlainOnly` の否定) は、ここから出る。`PlainOnly` は、仮定から後方関数の等式を落とした、強い予想である。
-- `ended` は、`shorten` を使わない `prim end` と、純粋な意味も、機械での動きも同じである (`ended-meaning`、`ended-exec`)。
-- `prim end` は条件を満たし、`ended` は満たさない (`end-plain`、`ended-not-plain`)。
-- だから、この反例が示すのは、`lend` の外に `shorten` がないという条件が、意味の同じ関数の間で保たれないことである。
--
-- `rev-empty`、`rev-fails`、`shorten-ordered` (予想 `ShortenOrdered`)。
-- `long` を先に使う順の入れ子の分離含意 `AfterRev` は、`ref long a` を受け取って `ref short a` を返す型では、
-- どの断片でも成り立たない。
-- だから、引数の表現を持つ断片と、それに合う割り当て器の状態が一つでもあれば、
-- `shorten` に限らず、どの計算も、その仕様を満たさない。
-- 理由は、借り直した場所を受け取る分離含意が、何も返さない (`emp`) ことである。断片は、捨てられない。
-- 借りた場所と返す場所が同じであることは、証明に使っていない。
--
-- `consistent-mor` (予想 `ConsistentMor`)。どの呼び出し側とも矛盾しない予言の関係は、
-- 前向きの関数と二つの後方関数の組のグラフである。`Signature.consistent-callee` の特別な場合である。
open import SankhataTheory.Allocator

module SankhataTheory.TwoLifetimes (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; discreteΣ)
open import Cubical.Data.Sum using (_⊎_; inl; inr; discrete⊎)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; Discrete; yes)
open import SankhataTheory.Syntax using (Ty; u64; prod; sum; own; Tm; Copy; word64)
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Reference L
  using (Around; Points; Reborrows; at-fst; at-snd; at-own; discrete⟦_⟧)
open import SankhataTheory.FirstClass L
  using (place; matchPlace; through; variant; pointees; unpath-path)
open import SankhataTheory.Signature
  using (Signature; turn; end; Play; Callee; Consistent; Decided; graph; consistent-callee)

open Allocator L using (State; Valid)
open M using (_>>=_)

private variable
  a b c : Ty

infixr 7 _⊗_
infixr 6 _⊕_

-- ライフタイム。`short` が先に終わる。
data Life : Type where
  short long : Life

private variable
  ℓ : Life

-- 参照を含んでよい型。`val a` は、参照を含まない足場の型である。
data RTy : Type where
  val : Ty → RTy
  ref : Life → Ty → RTy
  _⊗_ _⊕_ : RTy → RTy → RTy
  box : RTy → RTy

private variable
  σ τ ρ : RTy

gives : RTy → Type
gives (val a) = ⟦ a ⟧
gives (ref _ a) = ⟦ a ⟧
gives (σ ⊗ τ) = gives σ × gives τ
gives (σ ⊕ τ) = gives σ ⊎ gives τ
gives (box σ) = gives σ

-- ライフタイム `ℓ` の参照は、`ℓ` の終わりにだけ、値を返す。
at : Life → Life → Type → Type
at short short A = A
at long long A = A
at short long _ = Unit
at long short _ = Unit

owes : (σ : RTy) → gives σ → Life → Type
owes (val _) _ _ = Unit
owes (ref ℓ a) _ ℓ' = at ℓ ℓ' ⟦ a ⟧
owes (σ ⊗ τ) (x , y) ℓ = owes σ x ℓ × owes τ y ℓ
owes (σ ⊕ τ) (inl x) ℓ = owes σ x ℓ
owes (σ ⊕ τ) (inr y) ℓ = owes τ y ℓ
owes (box σ) x ℓ = owes σ x ℓ

infixl 5 _⨾_

-- 部品。どの部品も、ライフタイムごとに別々に動く。
data Prim : RTy → RTy → Type where
  -- 参照を含まない計算。足場の項をそのまま使う。
  tm : (e : Tm) → HasType (a ∷ []) (true ∷ []) e b → Prim (val a) (val b)
  -- 組と和の並べ替え。
  idf : Prim σ σ
  swap : Prim (σ ⊗ τ) (τ ⊗ σ)
  assoc : Prim ((σ ⊗ τ) ⊗ ρ) (σ ⊗ (τ ⊗ ρ))
  join : Prim (val a ⊗ val b) (val (prod a b))
  split : Prim (val (prod a b)) (val a ⊗ val b)
  left : Prim σ (σ ⊕ τ)
  right : Prim τ (σ ⊕ τ)
  dist : Prim ((σ ⊕ τ) ⊗ ρ) ((σ ⊗ ρ) ⊕ (τ ⊗ ρ))
  test : Prim (val (sum a b)) (val a ⊕ val b)
  -- 領域を持たない値を捨てる。
  drop : Copy a → Prim (val a ⊗ σ) σ
  -- 領域への保存と、取り出し。中身は参照を含んでよい。
  new : Prim σ (box σ)
  take : Prim (box σ) σ
  -- 参照を通した書き換え。古い中身を返す。
  exchange : Prim (ref ℓ a ⊗ val a) (ref ℓ a ⊗ val a)
  -- 参照を使い終える。
  end : Prim (ref ℓ a ⊗ σ) σ
  -- 参照の指す先の中への参照。
  toFst : Prim (ref ℓ (prod a b)) (ref ℓ a)
  toSnd : Prim (ref ℓ (prod a b)) (ref ℓ b)
  toOwn : Prim (ref ℓ (own a)) (ref ℓ a)
  toSum : Prim (ref ℓ (sum a b)) (ref ℓ a ⊕ ref ℓ b)
  -- 二つの `own` の指す先への、二つの参照。
  both : Prim (ref ℓ (prod (own a) (own b))) (ref ℓ a ⊗ ref ℓ b)

-- 関数。部品をつないで作る。
data Fn : RTy → RTy → Type where
  prim : Prim σ τ → Fn σ τ
  _⨾_ : Fn σ τ → Fn τ ρ → Fn σ ρ
  first : Fn σ τ → Fn (σ ⊗ ρ) (τ ⊗ ρ)
  branch : Fn σ ρ → Fn τ ρ → Fn (σ ⊕ τ) ρ
  -- `long` の参照を、`short` の参照として借り直す。
  shorten : Fn (ref long a) (ref short a)
  -- `own` の中身を貸して `f` を動かす。`f` の結果は参照を含まないので、`f` が終わると返る。
  lend : Fn (ref ℓ a ⊗ val b) (val c) → Fn (val (own a) ⊗ val b) (val (own a) ⊗ val c)

-- 二つの後方関数の組。`short` の終わりに値を受け取って返し、`long` の終わりに、もう一度そうする。
Back : (σ τ : RTy) → gives σ → gives τ → Type
Back σ τ x y = owes τ y short → owes σ x short × (owes τ y long → owes σ x long)

-- 前向きの関数と、後方関数の組。
Mor : RTy → RTy → Type
Mor σ τ = (x : gives σ) → Σ[ y ∈ gives τ ] Back σ τ x y

-- ライフタイムごとに別々の後方関数の組。`long` の後方関数は、`short` に渡された値を使わない。
Apart : (σ τ : RTy) → gives σ → gives τ → Type
Apart σ τ x y = (ℓ : Life) → owes τ y ℓ → owes σ x ℓ

-- 関数のやりとり。呼び出したとき、`short` の終わり、`long` の終わりの三回である。
signature : RTy → RTy → Signature
signature σ τ = turn (gives σ) (λ _ → gives τ) λ x y →
  turn (owes τ y short) (λ _ → owes σ x short) λ _ _ →
  turn (owes τ y long) (λ _ → owes σ x long) λ _ _ → end

-- ライフタイム `ℓ` の参照が `ℓ'` に返す値を、関数で写す。
map-at : {A B : Type} (ℓ ℓ' : Life) → (A → B) → at ℓ ℓ' A → at ℓ ℓ' B
map-at short short f x = f x
map-at long long f x = f x
map-at short long _ _ = tt
map-at long short _ _ = tt

-- 中身 `x` を、変えずに返す。
keep : {A : Type} (ℓ ℓ' : Life) → A → at ℓ ℓ' A
keep short short x = x
keep long long x = x
keep short long _ = tt
keep long short _ = tt

zip-at : {A B : Type} (ℓ ℓ' : Life) → at ℓ ℓ' A × at ℓ ℓ' B → at ℓ ℓ' (A × B)
zip-at short short v = v
zip-at long long v = v
zip-at short long _ = tt
zip-at long short _ = tt

-- 結果が参照を含まない関数に貸した参照の、最後の中身。
final : {A : Type} (ℓ : Life) →
  (Unit → (at ℓ short A × Unit) × (Unit → at ℓ long A × Unit)) → A
final short k = k tt .fst .fst
final long k = k tt .snd tt .fst

-- 部品の純粋な意味。前向きの関数と、ライフタイムごとに別々の後方関数の組である。
⟦_⟧ᵖ : Prim σ τ → (x : gives σ) → Σ[ y ∈ gives τ ] Apart σ τ x y
⟦ tm _ d ⟧ᵖ x = denote d (x , tt) , λ _ _ → tt
⟦ idf ⟧ᵖ x = x , λ _ q → q
⟦ swap ⟧ᵖ (x , y) = (y , x) , λ _ (q , p) → p , q
⟦ assoc ⟧ᵖ ((x , y) , z) = (x , y , z) , λ _ (p , q , r) → (p , q) , r
⟦ join ⟧ᵖ v = v , λ _ _ → tt , tt
⟦ split ⟧ᵖ v = v , λ _ _ → tt
⟦ left ⟧ᵖ x = inl x , λ _ q → q
⟦ right ⟧ᵖ y = inr y , λ _ q → q
⟦ dist ⟧ᵖ (inl x , z) = inl (x , z) , λ _ q → q
⟦ dist ⟧ᵖ (inr y , z) = inr (y , z) , λ _ q → q
⟦ test ⟧ᵖ (inl x) = inl x , λ _ _ → tt
⟦ test ⟧ᵖ (inr y) = inr y , λ _ _ → tt
⟦ drop _ ⟧ᵖ (_ , z) = z , λ _ q → tt , q
⟦ new ⟧ᵖ x = x , λ _ q → q
⟦ take ⟧ᵖ x = x , λ _ q → q
⟦ exchange ⟧ᵖ (x , v) = (v , x) , λ _ q → q
⟦ end {ℓ = ℓ} ⟧ᵖ (x , z) = z , λ ℓ' q → keep ℓ ℓ' x , q
⟦ toFst {ℓ = ℓ} ⟧ᵖ (x , y) = x , λ ℓ' → map-at ℓ ℓ' (_, y)
⟦ toSnd {ℓ = ℓ} ⟧ᵖ (x , y) = y , λ ℓ' → map-at ℓ ℓ' (x ,_)
⟦ toOwn ⟧ᵖ x = x , λ _ q → q
⟦ toSum {ℓ = ℓ} ⟧ᵖ (inl x) = inl x , λ ℓ' → map-at ℓ ℓ' inl
⟦ toSum {ℓ = ℓ} ⟧ᵖ (inr y) = inr y , λ ℓ' → map-at ℓ ℓ' inr
⟦ both {ℓ = ℓ} ⟧ᵖ v = v , λ ℓ' → zip-at ℓ ℓ'

-- 関数の純粋な意味。前向きの関数と、二つの後方関数の組である。
-- `shorten` では、`long` の参照が返す値は、`short` の参照が返した値である。
⟦_⟧ᶠ : Fn σ τ → Mor σ τ
⟦ prim p ⟧ᶠ x = let (y , k) = ⟦ p ⟧ᵖ x in y , λ q → k short q , k long
⟦ f ⨾ g ⟧ᶠ x =
  let (y , k) = ⟦ f ⟧ᶠ x
      (z , k') = ⟦ g ⟧ᶠ y
  in z , λ q → let (p , r) = k' q ; (p' , r') = k p in p' , λ q' → r' (r q')
⟦ first f ⟧ᶠ (x , z) =
  let (y , k) = ⟦ f ⟧ᶠ x
  in (y , z) , λ (q , s) → let (p , r) = k q in (p , s) , λ (q' , s') → r q' , s'
⟦ branch f _ ⟧ᶠ (inl x) = ⟦ f ⟧ᶠ x
⟦ branch _ g ⟧ᶠ (inr y) = ⟦ g ⟧ᶠ y
⟦ shorten ⟧ᶠ x = x , λ q → tt , λ _ → q
⟦ lend {ℓ = ℓ} f ⟧ᶠ (x , z) =
  let (r , k) = ⟦ f ⟧ᶠ (x , z) in (final ℓ k , r) , λ _ → (tt , tt) , λ _ → tt , tt

-- 確保の回数。
costᵖ : Prim σ τ → gives σ → ℕ
costᵖ (tm _ d) x = allocs d (x , tt)
costᵖ new _ = 1
costᵖ _ _ = 0

cost : Fn σ τ → gives σ → ℕ
cost (prim p) x = costᵖ p x
cost (f ⨾ g) x = cost f x + cost g (⟦ f ⟧ᶠ x .fst)
cost (first f) (x , _) = cost f x
cost (branch f _) (inl x) = cost f x
cost (branch _ g) (inr y) = cost g y
cost shorten _ = 0
cost (lend f) v = cost f v

-- 機械での実行。参照は、`FirstClass` と同じく、領域のアドレスと、領域の中の位置との組である。
-- ライフタイムは、機械の値に現れない。`shorten` は何もしない。
execᵖ : Prim σ τ → Val → M Val
execᵖ (tm e _) w = run e (w ∷ [])
execᵖ idf w = M.pure w
execᵖ swap w = matchPair w λ w₁ w₂ → M.pure (pair w₂ w₁)
execᵖ assoc w = matchPair w λ w₁₂ w₃ → matchPair w₁₂ λ w₁ w₂ → M.pure (pair w₁ (pair w₂ w₃))
execᵖ join w = M.pure w
execᵖ split w = M.pure w
execᵖ left w = M.pure (inl w)
execᵖ right w = M.pure (inr w)
execᵖ dist w = matchPair w λ w₁ w₂ →
  matchSum w₁ (λ w₁ → M.pure (inl (pair w₁ w₂))) (λ w₁ → M.pure (inr (pair w₁ w₂)))
execᵖ test w = M.pure w
execᵖ (drop _) w = matchPair w λ _ w₂ → M.pure w₂
execᵖ new w = M.alloc w >>= λ p → M.pure (addr p)
execᵖ take w = matchAddr w M.free
execᵖ exchange w = matchPair w λ r v → matchPlace r λ l → M.swap l v >>= λ v' → M.pure (pair r v')
execᵖ end w = matchPair w λ _ w₂ → M.pure w₂
execᵖ toFst w = through w λ (p , o) → M.pure (p , π₁ ∷ o)
execᵖ toSnd w = through w λ (p , o) → M.pure (p , π₂ ∷ o)
execᵖ toOwn w = through w λ l → M.load l >>= λ v → matchAddr v λ q → M.pure (q , [])
execᵖ toSum w = matchPlace w λ l → M.load l >>= variant l
execᵖ both w = matchPlace w λ l → M.load l >>= pointees

exec : Fn σ τ → Val → M Val
exec (prim p) w = execᵖ p w
exec (f ⨾ g) w = exec f w >>= exec g
exec (first f) w = matchPair w λ w₁ w₂ → exec f w₁ >>= λ w₁' → M.pure (pair w₁' w₂)
exec (branch f g) w = matchSum w (exec f) (exec g)
exec shorten w = M.pure w
exec (lend f) w = matchPair w λ w₁ w₂ → matchAddr w₁ λ p →
  exec f (pair (place (p , [])) w₂) >>= λ r → M.pure (pair (addr p) r)

-- 値 `x` の中の参照が、どの場所を指すか。証明にだけ現れる。
Where : (σ : RTy) → gives σ → Type
Where (val _) _ = Unit
Where (ref _ _) _ = Σ[ l ∈ Place ] Around l
Where (σ ⊗ τ) (x , y) = Where σ x × Where τ y
Where (σ ⊕ τ) (inl x) = Where σ x
Where (σ ⊕ τ) (inr y) = Where τ y
Where (box σ) x = Where σ x

private variable
  h : Heap Val
  w w₁ w₂ : Val

-- 表現関係。参照は、指す先の場所の表現を持つ。
data Rep : (σ : RTy) (x : gives σ) → Where σ x → Val → HProp Val where
  val : ∀ {x} → R a x w h → Rep (val a) x tt w h
  ref : ∀ {x l C} → Points l C a x h → Rep (ref ℓ a) x (l , C) (place l) h
  pair : ∀ {x y g g'} → (Rep σ x g w₁ ∗ Rep τ y g' w₂) h →
    Rep (σ ⊗ τ) (x , y) (g , g') (pair w₁ w₂) h
  inl : ∀ {x g} → Rep σ x g w h → Rep (σ ⊕ τ) (inl x) g (inl w) h
  inr : ∀ {y g} → Rep τ y g w h → Rep (σ ⊕ τ) (inr y) g (inr w) h
  box : ∀ {x g p} → (p ↦ w ∗ Rep σ x g w) h → Rep (box σ) x g (addr p) h

-- ライフタイム `ℓ` の参照が、`ℓ'` の終わりに返すもの。`ℓ` と `ℓ'` が同じときだけ、場所の表現を返す。
atP : {A : Type} (ℓ ℓ' : Life) → (A → HProp Val) → at ℓ ℓ' A → HProp Val
atP short short P q = P q
atP long long P q = P q
atP short long _ _ = emp
atP long short _ _ = emp

-- ライフタイム `ℓ` の終わりに、値 `x` の中の参照が返すもの。
-- ライフタイム `ℓ` の参照は、指す先の場所の表現を、最後の中身 `q` について返す。ほかの値は何も返さない。
Owed : (σ : RTy) (x : gives σ) → Where σ x → (ℓ : Life) → owes σ x ℓ → HProp Val
Owed (val _) _ _ _ _ = emp
Owed (ref ℓ a) _ (l , C) ℓ' q = atP ℓ ℓ' (Points l C a) q
Owed (σ ⊗ τ) (x , y) (g , g') ℓ (q , q') = Owed σ x g ℓ q ∗ Owed τ y g' ℓ q'
Owed (σ ⊕ τ) (inl x) g ℓ q = Owed σ x g ℓ q
Owed (σ ⊕ τ) (inr y) g ℓ q = Owed τ y g ℓ q
Owed (box σ) x g ℓ q = Owed σ x g ℓ q

-- 結果 `w'` は `y` を表す。
-- `short` の終わりに、結果の中の `short` の参照が `q` を返すと、
-- 引数の中の `short` の参照は `k q .fst` を返したことになる。
-- そのあと、`long` の終わりに、結果の中の `long` の参照が `q'` を返すと、
-- 引数の中の `long` の参照は `k q .snd q'` を返したことになる。
data After (σ τ : RTy) (x : gives σ) (g : Where σ x) :
    Σ[ y ∈ gives τ ] Back σ τ x y → Val → HProp Val where
  after : ∀ {y k g' w'} →
    (Rep τ y g' w' ∗ all λ q → Owed τ y g' short q −∗
      Owed σ x g short (k q .fst) ∗
        all λ q' → Owed τ y g' long q' −∗ Owed σ x g long (k q .snd q')) h →
    After σ τ x g (y , k) w' h

-- 予想 1。二つのライフタイムの言語の適合性。
-- 引数の表現から始めた関数 `f` の実行は、メモリエラーを起こさずに停止し、ちょうど `cost f x` 回だけ確保し、
-- `⟦ f ⟧ᶠ` のとおりに動く。
-- 残る分離含意は、`short`、`long` の順に使える。逆の順に使えるとは言っていない。使うときに、機械は動かない。
Runs : Type
Runs = ∀ {σ τ} (f : Fn σ τ) (x : gives σ) (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (After σ τ x g (⟦ f ⟧ᶠ x))

-- `long` を先に終える順の、後方関数の組と仕様。`After` の `short` と `long` を入れ替えたものである。
BackRev : (σ τ : RTy) → gives σ → gives τ → Type
BackRev σ τ x y = owes τ y long → owes σ x long × (owes τ y short → owes σ x short)

data AfterRev (σ τ : RTy) (x : gives σ) (g : Where σ x) :
    Σ[ y ∈ gives τ ] BackRev σ τ x y → Val → HProp Val where
  after : ∀ {y k g' w'} →
    (Rep τ y g' w' ∗ all λ q → Owed τ y g' long q −∗
      Owed σ x g long (k q .fst) ∗
        all λ q' → Owed τ y g' short q' −∗ Owed σ x g short (k q .snd q')) h →
    AfterRev σ τ x g (y , k) w' h

-- 予想 2。`shorten` は、`long` を先に終える順では、仕様を満たさない。
-- 引数の表現を持つ断片 `h` と、それに合う割り当て器の状態 `s` が一つでもあれば、
-- 確保の回数 `n` と、結果と後方関数の組 `m` をどう選んでも、三つ組は成り立たない。
-- この型は、`shorten` の実行の中身を使わない。同じことが、どの計算についても成り立つ (`rev-fails`)。
ShortenOrdered : Type
ShortenOrdered = ∀ {a} (x : ⟦ a ⟧) (g : Where (ref long a) x) (w : Val) (h : Heap Val) (s : State) →
  Rep (ref long a) x g w h → Valid h s →
  (n : ℕ) (m : Σ[ y ∈ ⟦ a ⟧ ] BackRev (ref long a) (ref short a) x y) →
  ¬ CountedTriple n (Rep (ref long a) x g w) (exec (shorten {a = a}) w)
      (AfterRev (ref long a) (ref short a) x g m)

-- 関数のやりとりは、前向きの関数と後方関数の組と同じものである。
CalleeMor : Type
CalleeMor = ∀ {σ τ} → Callee (signature σ τ) ≃ Mor σ τ

-- 予想 3。どの呼び出し側とも矛盾しない予言の関係は、前向きの関数と後方関数の組のグラフである。
-- 同値 `CalleeMor` の元を引数に取る。定理 `consistent-mor` は、`callee-mor` について示す。
ConsistentMor : CalleeMor → Type₁
ConsistentMor callee-mor = ∀ {σ τ} {R : Play (signature σ τ) → Type} →
  Consistent (signature σ τ) R →
  Σ[ m ∈ Mor σ τ ]
    ((p : Play (signature σ τ)) → R p ≃ graph (signature σ τ) (invEq (callee-mor {σ} {τ}) m) p)

-- `lend` の外に `shorten` がない関数。
Plain : Fn σ τ → Type
Plain (prim _) = Unit
Plain (f ⨾ g) = Plain f × Plain g
Plain (first f) = Plain f
Plain (branch f g) = Plain f × Plain g
Plain shorten = ⊥
Plain (lend _) = Unit

-- 二つのライフタイムを、どちらの順で終えてもよい仕様。片方だけを終えてもよい。
-- `short` の参照と `long` の参照は、別々の分離含意で戻る。
data AfterAny (σ τ : RTy) (x : gives σ) (g : Where σ x) :
    Σ[ y ∈ gives τ ] Apart σ τ x y → Val → HProp Val where
  after : ∀ {y k g' w'} →
    (Rep τ y g' w' ∗
      (all λ q → Owed τ y g' short q −∗ Owed σ x g short (k short q)) ∗
      (all λ q → Owed τ y g' long q −∗ Owed σ x g long (k long q))) h →
    AfterAny σ τ x g (y , k) w' h

-- 予想 4。`lend` の外に `shorten` がない関数は、ライフタイムごとに別々の後方関数を持ち、
-- 二つのライフタイムを、どちらの順で終えてもよい。確保の回数は、ちょうど `cost f x` である。
-- 逆向きは、予想 5 に分けた。
PlainRuns : Type
PlainRuns = ∀ {σ τ} (f : Fn σ τ) → Plain f → (x : gives σ) →
  Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) ×
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))

-- 予想 5。予想 4 の逆向き。
-- どちらの順でも終えられる関数は、`lend` の外に `shorten` を持たない。
-- 仮定は、予想 4 の結論から、後方関数の等式を落としたものである。
-- この予想は偽である (`plain-only-fails`)。
PlainOnly : Type
PlainOnly = ∀ {σ τ} (f : Fn σ τ) →
  ((x : gives σ) → Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))) →
  Plain f

-- 予想 6。予想 4 の、ちょうどの逆向き。
-- 仮定は、予想 4 の結論そのものである。予想 5 の仮定に、後方関数の等式を足した。
PlainExactly : Type
PlainExactly = ∀ {σ τ} (f : Fn σ τ) →
  ((x : gives σ) → Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) ×
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))) →
  Plain f

module Internal where
  variable
    A A' A₀ A₁ A₂ E E' E₀ E₁ E₂ X X' B : Type

  -- 何も受け取らない分離含意を、使う。
  fire : (Q : HProp Val) → emp −∗ Q ⊢ Q
  fire Q t = wand-elim {P = emp} {Q = Q} (sep-emp⁻ {P = emp −∗ Q} t)

  -- 四つの断片の、真ん中の二つを入れ替える。
  shuffle : {P₁ P₂ P₃ P₄ : HProp Val} → (P₁ ∗ P₂) ∗ (P₃ ∗ P₄) ⊢ (P₁ ∗ P₃) ∗ (P₂ ∗ P₄)
  shuffle r = sep-assoc⁻ (sep-mono (λ p → p)
    (λ r → sep-assoc (sep-mono sep-comm (λ p → p) (sep-assoc⁻ r))) (sep-assoc r))

  -- 値 `q` についての断片を受け取ると、`k q` についての断片を返す分離含意。
  Gives : (A → HProp Val) → (E → HProp Val) → (A → E) → HProp Val
  Gives P P' k = all λ q → P q −∗ P' (k q)

  -- 二段の分離含意。一段目の結論に、二段目の分離含意が入っている。
  Seq : (A → HProp Val) → (A' → HProp Val) → (E → HProp Val) → (E' → HProp Val) →
    (A → A' × (E → E')) → HProp Val
  Seq P P' Q Q' k = all λ q → P q −∗ P' (k q .fst) ∗ Gives Q Q' (k q .snd)

  gives-trans : {P : A₂ → HProp Val} {Q : A₁ → HProp Val} {S : A₀ → HProp Val}
    {k' : A₂ → A₁} {k : A₁ → A₀} → Gives P Q k' ∗ Gives Q S k ⊢ Gives P S (λ q → k (k' q))
  gives-trans {P = P} {Q = Q} {S = S} {k' = k'} {k = k} t q =
    wand-trans {P = P q} {Q = Q (k' q)} {S = S (k (k' q))}
      (sep-mono {P' = P q −∗ Q (k' q)} {Q' = Q (k' q) −∗ S (k (k' q))} (λ t → t q) (λ t → t (k' q)) t)

  gives-frame : {P : A → HProp Val} {Q : E → HProp Val} {S : X → HProp Val} {k : A → E} →
    Gives P Q k ⊢
    Gives (λ v → P (v .fst) ∗ S (v .snd)) (λ v → Q (v .fst) ∗ S (v .snd)) (λ v → k (v .fst) , v .snd)
  gives-frame {P = P} {Q = Q} {k = k} t v d o =
    sep-mono (wand-elim {P = P (v .fst)} {Q = Q (k (v .fst))}) (λ o → o)
      (sep-assoc⁻ (sep d (t (v .fst)) o))

  seq-trans : {P₂ : A₂ → HProp Val} {P₁ : A₁ → HProp Val} {P₀ : A₀ → HProp Val}
    {Q₂ : E₂ → HProp Val} {Q₁ : E₁ → HProp Val} {Q₀ : E₀ → HProp Val}
    {k' : A₂ → A₁ × (E₂ → E₁)} {k : A₁ → A₀ × (E₁ → E₀)} →
    Seq P₂ P₁ Q₂ Q₁ k' ∗ Seq P₁ P₀ Q₁ Q₀ k ⊢
    Seq P₂ P₀ Q₂ Q₀ (λ q → k (k' q .fst) .fst , λ q' → k (k' q .fst) .snd (k' q .snd q'))
  seq-trans {P₂ = P₂} {P₁ = P₁} {P₀ = P₀} {Q₂ = Q₂} {Q₁ = Q₁} {Q₀ = Q₀} {k' = k'} {k = k} t q d o =
    sep-mono (λ p → p)
      (λ u → gives-trans {P = Q₂} {Q = Q₁} {S = Q₀} {k' = k' q .snd} {k = k p .snd} (sep-comm u))
      (sep-assoc (sep-mono
        (λ u → wand-elim {P = P₁ p} {Q = P₀ (k p .fst) ∗ Gives Q₁ Q₀ (k p .snd)}
          (sep-mono (λ t → t p) (λ o → o) u))
        (λ l → l)
        (sep-assoc⁻ (sep-mono (λ t → t)
          (λ u → wand-elim {P = P₂ q} {Q = P₁ p ∗ Gives Q₂ Q₁ (k' q .snd)}
            (sep-mono (λ t → t q) (λ o → o) u))
          (sep-assoc (sep-mono sep-comm (λ o → o) (sep d t o)))))))
    where
    p = k' q .fst

  seq-frame : {P : A → HProp Val} {P' : A' → HProp Val} {Q : E → HProp Val} {Q' : E' → HProp Val}
    {S : X → HProp Val} {T : X' → HProp Val} {k : A → A' × (E → E')} →
    Seq P P' Q Q' k ⊢
    Seq (λ v → P (v .fst) ∗ S (v .snd)) (λ v → P' (v .fst) ∗ S (v .snd))
      (λ v → Q (v .fst) ∗ T (v .snd)) (λ v → Q' (v .fst) ∗ T (v .snd))
      (λ v → (k (v .fst) .fst , v .snd) , λ v' → k (v .fst) .snd (v' .fst) , v' .snd)
  seq-frame {P = P} {P' = P'} {Q = Q} {Q' = Q'} {S = S} {T = T} {k = k} t v d o =
    sep-mono (λ r → r) (gives-frame {P = Q} {Q = Q'} {S = T} {k = k (v .fst) .snd})
      (sep-assoc⁻ (sep-mono (λ p → p) sep-comm (sep-assoc
        (sep-mono (wand-elim {P = P (v .fst)} {Q = P' (k (v .fst) .fst) ∗ Gives Q Q' (k (v .fst) .snd)})
          (λ s → s) (sep-assoc⁻ (sep d (t (v .fst)) o))))))

  -- 別々の二つの分離含意は、どちらを先に使ってもよい。
  any-seq : {P : A → HProp Val} {P' : A' → HProp Val} {Q : E → HProp Val} {Q' : E' → HProp Val}
    {k₁ : A → A'} {k₂ : E → E'} →
    Gives P P' k₁ ∗ Gives Q Q' k₂ ⊢ Seq P P' Q Q' (λ q → k₁ q , k₂)
  any-seq {P = P} {P' = P'} {k₁ = k₁} t q d o =
    sep-comm (sep-mono (λ l → l)
      (λ u → wand-elim {P = P q} {Q = P' (k₁ q)} (sep-mono (λ t → t q) (λ o → o) u))
      (sep-assoc (sep-mono sep-comm (λ o → o) (sep d t o))))

  -- 参照が返す分離含意を、二つのライフタイムに分ける。参照のライフタイムでないほうは、何も運ばない。
  part : (ℓ : Life) {P : A → HProp Val} {Q : E → HProp Val} {k : A → E} →
    Gives P Q k ⊢
    Gives (atP ℓ short P) (atP ℓ short Q) (map-at ℓ short k) ∗
    Gives (atP ℓ long P) (atP ℓ long Q) (map-at ℓ long k)
  part short t = sep-mono (λ t → t) (λ { ε _ _ o → o }) (sep-emp⁻ t)
  part long t = sep-mono (λ { ε _ _ o → o }) (λ t → t) (emp-sep⁻ t)

  part₂ : (ℓ : Life) {P₁ : A → HProp Val} {P₂ : E → HProp Val} {Q : A × E → HProp Val} →
    Gives (λ v → P₁ (v .fst) ∗ P₂ (v .snd)) Q (λ v → v) ⊢
    Gives (λ v → atP ℓ short P₁ (v .fst) ∗ atP ℓ short P₂ (v .snd)) (atP ℓ short Q) (zip-at ℓ short) ∗
    Gives (λ v → atP ℓ long P₁ (v .fst) ∗ atP ℓ long P₂ (v .snd)) (atP ℓ long Q) (zip-at ℓ long)
  part₂ short t = sep-mono (λ t → t) (λ { ε _ _ o → emp-sep o }) (sep-emp⁻ t)
  part₂ long t = sep-mono (λ { ε _ _ o → emp-sep o }) (λ t → t) (emp-sep⁻ t)

  -- 使い終えた参照の持つ断片は、参照のライフタイムの終わりに返る。
  keepP : (ℓ : Life) (P : A → HProp Val) (x : A) →
    P x ⊢ atP ℓ short P (keep ℓ short x) ∗ atP ℓ long P (keep ℓ long x)
  keepP short P x p = sep-emp⁻ p
  keepP long P x p = emp-sep⁻ p

  -- 二段の分離含意に、空の断片を二度渡す。
  fire₂ : {P' : A' → HProp Val} {Q' : E' → HProp Val} (k : Unit → A' × (Unit → E')) →
    Seq (λ _ → emp) P' (λ _ → emp) Q' k ⊢ P' (k tt .fst) ∗ Q' (k tt .snd tt)
  fire₂ {P' = P'} {Q' = Q'} k t = sep-mono (λ p → p) (λ t → fire (Q' (k tt .snd tt)) (t tt))
    (fire (P' (k tt .fst) ∗ Gives (λ _ → emp) Q' (k tt .snd)) (t tt))

  -- 結果が参照を含まなければ、借りた場所は、何も渡さずに戻る。
  back : (ℓ : Life) (P : A → HProp Val)
    (k : Unit → (at ℓ short A × Unit) × (Unit → at ℓ long A × Unit)) →
    Seq (λ _ → emp) (λ q → atP ℓ short P (q .fst) ∗ emp)
      (λ _ → emp) (λ q → atP ℓ long P (q .fst) ∗ emp) k ⊢ P (final ℓ k)
  back short P k t = sep-emp (sep-mono sep-emp sep-emp
    (fire₂ {P' = λ q → P (q .fst) ∗ emp} {Q' = λ _ → emp ∗ emp} k t))
  back long P k t = emp-sep (sep-mono sep-emp sep-emp
    (fire₂ {P' = λ _ → emp ∗ emp} {Q' = λ q → P (q .fst) ∗ emp} k t))

  -- `After` と `AfterAny` の、分離含意の部分。
  SeqW : (σ τ : RTy) (x : gives σ) (g : Where σ x) (y : gives τ) → Back σ τ x y → Where τ y → HProp Val
  SeqW σ τ x g y k g' =
    Seq (Owed τ y g' short) (Owed σ x g short) (Owed τ y g' long) (Owed σ x g long) k

  AnyW : (σ τ : RTy) (x : gives σ) (g : Where σ x) (y : gives τ) → Apart σ τ x y → Where τ y → HProp Val
  AnyW σ τ x g y k g' =
    Gives (Owed τ y g' short) (Owed σ x g short) (k short) ∗
    Gives (Owed τ y g' long) (Owed σ x g long) (k long)

  -- 結果 `w'` は `y` を表し、残りの断片は `W` を満たす。
  Post : (τ : RTy) (y : gives τ) → (Where τ y → HProp Val) → Val → HProp Val
  Post τ y W w' = ex λ g' → Rep τ y g' w' ∗ W g'

  -- 計算をつなぐ。あとの計算は、前の計算の残した断片 `W` をフレームに入れて動く。
  then-post : ∀ {n n'} {P : HProp Val} {m : M Val} {m' : Val → M Val} {y : gives τ} {z : gives ρ}
    {W : Where τ y → HProp Val} {W' : Where τ y → Where ρ z → HProp Val}
    {W'' : Where ρ z → HProp Val} →
    CountedTriple n P m (Post τ y W) →
    (∀ g₁ w → CountedTriple n' (Rep τ y g₁ w) (m' w) (Post ρ z (W' g₁))) →
    (∀ g₁ g₂ → W' g₁ g₂ ∗ W g₁ ⊢ W'' g₂) →
    CountedTriple (n + n') P (m >>= m') (Post ρ z W'')
  then-post {W = W} H H' j = triple-bind H λ w → triple-exists λ g₁ →
    triple-conseq (λ r → r) (triple-frame (W g₁) (H' g₁ w)) λ _ → λ where
      (sep d (g₂ , r) t) → g₂ , sep-mono (λ r → r) (j g₁ g₂) (sep-assoc (sep d r t))

  -- 対の第一成分に計算を使う。第二成分は、フレームに入れておく。
  first-post : ∀ {n} {m : Val → M Val} {x : gives σ} {z : gives ρ} {y : gives τ}
    {g : Where σ x} {g₀ : Where ρ z} {w : Val}
    {W : Where τ y → HProp Val} {W'' : Where (τ ⊗ ρ) (y , z) → HProp Val} →
    (∀ w₁ → CountedTriple n (Rep σ x g w₁) (m w₁) (Post τ y W)) →
    (∀ g₁ → W g₁ ⊢ W'' (g₁ , g₀)) →
    CountedTriple n (Rep (σ ⊗ ρ) (x , z) (g , g₀) w)
      (matchPair w λ w₁ w₂ → m w₁ >>= λ w₁' → M.pure (pair w₁' w₂)) (Post (τ ⊗ ρ) (y , z) W'')
  first-post {ρ = ρ} {z = z} {g₀ = g₀} H j = counted λ where
    h fr s (pair {w₁ = w₁} {w₂ = w₂} r) →
      triple-then (triple-frame (Rep ρ z g₀ w₂) (H w₁)) (λ _ → triple-pure λ where
        (sep d (g₁ , r) r') → (g₁ , g₀) , sep-mono pair (j g₁)
          (sep-assoc⁻ (sep-mono (λ r → r) sep-comm (sep-assoc (sep d r r'))))) .spec h fr s r

  after-post : ∀ {x g y k w'} → After σ τ x g (y , k) w' ⊢ Post τ y (SeqW σ τ x g y k) w'
  after-post (after {g' = g'} r) = g' , r

  post-after : ∀ {x g y k w'} → Post τ y (SeqW σ τ x g y k) w' ⊢ After σ τ x g (y , k) w'
  post-after (_ , r) = after r

  any-post : ∀ {x g y k w'} → AfterAny σ τ x g (y , k) w' ⊢ Post τ y (AnyW σ τ x g y k) w'
  any-post (after {g' = g'} r) = g' , r

  post-any : ∀ {x g y k w'} → Post τ y (AnyW σ τ x g y k) w' ⊢ AfterAny σ τ x g (y , k) w'
  post-any (_ , r) = after r

  -- 引数の中の参照が、そのまま結果の中にあるとき。
  still : ∀ {x g y g' w'} {k : Apart σ τ x y} →
    (∀ ℓ q → Owed τ y g' ℓ q ⊢ Owed σ x g ℓ (k ℓ q)) → Rep τ y g' w' ⊢ AfterAny σ τ x g (y , k) w'
  still f r = after (sep-mono (λ r → r)
    (λ e → sep-mono {P = emp} {Q = emp} (λ { ε q _ o → f short q o }) (λ { ε q _ o → f long q o })
      (emp-sep⁻ e))
    (sep-emp⁻ r))

  match-place : (l : Place) (k : Place → M B) → matchPlace (place l) k ≡ k l
  match-place (p , o) k = cong (Maybe.rec (M.fail stuck) λ o → k (p , o)) (unpath-path o)

  triple-place : ∀ {n P} {Q : B → HProp Val} (l : Place) {k : Place → M B} →
    CountedTriple n P (k l) Q → CountedTriple n P (matchPlace (place l) k) Q
  triple-place {n = n} {P = P} {Q = Q} l {k = k} =
    subst (λ m → CountedTriple n P m Q) (sym (match-place l k))

  -- 場所を借りて場所を返す計算の仕様から、参照についての仕様を作る。
  runs-through : ∀ {m c x g w} → Reborrows a b m c →
    CountedTriple 0 (Rep (ref ℓ a) x g w) (through w m)
      (AfterAny (ref ℓ a) (ref ℓ b) x g (c x .fst , λ ℓ' → map-at ℓ ℓ' (c x .snd)))
  runs-through {a = a} {b = b} {ℓ = ℓ} {m = m} {c = c} {x = x} H = counted λ where
    h f s (ref {l = l} {C = C} r) → triple-place l {k = λ l → m l >>= λ l' → M.pure (place l')}
      (triple-bind (H l C _) λ l' → triple-pure λ (C' , r) →
        after (sep-mono (ref {l = l'} {C = C'})
          (part ℓ {P = Points l' C' b} {Q = Points l C a} {k = c x .snd}) r))
      .spec h f s r

  -- 部品の適合性。部品は、どれも、二つのライフタイムをどちらの順で終えてもよい仕様を満たす。
  prims : (p : Prim σ τ) (x : gives σ) (g : Where σ x) (w : Val) →
    CountedTriple (costᵖ p x) (Rep σ x g w) (execᵖ p w) (AfterAny σ τ x g (⟦ p ⟧ᵖ x))
  prims (tm e d) x _ w = triple-conseq (λ { (val r) → sep-emp⁻ r }) (fundamental d (x , tt) (w ∷ []))
    λ _ r → still (λ _ _ o → o) (val r)
  prims idf _ _ _ = triple-pure (still λ _ _ o → o)
  prims swap _ _ _ = counted λ where
    h f s (pair r) →
      triple-pure (λ r → still (λ _ _ → sep-comm) (pair (sep-comm r))) .spec h f s r
  prims assoc _ _ _ = counted λ where
    h f s (pair (sep d (pair r) r')) →
      triple-pure (λ r → still (λ _ _ → sep-assoc⁻) (pair (sep-mono (λ r → r) pair (sep-assoc r))))
        .spec h f s (sep d r r')
  prims join _ _ _ = counted λ where
    h f s (pair (sep d (val r) (val r'))) →
      triple-pure (λ r → still (λ _ _ → emp-sep⁻) (val (prod r))) .spec h f s (sep d r r')
  prims split _ _ _ = counted λ where
    h f s (val (prod r)) →
      triple-pure (λ r → still (λ _ _ → emp-sep) (pair (sep-mono val val r))) .spec h f s r
  prims left _ _ _ = triple-pure λ r → still (λ _ _ o → o) (inl r)
  prims right _ _ _ = triple-pure λ r → still (λ _ _ o → o) (inr r)
  prims dist (inl _ , _) _ _ = counted λ where
    h f s (pair (sep d (inl r) r')) →
      triple-pure (λ r → still (λ _ _ o → o) (inl (pair r))) .spec h f s (sep d r r')
  prims dist (inr _ , _) _ _ = counted λ where
    h f s (pair (sep d (inr r) r')) →
      triple-pure (λ r → still (λ _ _ o → o) (inr (pair r))) .spec h f s (sep d r r')
  prims test (inl _) _ _ = triple-pure λ { (val (inl r)) → still (λ _ _ o → o) (inl (val r)) }
  prims test (inr _) _ _ = triple-pure λ { (val (inr r)) → still (λ _ _ o → o) (inr (val r)) }
  prims {τ = σ} (drop c) (_ , z) (_ , g) _ = counted λ where
    h f s (pair {w₂ = w} (sep d (val r) r')) → triple-pure
      (λ r → still (λ _ _ → emp-sep⁻) (emp-sep {P = Rep σ z g w} r)) .spec h f s (sep d (R-copy c r) r')
  prims new _ _ w =
    triple-bind (triple-conseq emp-sep⁻ (triple-frame _ (triple-alloc w)) λ _ r → r) λ _ →
      triple-pure λ r → still (λ _ _ o → o) (box r)
  prims {τ = σ} take x g _ = counted λ where
    h f s (box {w = w} {p = p} r) → triple-conseq (λ r → r) (triple-frame _ (triple-free p w))
      (λ c r → let (e , r) = lift-sep r in
        still (λ _ _ o → o) (subst (λ c → Rep σ x g c _) (sym e) r)) .spec h f s r
  prims exchange _ _ _ = counted λ where
    h f s (pair {w₂ = w} (sep d (ref {l = p , o} {C = C , hC} r) (val r'))) → triple-place (p , o)
      {k = λ l → M.swap l w >>= λ w' → M.pure (pair (place (p , o)) w')}
      (triple-then (triple-swap-at C hC p _) λ _ → triple-pure λ r →
        still (λ _ _ o → o) (pair (sep-mono (ref {C = C , hC}) val r))) .spec h f s (sep d r r')
  prims (end {ℓ = ℓ} {a = a}) (x , _) ((l , C) , _) _ = counted λ where
    h f s (pair (sep d (ref r) r')) →
      triple-pure (λ r → after (sep-mono (λ r → r)
          (λ r → sep-mono (λ r q d o → sep d r o) (λ r q d o → sep d r o) (keepP ℓ (Points l C a) x r))
          (sep-comm r)))
        .spec h f s (sep d r r')
  prims toFst _ _ _ = runs-through at-fst
  prims toSnd _ _ _ = runs-through at-snd
  prims (toOwn {ℓ = short}) _ _ _ =
    triple-conseq (λ r → r) (runs-through at-own) λ _ → λ { (after r) → after r }
  prims (toOwn {ℓ = long}) _ _ _ =
    triple-conseq (λ r → r) (runs-through at-own) λ _ → λ { (after r) → after r }
  prims (toSum {ℓ = ℓ} {a = a} {b = b}) (inl _) _ _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
      (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (inl {w = w} r)) →
          triple-pure (λ r → after (sep-mono
            (λ r → inl (ref {C = _ , hole-part C ι₁ inl (λ _ → refl) hC} r))
            (part ℓ {P = At p (λ w → C (inl w)) a} {Q = At p C (sum a b)} {k = inl})
            (lend-inl C w r))) .spec h f s (sep d z r)) .spec h f s r
  prims (toSum {ℓ = ℓ} {a = a} {b = b}) (inr _) _ _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
      (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (inr {w = w} r)) →
          triple-pure (λ r → after (sep-mono
            (λ r → inr (ref {C = _ , hole-part C ι₂ inr (λ _ → refl) hC} r))
            (part ℓ {P = At p (λ w → C (inr w)) b} {Q = At p C (sum a b)} {k = inr})
            (lend-inr C w r))) .spec h f s (sep d z r)) .spec h f s r
  prims (both {ℓ = ℓ} {a = a} {b = b}) _ _ _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= pointees}
      (triple-bind {g = pointees} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (prod (sep d' (own {w = w₁} {p = q₁} r₁) (own {w = w₂} {p = q₂} r₂)))) →
          triple-pure (λ r → after (sep-mono
            (λ r → pair (sep-mono (λ r → ref {C = _ , hole-root} (w₁ , r))
              (λ r → ref {C = _ , hole-root} (w₂ , r)) r))
            (λ z → part₂ ℓ {P₁ = At q₁ (λ w → w) a} {P₂ = At q₂ (λ w → w) b}
              {Q = At p C (prod (own a) (own b))}
              (λ _ d o → pair (addr q₁) (addr q₂) , sep d z (prod (sep-mono own-at own-at o))))
            (sep-comm r))) .spec h f s (sep d z (sep d' r₁ r₂))) .spec h f s r

  -- 結果が参照を含まない関数に、`own` の中身を貸す。関数が `short`、`long` の順の仕様を満たせばよい。
  lends : (f : Fn (ref ℓ a ⊗ val b) (val c)) →
    ((x : ⟦ a ⟧ × ⟦ b ⟧) (g : Where (ref ℓ a ⊗ val b) x) (w : Val) →
      CountedTriple (cost f x) (Rep (ref ℓ a ⊗ val b) x g w) (exec f w)
        (After (ref ℓ a ⊗ val b) (val c) x g (⟦ f ⟧ᶠ x))) →
    (x : ⟦ a ⟧ × ⟦ b ⟧) (g : Where (val (own a) ⊗ val b) x) (w : Val) →
    CountedTriple (cost f x) (Rep (val (own a) ⊗ val b) x g w) (exec (lend f) w)
      (AfterAny (val (own a) ⊗ val b) (val (own a) ⊗ val c) x g
        (⟦ lend f ⟧ᶠ x .fst , λ _ _ → tt , tt))
  lends {ℓ = ℓ} {a = a} f H (x , z) g _ = counted λ where
    h fr s (pair (sep d (val (own {w = w} {p = p} r)) (val r'))) →
      triple-then (triple-conseq (λ r → pair (sep-mono (λ r → ref {C = _ , hole-root} (w , r)) val r))
          (H (x , z) (((p , []) , _ , hole-root) , tt) _) λ _ r → r)
        (λ _ → triple-pure λ where
          (after r) → still (λ _ _ o → o)
            (pair (sep-mono
              (λ t → val (own-at (back ℓ (At p (λ w → w) a) (⟦ f ⟧ᶠ (x , z) .snd) t)))
              (λ r → r) (sep-comm r))))
        .spec h fr s (sep d r r')

open Internal

-- どちらの順でも終えられる仕様は、`short`、`long` の順の仕様を導く。
any-after : ∀ {x g y w'} {k : Apart σ τ x y} →
  AfterAny σ τ x g (y , k) w' ⊢ After σ τ x g (y , λ q → k short q , k long) w'
any-after {σ = σ} {τ = τ} {x = x} {g = g} {y = y} {k = k} (after {g' = g'} r) =
  after (sep-mono (λ r → r)
    (any-seq {P = Owed τ y g' short} {P' = Owed σ x g short} {Q = Owed τ y g' long}
      {Q' = Owed σ x g long} {k₁ = k short} {k₂ = k long}) r)

-- `long`、`short` の順の仕様も導く。
any-rev : ∀ {x g y w'} {k : Apart σ τ x y} →
  AfterAny σ τ x g (y , k) w' ⊢ AfterRev σ τ x g (y , λ q → k long q , k short) w'
any-rev {σ = σ} {τ = τ} {x = x} {g = g} {y = y} {k = k} (after {g' = g'} r) =
  after (sep-mono (λ r → r)
    (λ t → any-seq {P = Owed τ y g' long} {P' = Owed σ x g long} {Q = Owed τ y g' short}
      {Q' = Owed σ x g short} {k₁ = k long} {k₂ = k short} (sep-comm t)) r)

-- 予想 1 の証明。
-- 部品は `prims` による。合成では、前の関数の残した二段の分離含意を、フレームに入れておく。
runs : Runs
runs (prim p) x g w = triple-conseq (λ r → r) (prims p x g w) λ _ → any-after
runs {σ} {ρ} (_⨾_ {τ = τ} f f') x g w = triple-conseq (λ r → r)
  (then-post (triple-conseq (λ r → r) (runs f x g w) λ _ → after-post)
    (λ g₁ w → triple-conseq (λ r → r) (runs f' y g₁ w) λ _ → after-post)
    (λ g₁ g₂ → seq-trans {P₂ = Owed ρ z g₂ short} {P₁ = Owed τ y g₁ short} {P₀ = Owed σ x g short}
      {Q₂ = Owed ρ z g₂ long} {Q₁ = Owed τ y g₁ long} {Q₀ = Owed σ x g long} {k' = k'} {k = k}))
  λ _ → post-after
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
  z = ⟦ f' ⟧ᶠ y .fst
  k' = ⟦ f' ⟧ᶠ y .snd
runs (first {σ = σ} {τ = τ} {ρ = ρ} f) (x , z) (g , g₀) w = triple-conseq (λ r → r)
  (first-post (λ w₁ → triple-conseq (λ r → r) (runs f x g w₁) λ _ → after-post)
    (λ g₁ → seq-frame {P = Owed τ y g₁ short} {P' = Owed σ x g short} {Q = Owed τ y g₁ long}
      {Q' = Owed σ x g long} {S = Owed ρ z g₀ short} {T = Owed ρ z g₀ long} {k = k}))
  λ _ → post-after
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
runs (branch f _) (inl x) g _ = counted λ where
  h fr s (inl r) →
    triple-conseq (λ r → r) (runs f x g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
runs (branch _ f) (inr y) g _ = counted λ where
  h fr s (inr r) →
    triple-conseq (λ r → r) (runs f y g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
runs (shorten {a = a}) x (l , C) _ = triple-pure λ where
  (ref r) → after {g' = l , C} (sep-mono (λ r → r)
    (λ { ε q _ o → emp-sep⁻ (λ _ d e → sep-emp {P = Points l C a q} (sep d o e)) })
    (sep-emp⁻ (ref {C = C} r)))
runs (lend f) x g w = triple-conseq (λ r → r) (lends f (runs f) x g w) λ _ → any-after

-- 予想 4 の証明。
plain-runs : PlainRuns
plain-runs (prim p) _ x = ⟦ p ⟧ᵖ x .snd , (λ _ → refl) , prims p x
plain-runs {σ} {ρ} (_⨾_ {τ = τ} f f') (pf , pf') x =
  (λ ℓ q → k ℓ (k' ℓ q)) ,
  (λ q → cong (λ m → K (m .fst) .fst , λ q' → K (m .fst) .snd (m .snd q')) (e' q) ∙
    cong (λ m → m .fst , λ q' → m .snd (k' long q')) (e (k' short q))) ,
  λ g w → triple-conseq (λ r → r)
    (then-post (triple-conseq (λ r → r) (H g w) λ _ → any-post)
      (λ g₁ w → triple-conseq (λ r → r) (H' g₁ w) λ _ → any-post)
      (λ g₁ g₂ r → sep-mono
        (gives-trans {P = Owed ρ z g₂ short} {Q = Owed τ y g₁ short} {S = Owed σ x g short}
          {k' = k' short} {k = k short})
        (gives-trans {P = Owed ρ z g₂ long} {Q = Owed τ y g₁ long} {S = Owed σ x g long}
          {k' = k' long} {k = k long})
        (shuffle r)))
    λ _ → post-any
  where
  y = ⟦ f ⟧ᶠ x .fst
  K = ⟦ f ⟧ᶠ x .snd
  z = ⟦ f' ⟧ᶠ y .fst
  IH = plain-runs f pf x
  IH' = plain-runs f' pf' y
  k = IH .fst
  e = IH .snd .fst
  H = IH .snd .snd
  k' = IH' .fst
  e' = IH' .snd .fst
  H' = IH' .snd .snd
plain-runs (first {σ = σ} {τ = τ} {ρ = ρ} f) pf (x , z) =
  (λ ℓ v → k ℓ (v .fst) , v .snd) ,
  (λ v → cong (λ m → (m .fst , v .snd) , λ v' → m .snd (v' .fst) , v' .snd) (e (v .fst))) ,
  λ (g , g₀) w → triple-conseq (λ r → r)
    (first-post (λ w₁ → triple-conseq (λ r → r) (H g w₁) λ _ → any-post)
      (λ g₁ → sep-mono
        (gives-frame {P = Owed τ y g₁ short} {Q = Owed σ x g short} {S = Owed ρ z g₀ short}
          {k = k short})
        (gives-frame {P = Owed τ y g₁ long} {Q = Owed σ x g long} {S = Owed ρ z g₀ long}
          {k = k long})))
    λ _ → post-any
  where
  y = ⟦ f ⟧ᶠ x .fst
  IH = plain-runs f pf x
  k = IH .fst
  e = IH .snd .fst
  H = IH .snd .snd
plain-runs (branch f _) (pf , _) (inl x) =
  let (k , e , H) = plain-runs f pf x in
  k , e , λ g _ → counted λ where
    h fr s (inl r) →
      triple-conseq (λ r → r) (H g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
plain-runs (branch _ f) (_ , pf) (inr y) =
  let (k , e , H) = plain-runs f pf y in
  k , e , λ g _ → counted λ where
    h fr s (inr r) →
      triple-conseq (λ r → r) (H g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
plain-runs (lend f) _ x = (λ _ _ → tt , tt) , (λ _ → refl) , lends f (runs f) x

-- `long` の参照を `short` として借り直し、すぐに使い終える関数。`lend` の外に `shorten` がある。
ended : Fn (ref long a ⊗ σ) σ
ended = first shorten ⨾ prim end

-- それでも、`ended` は、二つのライフタイムをどちらの順で終えてもよい仕様を満たす。
ended-any : (x : ⟦ a ⟧) (z : gives σ) (g : Where (ref long a ⊗ σ) (x , z)) (w : Val) →
  CountedTriple 0 (Rep (ref long a ⊗ σ) (x , z) g w) (exec (ended {a = a} {σ = σ}) w)
    (AfterAny (ref long a ⊗ σ) σ (x , z) g (z , λ ℓ q → keep long ℓ x , q))
ended-any {a = a} x z ((l , C) , _) _ = counted λ where
  h f s (pair (sep d (ref r) r')) →
    triple-pure (λ r → after (sep-mono (λ r → r)
        (λ r → sep-mono (λ r q d o → sep d r o) (λ r q d o → sep d r o) (keepP long (Points l C a) x r))
        (sep-comm r)))
      .spec h f s (sep d r r')

-- 予想 6 の反例。`ended` は、後方関数の等式も満たす。
-- 残す型 `σ` は、`short` の参照 `ref short u64` に取る。結果が `short` の参照を持つ場合の反例である。
plain-exactly-fails : ¬ PlainExactly
plain-exactly-fails H =
  H (ended {a = u64} {σ = ref short u64})
    (λ (x , z) → (λ ℓ q → keep long ℓ x , q) , (λ _ → refl) , ended-any x z) .fst

-- 予想 5 の反例。予想 5 は、仮定が弱いので、予想 6 より強い。
plain-only-fails : ¬ PlainOnly
plain-only-fails H = plain-exactly-fails λ f K → H f λ x → K x .fst , K x .snd .snd

-- `ended` は、`shorten` を使わない `prim end` と、純粋な意味も、機械での動きも同じである。
-- だから、`Plain` は、意味の同じ関数の間で保たれない、構文の条件である。
ended-meaning : (v : ⟦ a ⟧ × gives σ) →
  ⟦ ended {a = a} {σ = σ} ⟧ᶠ v ≡ ⟦ prim (end {ℓ = long} {a = a} {σ = σ}) ⟧ᶠ v
ended-meaning _ = refl

ended-exec : (w : Val) →
  exec (ended {a = a} {σ = σ}) w ≡ exec (prim (end {ℓ = long} {a = a} {σ = σ})) w
ended-exec (int _) = refl
ended-exec (pair _ _) = refl
ended-exec (inl _) = refl
ended-exec (inr _) = refl
ended-exec (addr _) = refl

-- `prim end` は条件 `Plain` を満たし、`ended` は満たさない。
end-plain : Plain (prim (end {ℓ = long} {a = a} {σ = σ}))
end-plain = tt

ended-not-plain : ¬ Plain (ended {a = a} {σ = σ})
ended-not-plain p = p .fst

private
  -- 空の断片は、どの領域も持たない。
  emp-nothing : emp h → (p : Addr) → h p ≡ nothing
  emp-nothing ε _ = refl

  -- 場所の表現は、その領域を持つ。
  points-owns : (l : Place) (C : Around l) {x : ⟦ a ⟧} →
    Points l C a x h → Σ[ v ∈ Val ] h (l .fst) ≡ just v
  points-owns l C (_ , sep {h₂ = h₂} _ pts _) =
    _ , cong (λ m → orElse m (h₂ (l .fst))) (single-same (l .fst) _)

  -- 断片 `h₁` が場所の表現を持つなら、`h₁` と交わらない断片は、
  -- その場所の表現を受け取って何も返さない分離含意を、持てない。
  no-sink : (l : Place) (C : Around l) (y : ⟦ a ⟧) (P : HProp Val) (k : ⟦ a ⟧ → Unit)
    {h₁ h₂ : Heap Val} → Disjoint h₁ h₂ → Points l C a y h₁ →
    (P ∗ Gives (Points l C a) (λ _ → emp) k) h₂ → ⊥
  no-sink {a = a} l C y P k {h₁ = h₁} d r (sep {h₂ = h₄} _ _ t) =
    ¬just≡nothing (sym (points-owns {a = a} l C r .snd) ∙
      orElse≡nothing (h₄ (l .fst)) (h₁ (l .fst))
        (emp-nothing (t y (disjoint-sym (disjoint-union-right-inv d .snd)) r) (l .fst)) .snd)

-- `long` を先に終える順の仕様は、`ref long a` を受け取って `ref short a` を返す型では、
-- どの断片でも成り立たない。`short` の参照が最後に返す場所の表現の、行き先がないからである。
rev-empty : ∀ {x : ⟦ a ⟧} {g m w' h'} → AfterRev (ref long a) (ref short a) x g m w' h' → ⊥
rev-empty {a = a} {x = x} {g = l , C} {m = y , k} (after (sep d (ref {l = l'} {C = C'} r) t)) =
  no-sink {a = a} l' C' y (Owed (ref long a) x (l , C) long (k tt .fst)) (k tt .snd) d r
    (fire (Owed (ref long a) x (l , C) long (k tt .fst) ∗
        Gives (Owed (ref short a) y (l' , C') short) (Owed (ref long a) x (l , C) short) (k tt .snd))
      (t tt))

-- だから、引数の表現を持つ断片 `h` と、それに合う割り当て器の状態 `s` が一つでもあれば、
-- `ref long a` を表す値から始めるどんな機械の計算も、その仕様を満たさない。
rev-fails : (mm : M Val) (x : ⟦ a ⟧) (g : Where (ref long a) x) (w : Val) (h : Heap Val) (s : State) →
  Rep (ref long a) x g w h → Valid h s →
  (n : ℕ) (m : Σ[ y ∈ ⟦ a ⟧ ] BackRev (ref long a) (ref short a) x y) →
  ¬ CountedTriple n (Rep (ref long a) x g w) mm (AfterRev (ref long a) (ref short a) x g m)
rev-fails mm x g w h s r v n m H =
  rev-empty (H .spec h ∅ s r (disjoint-empty-right h)
    (subst (λ h → Valid h s) (sym (union-empty h)) v) .snd .snd .snd .snd .snd .snd .fst)

-- 予想 2 の証明。
shorten-ordered : ShortenOrdered
shorten-ordered {a} x g w = rev-fails (exec (shorten {a = a}) w) x g w

private
  gives-discrete : (σ : RTy) → Discrete (gives σ)
  gives-discrete (val a) = discrete⟦ a ⟧
  gives-discrete (ref _ a) = discrete⟦ a ⟧
  gives-discrete (σ ⊗ τ) = discreteΣ (gives-discrete σ) λ _ → gives-discrete τ
  gives-discrete (σ ⊕ τ) = discrete⊎ (gives-discrete σ) (gives-discrete τ)
  gives-discrete (box σ) = gives-discrete σ

  at-discrete : (ℓ ℓ' : Life) → Discrete A → Discrete (at ℓ ℓ' A)
  at-discrete short short d = d
  at-discrete long long d = d
  at-discrete short long _ _ _ = yes refl
  at-discrete long short _ _ _ = yes refl

  owes-discrete : (σ : RTy) (x : gives σ) (ℓ : Life) → Discrete (owes σ x ℓ)
  owes-discrete (val _) _ _ _ _ = yes refl
  owes-discrete (ref ℓ a) _ ℓ' = at-discrete ℓ ℓ' discrete⟦ a ⟧
  owes-discrete (σ ⊗ τ) (x , y) ℓ = discreteΣ (owes-discrete σ x ℓ) λ _ → owes-discrete τ y ℓ
  owes-discrete (σ ⊕ _) (inl x) = owes-discrete σ x
  owes-discrete (_ ⊕ τ) (inr y) = owes-discrete τ y
  owes-discrete (box σ) x = owes-discrete σ x

-- 中身を変えずに返す。`decided` が要るのは、返す値の型に元があることだけで、どの元でもよい。
unchanged : (σ : RTy) (x : gives σ) (ℓ : Life) → owes σ x ℓ
unchanged (val _) _ _ = tt
unchanged (ref ℓ _) x ℓ' = keep ℓ ℓ' x
unchanged (σ ⊗ τ) (x , y) ℓ = unchanged σ x ℓ , unchanged τ y ℓ
unchanged (σ ⊕ _) (inl x) = unchanged σ x
unchanged (_ ⊕ τ) (inr y) = unchanged τ y
unchanged (box σ) x = unchanged σ x

-- 関数のやりとりは、前向きの関数と後方関数の組と同じものである。
callee-mor : CalleeMor
callee-mor = isoToEquiv (iso
  (λ c x → c x .fst , λ q → c x .snd q .fst , λ q' → c x .snd q .snd q' .fst)
  (λ m x → m x .fst , λ q → m x .snd q .fst , λ q' → m x .snd q .snd q' , tt)
  (λ _ → refl) (λ _ → refl))

-- 予想 3 の証明。`Signature.consistent-callee` を、三回のやりとりに使う。
consistent-mor : ConsistentMor (λ {σ} {τ} → callee-mor {σ} {τ})
consistent-mor {σ} {τ} c =
  let (f , h) = consistent-callee (signature σ τ) decided c in
  equivFun (callee-mor {σ} {τ}) f , h
  where
  decided : Decided (signature σ τ)
  decided x = gives-discrete τ , λ y →
    (unchanged τ y short , λ _ → unchanged τ y long , λ _ → tt) ,
    λ _ → owes-discrete σ x short , λ _ →
      (unchanged τ y long , λ _ → tt) , λ _ → owes-discrete σ x long , λ _ → tt , tt

-- 例。`long` の参照を `short` として借り直し、中身を入れ替えて、使い終える。
overwrite : Fn (ref long a ⊗ val a) (val a)
overwrite = first shorten ⨾ prim exchange ⨾ prim end

-- 前向きの値は、古い中身である。`long` の参照が最後に返す値は、書き込んだ値である。
_ : ∀ {x v : ⟦ u64 ⟧} → ⟦ overwrite {a = u64} ⟧ᶠ (x , v) .fst ≡ x
_ = refl

_ : ∀ {x v : ⟦ u64 ⟧} → ⟦ overwrite {a = u64} ⟧ᶠ (x , v) .snd tt .snd tt ≡ (v , tt)
_ = refl

-- `overwrite` に `long` で貸すと、領域の中身が入れ替わる。
_ : ∀ {x v : ⟦ u64 ⟧} → ⟦ lend (overwrite {a = u64}) ⟧ᶠ (x , v) .fst ≡ (v , x)
_ = refl

-- `runs` を、`overwrite` に貸す関数に当てる。確保は一度もしない。
_ : (x v : ⟦ u64 ⟧) (g : Where (val (own u64) ⊗ val u64) (x , v)) (w : Val) →
  CountedTriple 0 (Rep (val (own u64) ⊗ val u64) (x , v) g w) (exec (lend (overwrite {a = u64})) w)
    (After (val (own u64) ⊗ val u64) (val (own u64) ⊗ val u64) (x , v) g
      ((v , x) , λ _ → (tt , tt) , λ _ → tt , tt))
_ = λ x v → runs (lend overwrite) (x , v)

-- 例。対の二つの成分を、`short` と `long` で別々に借りる。
halves : Fn (ref long (prod (own a) (own b))) (ref short a ⊗ ref long b)
halves = prim both ⨾ first shorten

-- `short` の参照が `q` を、`long` の参照が `q'` を返すと、もとの `long` の参照は `(q , q')` を返す。
_ : ∀ {x y q q' : ⟦ u64 ⟧} →
  ⟦ halves {a = u64} {b = u64} ⟧ᶠ (x , y) .snd (q , tt) .snd (tt , q') ≡ (q , q')
_ = refl

-- `runs` を、`halves` に当てる。結果は、二つのライフタイムの参照を、両方持つ。
_ : (x : ⟦ u64 ⟧ × ⟦ u64 ⟧) (g : Where (ref long (prod (own u64) (own u64))) x) (w : Val) →
  CountedTriple 0 (Rep (ref long (prod (own u64) (own u64))) x g w)
    (exec (halves {a = u64} {b = u64}) w)
    (After (ref long (prod (own u64) (own u64))) (ref short u64 ⊗ ref long u64) x g
      (x , λ (q , _) → tt , λ (_ , q') → q , q'))
_ = runs halves

-- 例。`plain-runs` を、`short` の参照と `long` の参照を入れ替える関数に当てる。
-- 実行は、別々の二つの分離含意を残す。二つのライフタイムを、どちらの順で終えてもよい。
_ : (x : ⟦ u64 ⟧ × ⟦ u64 ⟧) (g : Where (ref short u64 ⊗ ref long u64) x) (w : Val) →
  CountedTriple 0 (Rep (ref short u64 ⊗ ref long u64) x g w)
    (exec (prim (swap {σ = ref short u64} {τ = ref long u64})) w)
    (AfterAny (ref short u64 ⊗ ref long u64) (ref long u64 ⊗ ref short u64) x g
      ((x .snd , x .fst) , λ _ (q , p) → p , q))
_ = λ x → plain-runs (prim swap) tt x .snd .snd

-- `lend` の中の `shorten` は、`plain-runs` を妨げない。
_ : (x v : ⟦ u64 ⟧) (g : Where (val (own u64) ⊗ val u64) (x , v)) (w : Val) →
  CountedTriple 0 (Rep (val (own u64) ⊗ val u64) (x , v) g w) (exec (lend (overwrite {a = u64})) w)
    (AfterAny (val (own u64) ⊗ val u64) (val (own u64) ⊗ val u64) (x , v) g
      ((v , x) , λ _ _ → tt , tt))
_ = λ x v → plain-runs (lend overwrite) tt (x , v) .snd .snd

-- 関数をつないだものにも、`plain-runs` を当てられる。対の二つの成分を借りて、入れ替える。
_ : (x : ⟦ u64 ⟧ × ⟦ u64 ⟧) (g : Where (ref long (prod (own u64) (own u64))) x) (w : Val) →
  CountedTriple 0 (Rep (ref long (prod (own u64) (own u64))) x g w)
    (exec (prim (both {ℓ = long} {a = u64} {b = u64}) ⨾ prim swap) w)
    (AfterAny (ref long (prod (own u64) (own u64))) (ref long u64 ⊗ ref long u64) x g
      ((x .snd , x .fst) , plain-runs (prim (both {ℓ = long} {a = u64} {b = u64}) ⨾ prim swap) (tt , tt) x .fst))
_ = λ x → plain-runs (prim both ⨾ prim swap) (tt , tt) x .snd .snd
