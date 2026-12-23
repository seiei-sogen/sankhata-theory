-- 二つのライフタイムを持つ参照
--
-- `FirstClass` の言語 `Fn` を、ライフタイムが二つの場合に広げる。
-- ライフタイムは `short` と `long` で、`short` が先に終わる。
-- 参照の型 `ref ℓ a` は、ライフタイム `ℓ` を持つ。
-- `shorten` は、`long` の参照を、`short` の参照として借り直す。
-- 言語は、部品 `Prim` をつなぐ形で与える。参照を入れる変数はない。参照の指す先に、参照は入らない。
-- 部品は、どれも、ライフタイムごとに別々に動く。二つのライフタイムをつなぐのは `shorten` だけである。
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
-- 予想は、型を返す定義として書く。
-- `Runs` は、機械での実行 `exec` が `⟦ f ⟧ᶠ` のとおりに動き、`short`、`long` の順に終えられることを言う。
-- `ShortenOrdered` は、`shorten` が、逆の順では、どんな後方関数の組についても仕様を満たさないことを言う。
-- `ConsistentMor` は、どの呼び出し側とも矛盾しない予言の関係が、`Mor` の元のグラフであることを言う。
-- `PlainRuns` は、`lend` の外に `shorten` のない関数が、どちらの順でも終えられることを言う。
-- `PlainOnly` は、その逆向きを言う。
open import SankhataTheory.Allocator

module SankhataTheory.TwoLifetimes (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax using (Ty; u64; prod; sum; own; Tm; Copy; word64)
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs)
open import SankhataTheory.Heap using (Heap)
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Reference L using (Around; Points)
open import SankhataTheory.FirstClass L using (place; matchPlace; through; variant; pointees)
open import SankhataTheory.Signature
  using (Signature; turn; end; Play; Callee; Consistent; graph)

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
-- 関数 `f` の実行は、メモリエラーを起こさずに停止し、`⟦ f ⟧ᶠ` のとおりに動く。
-- ライフタイムは、`short`、`long` の順に終える。終えるときに、機械は何もしない。
Runs : Type
Runs = ∀ {σ τ} (f : Fn σ τ) (x : gives σ) (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (After σ τ x g (⟦ f ⟧ᶠ x))

-- `long` を先に終える順の、後方関数の組と仕様。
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

-- 二つのライフタイムを、どちらの順で終えてもよい仕様。
-- `short` の参照と `long` の参照は、別々の分離含意で戻る。
data AfterAny (σ τ : RTy) (x : gives σ) (g : Where σ x) :
    Σ[ y ∈ gives τ ] Apart σ τ x y → Val → HProp Val where
  after : ∀ {y k g' w'} →
    (Rep τ y g' w' ∗
      (all λ q → Owed τ y g' short q −∗ Owed σ x g short (k short q)) ∗
      (all λ q → Owed τ y g' long q −∗ Owed σ x g long (k long q))) h →
    AfterAny σ τ x g (y , k) w' h

-- 予想 4。`lend` の外に `shorten` がない関数は、ライフタイムごとに別々の後方関数を持ち、
-- 二つのライフタイムを、どちらの順で終えてもよい。
-- 逆向き、つまり、どちらの順でも終えられる関数がこの形に書けることは、述べていない。
PlainRuns : Type
PlainRuns = ∀ {σ τ} (f : Fn σ τ) → Plain f → (x : gives σ) →
  Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) ×
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))

-- 予想 5。予想 4 の逆向き。
-- どちらの順でも終えられる関数は、`lend` の外に `shorten` を持たない。
PlainOnly : Type
PlainOnly = ∀ {σ τ} (f : Fn σ τ) →
  ((x : gives σ) → Σ[ k ∈ Apart σ τ x (⟦ f ⟧ᶠ x .fst) ]
    ((g : Where σ x) (w : Val) →
      CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k)))) →
  Plain f
