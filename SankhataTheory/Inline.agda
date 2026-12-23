-- 抽象化の展開
--
-- `letIn e₁ e₂` は、本体が `e₂` で引数が `e₁` の、一引数の関数の呼び出しと読める。
-- 呼び出しを手で展開した項 `inline e₁ e₂` は、`e₂` の変数 `0` に `e₁` を置いたものである。
-- 値に名前を付けるほかの構文 (`letPair`、`case`、`seq`) は、展開しない。
--
-- 引数の型が `own` を含むなら、展開しても、純粋な意味は変わらない。
-- 命令の回数は、`letIn` と変数が一つずつ減るだけで、ほかの種類は変わらない (`inline-same`)。
-- プログラムの中のそのような呼び出しを、内側から順にすべて展開すると、
-- `letIn` と変数が、そのうち動いたものの数だけ減る。ほかの種類は変わらない (`expand-same`)。
-- 回数は、型付けの導出の上で数えた合計である (`cost`)。
-- 引数を動かす時点が変わるので、同時に使う領域の数の最大は変わりうる (`Peak`)。
--
-- 機械の上では、適合性が呼び出しに与える三つ組を、展開した項も満たす (`run-inline`)。
-- 割り当て器は何でもよい。確保の順が入れ替わるので、返すアドレスまで同じとは限らない。
--
-- 呼び出しは引数を一度だけ動かす。展開した項は、変数を使うたびに引数を動かす (`inline-cost`)。
-- 型が `own` を含む変数は、どの道筋でも、ちょうど一度だけ使う (`used-once`)。
--
-- 引数の型が `own` を含まないなら、変数を使う回数は決まらない。
-- 二度使う本体で展開すると、確保の回数が増えたり、同じ領域を二度解放したりする。
-- 一度も使わない本体で展開すると、引数の確保がなくなる。例を最後に置く。
-- 引数が領域を持ち、本体がその値をちょうど一度使うときにも、減るのが `letIn` と変数の一つずつだけかどうかは、
-- 証明していない。
module SankhataTheory.Inline where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _·_; ·-identityˡ; +-assoc; +-comm; +-zero; inj-m+)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; decRec)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Conservation using (swap-left)
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Rep
import SankhataTheory.Machine
import SankhataTheory.Triple
import SankhataTheory.Adequacy

private variable
  A B C : Type
  Δ Δ' : List Ty
  u u' u₁ u₂ u₃ : Usage
  a σ τ : Ty
  e e₁ e₂ : Tm
  c : Cmd
  i j k m n : ℕ
  o : Bool

-- 項の変数を、すべて置き換える。
-- `θ k i` は、束縛を `k` 個くぐった先で、添字 `i` の変数に置く項である。
substitute : (ℕ → ℕ → Tm) → ℕ → Tm → Tm
substituteCmd : (ℕ → ℕ → Tm) → ℕ → Cmd → Cmd
substitute θ k (var i) = θ k i
substitute θ k (lit n) = lit n
substitute θ k (binop op e₁ e₂) = binop op (substitute θ k e₁) (substitute θ k e₂)
substitute θ k (pair e₁ e₂) = pair (substitute θ k e₁) (substitute θ k e₂)
substitute θ k (letPair e₁ e₂) = letPair (substitute θ k e₁) (substitute θ (suc (suc k)) e₂)
substitute θ k (inl e) = inl (substitute θ k e)
substitute θ k (inr e) = inr (substitute θ k e)
substitute θ k (case e e₁ e₂) =
  case (substitute θ k e) (substitute θ (suc k) e₁) (substitute θ (suc k) e₂)
substitute θ k (letIn e₁ e₂) = letIn (substitute θ k e₁) (substitute θ (suc k) e₂)
substitute θ k (alloc e) = alloc (substitute θ k e)
substitute θ k (free e) = free (substitute θ k e)
substitute θ k (replace e₁ e₂) = replace (substitute θ k e₁) (substitute θ k e₂)
substitute θ k (borrow e c) = borrow (substitute θ k e) (substituteCmd θ k c)
substituteCmd θ k (exchange e) = exchange (substitute θ k e)
substituteCmd θ k (ret e) = ret (substitute θ k e)
substituteCmd θ k (seq c₁ c₂) = seq (substituteCmd θ k c₁) (substituteCmd θ (suc k) c₂)
substituteCmd θ k (onFst c) = onFst (substituteCmd θ k c)
substituteCmd θ k (onSnd c) = onSnd (substituteCmd θ k c)
substituteCmd θ k (onOwn c) = onOwn (substituteCmd θ k c)
substituteCmd θ k (onSum c₁ c₂) = onSum (substituteCmd θ k c₁) (substituteCmd θ k c₂)

-- 添字の付け替え `ρ` を、束縛を一つくぐった先に移す。
under : (ℕ → ℕ) → ℕ → ℕ
under ρ zero = zero
under ρ (suc i) = suc (ρ i)

-- 内側の `k` 個の変数を変えず、ほかの変数の添字に `n` を足す。
raise : (n k : ℕ) → ℕ → ℕ
raise n zero i = n + i
raise n (suc k) = under (raise n k)

-- 項を、束縛を `n` 個くぐった先に移したもの。
weaken : ℕ → Tm → Tm
weaken n = substitute (λ k i → var (raise n k i)) 0

-- 添字 `k` の変数を取り除いたあとの、添字 `i` の変数の添字。
-- 取り除いた変数そのものなら、`nothing` である。
remove : (k i : ℕ) → Maybe ℕ
remove zero zero = nothing
remove zero (suc i) = just i
remove (suc k) zero = just zero
remove (suc k) (suc i) = map-Maybe suc (remove k i)

-- `letIn e₁ e₂` の展開。`e₂` の変数 `0` に `e₁` を置き、ほかの変数の添字を一つ減らす。
inline : (e₁ e₂ : Tm) → Tm
inline e₁ = substitute (λ k i → Maybe.rec (weaken k e₁) var (remove k i)) 0

-- 束縛を一つくぐった先では、置く項 `e₁` の変数の添字が一つ増える。
_ : ∀ n → inline (free (var 0)) (letIn (lit n) (replace (var 1) (var 2))) ≡
  letIn (lit n) (replace (free (var 1)) (var 1))
_ = λ _ → refl

-- 添字 `i` が `k` に等しければ `1`、等しくなければ `0`。
occurs : (k i : ℕ) → ℕ
occurs zero zero = 1
occurs zero (suc _) = 0
occurs (suc _) zero = 0
occurs (suc k) (suc i) = occurs k i

-- 導出を環境 `γ` で動かしたときに、添字 `k` の変数を使う回数。通った枝だけを数える。
uses : ℕ → HasType Δ u e τ → Env Δ → ℕ
usesCmd : ℕ → HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ
uses k (var {i = i} _) _ = occurs k i
uses k (lit _) _ = 0
uses k (binop _ d₁ d₂) γ = uses k d₁ γ + uses k d₂ γ
uses k (pair _ d₁ d₂) γ = uses k d₁ γ + uses k d₂ γ
uses k (letPair _ d₁ d₂) γ =
  uses k d₁ γ + uses (suc (suc k)) d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ)
uses k (inl d) γ = uses k d γ
uses k (inr d) γ = uses k d γ
uses k (case _ d d₁ d₂) γ = uses k d γ +
  ⊎.rec (λ x → uses (suc k) d₁ (x , γ)) (λ y → uses (suc k) d₂ (y , γ)) (denote d γ)
uses k (letIn _ d₁ d₂) γ = uses k d₁ γ + uses (suc k) d₂ (denote d₁ γ , γ)
uses k (alloc d) γ = uses k d γ
uses k (free d) γ = uses k d γ
uses k (replace _ d₁ d₂) γ = uses k d₁ γ + uses k d₂ γ
uses k (borrow _ d c) γ = uses k d γ + usesCmd k c (denote d γ) γ
usesCmd k (exchange d) _ γ = uses k d γ
usesCmd k (ret d) _ γ = uses k d γ
usesCmd k (seq _ c₁ c₂) x γ =
  usesCmd k c₁ x γ + usesCmd (suc k) c₂ (act c₁ x γ .fst) (act c₁ x γ .snd , γ)
usesCmd k (onFst c) (x , _) γ = usesCmd k c x γ
usesCmd k (onSnd c) (_ , y) γ = usesCmd k c y γ
usesCmd k (onOwn c) x γ = usesCmd k c x γ
usesCmd k (onSum c₁ _) (inl x) γ = usesCmd k c₁ x γ
usesCmd k (onSum _ c₂) (inr y) γ = usesCmd k c₂ y γ

private
  -- 添字 `k` の変数の型が `own` を含む。
  Owning : ℕ → List Ty → Type
  Owning _ [] = ⊥
  Owning zero (τ ∷ _) = ¬ Copy τ
  Owning (suc k) (_ ∷ Δ) = Owning k Δ

  -- 添字 `k` の変数を所有するなら `1`、所有しないなら `0`。
  owned : ℕ → Usage → ℕ
  owned _ [] = 0
  owned zero (o ∷ _) = if o then 1 else 0
  owned (suc k) (_ ∷ u) = owned k u

  split-owned : (k : ℕ) → Owning k Δ → Split Δ u u₁ u₂ →
    m ≡ owned k u₁ → n ≡ owned k u₂ → m + n ≡ owned k u
  split-owned zero _ (left _) p q = cong₂ _+_ p q
  split-owned zero _ (right _) p q = cong₂ _+_ p q
  split-owned zero h (both c _) _ _ = ⊥.rec (h c)
  split-owned zero _ (skip _) p q = cong₂ _+_ p q
  split-owned (suc k) h (left s) = split-owned k h s
  split-owned (suc k) h (right s) = split-owned k h s
  split-owned (suc k) h (both _ s) = split-owned k h s
  split-owned (suc k) h (skip s) = split-owned k h s

  discard-owned : (k : ℕ) → Owning k Δ → Discard Δ u → 0 ≡ owned k u
  discard-owned zero _ (skip _) = refl
  discard-owned zero h (copy c _) = ⊥.rec (h c)
  discard-owned (suc k) h (skip d) = discard-owned k h d
  discard-owned (suc k) h (copy _ d) = discard-owned k h d

  var-owned : (k : ℕ) → Owning k Δ → Var Δ u i τ → occurs k i ≡ owned k u
  var-owned zero _ (here _) = refl
  var-owned zero _ (there {o = false} _ _) = refl
  var-owned zero h (there {o = true} c _) = ⊥.rec (h c)
  var-owned (suc k) h (here d) = discard-owned k h d
  var-owned (suc k) h (there _ x) = var-owned k h x

  -- 型が `own` を含む変数を使う回数は、導出がそれを所有するかどうかだけで決まる。
  uses-owned : (k : ℕ) → Owning k Δ → (d : HasType Δ u e τ) (γ : Env Δ) → uses k d γ ≡ owned k u
  usesCmd-owned : (k : ℕ) → Owning k Δ → (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) →
    usesCmd k d x γ ≡ owned k u
  uses-owned k h (var x) _ = var-owned k h x
  uses-owned k h (lit d) _ = discard-owned k h d
  uses-owned k h (binop s d₁ d₂) γ =
    split-owned k h s (uses-owned k h d₁ γ) (uses-owned k h d₂ γ)
  uses-owned k h (pair s d₁ d₂) γ =
    split-owned k h s (uses-owned k h d₁ γ) (uses-owned k h d₂ γ)
  uses-owned k h (letPair s d₁ d₂) γ =
    split-owned k h s (uses-owned k h d₁ γ) (uses-owned (suc (suc k)) h d₂ _)
  uses-owned k h (inl d) γ = uses-owned k h d γ
  uses-owned k h (inr d) γ = uses-owned k h d γ
  uses-owned k h (case {u₂ = u₂} s d d₁ d₂) γ =
    split-owned k h s (uses-owned k h d γ) (either (denote d γ))
    where
    either : ∀ v →
      ⊎.rec (λ x → uses (suc k) d₁ (x , γ)) (λ y → uses (suc k) d₂ (y , γ)) v ≡ owned k u₂
    either (inl x) = uses-owned (suc k) h d₁ (x , γ)
    either (inr y) = uses-owned (suc k) h d₂ (y , γ)
  uses-owned k h (letIn s d₁ d₂) γ =
    split-owned k h s (uses-owned k h d₁ γ) (uses-owned (suc k) h d₂ _)
  uses-owned k h (alloc d) γ = uses-owned k h d γ
  uses-owned k h (free d) γ = uses-owned k h d γ
  uses-owned k h (replace s d₁ d₂) γ =
    split-owned k h s (uses-owned k h d₁ γ) (uses-owned k h d₂ γ)
  uses-owned k h (borrow s d c) γ =
    split-owned k h s (uses-owned k h d γ) (usesCmd-owned k h c _ γ)
  usesCmd-owned k h (exchange d) _ γ = uses-owned k h d γ
  usesCmd-owned k h (ret d) _ γ = uses-owned k h d γ
  usesCmd-owned k h (seq s c₁ c₂) x γ =
    split-owned k h s (usesCmd-owned k h c₁ x γ) (usesCmd-owned (suc k) h c₂ _ _)
  usesCmd-owned k h (onFst c) (x , _) γ = usesCmd-owned k h c x γ
  usesCmd-owned k h (onSnd c) (_ , y) γ = usesCmd-owned k h c y γ
  usesCmd-owned k h (onOwn c) x γ = usesCmd-owned k h c x γ
  usesCmd-owned k h (onSum c₁ _) (inl x) γ = usesCmd-owned k h c₁ x γ
  usesCmd-owned k h (onSum _ c₂) (inr y) γ = usesCmd-owned k h c₂ y γ

-- 型が `own` を含む変数は、どの道筋でも、ちょうど一度だけ使う。
used-once : ¬ Copy σ → (d : HasType (σ ∷ Δ) (true ∷ u) e τ) (γ : Env (σ ∷ Δ)) → uses 0 d γ ≡ 1
used-once = uses-owned 0

private
  -- コスト。命令の種類ごとの値段から決まる。
  Cost : Type
  Cost = Prices → ℕ

  none : Cost
  none _ = 0

  -- 変数を一度使うコストと、呼び出し一つのコスト。
  use call : Cost
  use ω = ω var
  call ω = ω var + ω letIn

  _⊕_ : Cost → Cost → Cost
  (l ⊕ l') ω = l ω + l' ω

  -- 導出を動かしたときの、コストと純粋な値の組。
  measure : HasType Δ u e τ → Env Δ → Cost × ⟦ τ ⟧
  measure d γ = (λ ω → cost ω d γ) , denote d γ

  measureCmd : HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → Cost × (⟦ a ⟧ × ⟦ τ ⟧)
  measureCmd c x γ = (λ ω → costCmd ω c x γ) , act c x γ

  -- `w'` の値は `w` の値に等しい。
  -- `w'` のコストは、`w` のコストに `p` を `n` 回足し、`q` を `n` 回引いたものである。
  record Extra (p q : Cost) (n : ℕ) (w' w : Cost × A) : Type where
    constructor extra
    field
      value : w' .snd ≡ w .snd
      count : ∀ ω → w' .fst ω + n · q ω ≡ n · p ω + w .fst ω

  open Extra

  private variable
    p q : Cost
    w w' : Cost × A

  distribute : (n n' p k k' : ℕ) → n · p + k + (n' · p + k') ≡ (n + n') · p + (k + k')
  distribute n n' p k k' = solveℕ!

  gather : (n n' q k k' : ℕ) → k + k' + (n + n') · q ≡ k + n · q + (k' + n' · q)
  gather n n' q k k' = solveℕ!

  -- 命令 `i` を一つ動かし、値に `h` を当てる。
  andAlso : (i : Instr) (h : A → B) → Extra p q n w' w →
    Extra p q n ((λ ω → ω i + w' .fst ω) , h (w' .snd)) ((λ ω → ω i + w .fst ω) , h (w .snd))
  andAlso {p = p} {n = n} i h r = extra (cong h (r .value))
    λ ω → sym (+-assoc (ω i) _ _) ∙ cong (ω i +_) (r .count ω) ∙ swap-left (ω i) (n · p ω) _

  -- 命令 `i` を一つ動かす。値は変えない。
  tick : (i : Instr) → Extra p q n w' w →
    Extra p q n ((λ ω → ω i + w' .fst ω) , w' .snd) ((λ ω → ω i + w .fst ω) , w .snd)
  tick i = andAlso i λ v → v

  -- 二つの計算を順に動かす。二つ目の計算は、一つ目の値で決まる。
  andThen : {f' f : A → Cost × B} {n' : A → ℕ} (h : A → B → C) →
    Extra p q n w' w → (∀ x → Extra p q (n' x) (f' x) (f x)) →
    Extra p q (n + n' (w .snd)) (w' .fst ⊕ f' (w' .snd) .fst , h (w' .snd) (f' (w' .snd) .snd))
      (w .fst ⊕ f (w .snd) .fst , h (w .snd) (f (w .snd) .snd))
  andThen {p = p} {q = q} {n = n} {w' = l , x} {f' = f'} {f = f} {n' = n'} h r s = extra
    (cong₂ h (r .value) (s _ .value ∙ cong (λ x → f x .snd) (r .value)))
    λ ω → cong (λ x' → l ω + f' x .fst ω + (n + n' x') · q ω) (sym (r .value)) ∙
      gather n (n' x) (q ω) (l ω) (f' x .fst ω) ∙
      cong₂ _+_ (r .count ω)
        (s _ .count ω ∙ cong (λ x → n' x · p ω + f x .fst ω) (r .value)) ∙
      distribute n (n' _) (p ω) _ _

  -- 和の値で分岐する。
  branch : {f' f : A → Cost × C} {g' g : B → Cost × C} {n : A → ℕ} {n' : B → ℕ} →
    (∀ x → Extra p q (n x) (f' x) (f x)) → (∀ y → Extra p q (n' y) (g' y) (g y)) →
    (v : A ⊎ B) → Extra p q (⊎.rec n n' v)
      ((λ ω → ⊎.rec (λ x → f' x .fst ω) (λ y → g' y .fst ω) v) ,
        ⊎.rec (λ x → f' x .snd) (λ y → g' y .snd) v)
      ((λ ω → ⊎.rec (λ x → f x .fst ω) (λ y → g y .fst ω) v) ,
        ⊎.rec (λ x → f x .snd) (λ y → g y .snd) v)
  branch q _ (inl x) = q x
  branch _ r (inr y) = r y

  -- 変数を置き換える前と、置き換えた後の、文脈の関係。
  -- 前の項は `Δ` の変数のうち `u` を、後の項は `Δ'` の変数のうち `u'` を所有する。
  -- 前の環境と、置いた項のコストは、後の環境から決まる。
  Relation : Type₁
  Relation = (Δ Δ' : List Ty) → (Env Δ' → Env Δ) → (Env Δ' → Cost) → Usage → Usage → Type

  private variable
    ρ : ℕ → ℕ
    g : Env Δ' → Env Δ
    π : Env Δ' → Cost

  -- 前の使用を `u₁` と `u₂` に分けると、後の使用 `u'` も二つに分かれる。
  record Halves (S : Usage → Usage → Type) (Δ' : List Ty) (u₁ u₂ u' : Usage) : Type where
    constructor halves
    field
      {v₁ v₂} : Usage
      split : Split Δ' u' v₁ v₂
      one : S u₁ v₁
      two : S u₂ v₂

  -- 束縛を一つくぐった先でも、同じように分かれる。
  bind-halves : {S S' : Usage → Usage → Type} → (∀ {o u u'} → S u u' → S' (o ∷ u) (o ∷ u')) →
    (∀ {u₁ u₂} → Split Δ u u₁ u₂ → Halves S Δ' u₁ u₂ u') →
    Split (τ ∷ Δ) (o ∷ u) u₁ u₂ → Halves S' (τ ∷ Δ') u₁ u₂ (o ∷ u')
  bind-halves f H (left s) = let (halves s' r₁ r₂) = H s in halves (left s') (f r₁) (f r₂)
  bind-halves f H (right s) = let (halves s' r₁ r₂) = H s in halves (right s') (f r₁) (f r₂)
  bind-halves f H (both c s) = let (halves s' r₁ r₂) = H s in halves (both c s') (f r₁) (f r₂)
  bind-halves f H (skip s) = let (halves s' r₁ r₂) = H s in halves (skip s') (f r₁) (f r₂)

  -- 変数の置き換え `θ` の型付け。`S k` は、束縛を `k` 個くぐった先での、前と後の関係である。
  -- 置いた項のコストを払うのは、添字 `k` の変数を使うときだけで、変数を使うコストは払わない。
  record Replacement (θ : ℕ → ℕ → Tm) : Type₁ where
    field
      S : ℕ → Relation
      bind : S k Δ Δ' g π u u' → S (suc k) (τ ∷ Δ) (τ ∷ Δ')
        (λ γ → γ .fst , g (γ .snd)) (λ γ → π (γ .snd)) (true ∷ u) (true ∷ u')
      halve : S k Δ Δ' g π u u' → Split Δ u u₁ u₂ → Halves (S k Δ Δ' g π) Δ' u₁ u₂ u'
      discard : S k Δ Δ' g π u u' → Discard Δ u → Discard Δ' u'
      leaf : S k Δ Δ' g π u u' → (x : Var Δ u i τ) → Σ[ d ∈ HasType Δ' u' (θ k i) τ ]
        (∀ γ → Extra (π γ) use (occurs k i) (measure d γ) (use , get x (g γ)))

  module _ {θ : ℕ → ℕ → Tm} (T : Replacement θ) where
    open Replacement T

    -- 置き換えた項に型が付き、純粋な値は変わらない。
    -- コストは、添字 `k` の変数を使う回数だけ、置いた項のコストを足し、変数のコストを引いたものになる。
    typed : S k Δ Δ' g π u u' → (d : HasType Δ u e τ) →
      Σ[ d' ∈ HasType Δ' u' (substitute θ k e) τ ]
        (∀ γ → Extra (π γ) use (uses k d (g γ)) (measure d' γ) (measure d (g γ)))
    typedCmd : S k Δ Δ' g π u u' → (d : HasCmd Δ u a c τ) →
      Σ[ d' ∈ HasCmd Δ' u' a (substituteCmd θ k c) τ ]
        (∀ x γ → Extra (π γ) use (usesCmd k d x (g γ)) (measureCmd d' x γ) (measureCmd d x (g γ)))
    typed r (var x) = leaf r x
    typed r (lit d) = lit (discard r d) , λ _ → extra refl λ _ → +-zero _
    typed r (binop {op = op} s d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d₁' , p) = typed r₁ d₁
          (d₂' , q) = typed r₂ d₂
      in binop s' d₁' d₂' , λ γ → tick binop (andThen (eval op) (p γ) λ _ → q γ)
    typed r (pair s d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d₁' , p) = typed r₁ d₁
          (d₂' , q) = typed r₂ d₂
      in pair s' d₁' d₂' , λ γ → tick pair (andThen _,_ (p γ) λ _ → q γ)
    typed r (letPair s d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d₁' , p) = typed r₁ d₁
          (d₂' , q) = typed (bind (bind r₂)) d₂
      in letPair s' d₁' d₂' , λ γ →
        tick letPair (andThen (λ _ v → v) (p γ) λ (x , y) → q (y , x , γ))
    typed r (inl d) = let (d' , p) = typed r d in inl d' , λ γ → andAlso inl inl (p γ)
    typed r (inr d) = let (d' , p) = typed r d in inr d' , λ γ → andAlso inr inr (p γ)
    typed r (case s d d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d' , p) = typed r₁ d
          (d₁' , q₁) = typed (bind r₂) d₁
          (d₂' , q₂) = typed (bind r₂) d₂
      in case s' d' d₁' d₂' , λ γ →
        tick case (andThen (λ _ v → v) (p γ) (branch (λ x → q₁ (x , γ)) λ y → q₂ (y , γ)))
    typed r (letIn s d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d₁' , p) = typed r₁ d₁
          (d₂' , q) = typed (bind r₂) d₂
      in letIn s' d₁' d₂' , λ γ → tick letIn (andThen (λ _ v → v) (p γ) λ x → q (x , γ))
    typed r (alloc d) =
      let (d' , p) = typed r d in alloc d' , λ γ → tick alloc (p γ)
    typed r (free d) =
      let (d' , p) = typed r d in free d' , λ γ → tick free (p γ)
    typed r (replace s d₁ d₂) =
      let (halves s' r₁ r₂) = halve r s
          (d₁' , p) = typed r₁ d₁
          (d₂' , q) = typed r₂ d₂
      in replace s' d₁' d₂' , λ γ → tick replace (andThen (λ x y → y , x) (p γ) λ _ → q γ)
    typed r (borrow s d c) =
      let (halves s' r₁ r₂) = halve r s
          (d' , p) = typed r₁ d
          (c' , q) = typedCmd r₂ c
      in borrow s' d' c' , λ γ → tick borrow (andThen (λ _ v → v) (p γ) λ x → q x γ)
    typedCmd r (exchange d) =
      let (d' , p) = typed r d in exchange d' , λ x γ → andAlso exchange (_, x) (p γ)
    typedCmd r (ret d) = let (d' , p) = typed r d in ret d' , λ x γ → andAlso ret (x ,_) (p γ)
    typedCmd r (seq s c₁ c₂) =
      let (halves s' r₁ r₂) = halve r s
          (c₁' , p) = typedCmd r₁ c₁
          (c₂' , q) = typedCmd (bind r₂) c₂
      in seq s' c₁' c₂' , λ x γ → tick seq (andThen (λ _ v → v) (p x γ) λ (y , v) → q y (v , γ))
    typedCmd r (onFst c) = let (c' , p) = typedCmd r c in
      onFst c' , λ (x , y) γ → andAlso onFst (λ (x , v) → (x , y) , v) (p x γ)
    typedCmd r (onSnd c) = let (c' , p) = typedCmd r c in
      onSnd c' , λ (x , y) γ → andAlso onSnd (λ (y , v) → (x , y) , v) (p y γ)
    typedCmd r (onOwn c) = let (c' , p) = typedCmd r c in onOwn c' , λ x γ → tick onOwn (p x γ)
    typedCmd r (onSum c₁ c₂) =
      let (c₁' , p) = typedCmd r c₁
          (c₂' , q) = typedCmd r c₂
      in onSum c₁' c₂' , λ where
        (inl x) γ → andAlso onSum (λ (x , v) → inl x , v) (p x γ)
        (inr y) γ → andAlso onSum (λ (y , v) → inr y , v) (q y γ)

  -- `Δ` に変数を差し込むと `Δ'` になり、添字は `ρ` で付け替わる。
  -- `u'` は、`u` に、捨ててよい変数の所有を足したものである。
  data Weaken : (ℕ → ℕ) → (Δ Δ' : List Ty) → (Env Δ' → Env Δ) → Usage → Usage → Type where
    nil : Weaken ρ [] [] (λ γ → γ) [] []
    bind : Weaken ρ Δ Δ' g u u' →
      Weaken (under ρ) (τ ∷ Δ) (τ ∷ Δ') (λ γ → γ .fst , g (γ .snd)) (o ∷ u) (o ∷ u')
    -- もとからある変数の所有を足す。
    more : Copy τ → Weaken ρ Δ Δ' g u u' →
      Weaken (under ρ) (τ ∷ Δ) (τ ∷ Δ') (λ γ → γ .fst , g (γ .snd)) (false ∷ u) (true ∷ u')
    -- 新しい変数を差し込む。
    new : Droppable o τ → Weaken ρ Δ Δ' g u u' →
      Weaken (λ i → suc (ρ i)) Δ (τ ∷ Δ') (λ γ → g (γ .snd)) u (o ∷ u')

  weaken-halve : Weaken ρ Δ Δ' g u u' → Split Δ u u₁ u₂ → Halves (Weaken ρ Δ Δ' g) Δ' u₁ u₂ u'
  weaken-halve nil nil = halves nil nil nil
  weaken-halve (bind w) s = bind-halves bind (weaken-halve w) s
  weaken-halve (more c w) (skip s) =
    let (halves s' w₁ w₂) = weaken-halve w s in halves (both c s') (more c w₁) (more c w₂)
  weaken-halve (new {o = false} c w) s =
    let (halves s' w₁ w₂) = weaken-halve w s in halves (skip s') (new c w₁) (new c w₂)
  weaken-halve (new {o = true} c w) s =
    let (halves s' w₁ w₂) = weaken-halve w s in halves (both c s') (new c w₁) (new c w₂)

  weaken-discard : Weaken ρ Δ Δ' g u u' → Discard Δ u → Discard Δ' u'
  weaken-discard nil d = d
  weaken-discard (bind w) (skip d) = skip (weaken-discard w d)
  weaken-discard (bind w) (copy c d) = copy c (weaken-discard w d)
  weaken-discard (more c w) (skip d) = copy c (weaken-discard w d)
  weaken-discard (new {o = false} _ w) d = skip (weaken-discard w d)
  weaken-discard (new {o = true} c w) d = copy c (weaken-discard w d)

  weaken-var : Weaken ρ Δ Δ' g u u' → (x : Var Δ u i τ) →
    Σ[ x' ∈ Var Δ' u' (ρ i) τ ] ((γ : Env Δ') → get x' γ ≡ get x (g γ))
  weaken-var (bind w) (here d) = here (weaken-discard w d) , λ _ → refl
  weaken-var (bind w) (there c x) =
    let (x' , q) = weaken-var w x in there c x' , λ γ → q (γ .snd)
  weaken-var (more c w) (there _ x) =
    let (x' , q) = weaken-var w x in there c x' , λ γ → q (γ .snd)
  weaken-var (new c w) x = let (x' , q) = weaken-var w x in there c x' , λ γ → q (γ .snd)

  -- `weaken` は、変数を変数で置き換えるので、コストを変えない。
  weakening : (n : ℕ) → Replacement (λ k i → var (raise n k i))
  weakening n = record
    { S = λ k Δ Δ' g π u u' → Weaken (raise n k) Δ Δ' g u u' × (∀ γ → π γ ≡ use)
    ; bind = λ (w , z) → bind w , λ γ → z (γ .snd)
    ; halve = λ (w , z) s →
        let (halves s' w₁ w₂) = weaken-halve w s in halves s' (w₁ , z) (w₂ , z)
    ; discard = λ (w , _) → weaken-discard w
    ; leaf = λ {k = k} {i = i} (w , z) x → let (x' , q) = weaken-var w x in
        var x' , λ γ → extra (q γ) λ ω →
          +-comm (ω var) _ ∙ cong (λ p → occurs k i · p ω + ω var) (sym (z γ))
    }

  under-id : under (λ i → i) ≡ (λ i → i)
  under-id = funExt λ where
    zero → refl
    (suc _) → refl

  stay : Weaken (under (λ i → i)) Δ Δ' g u u' → Weaken (λ i → i) Δ Δ' g u u'
  stay {Δ = Δ} {Δ' = Δ'} {g = g} {u = u} {u' = u'} = subst (λ ρ → Weaken ρ Δ Δ' g u u') under-id

  -- 捨ててよい変数 `u₂` の所有は、足してもよい。
  absorb : Split Δ u u₁ u₂ → Discard Δ u₂ → Weaken (λ i → i) Δ Δ (λ γ → γ) u₁ u
  absorb nil nil = nil
  absorb (left s) (skip d) = stay (bind (absorb s d))
  absorb (right s) (copy c d) = stay (more c (absorb s d))
  absorb (both _ s) (copy _ d) = stay (bind (absorb s d))
  absorb (skip s) (skip d) = stay (bind (absorb s d))

  -- 捨ててよい変数は、両方に渡してもよい。
  duplicate : Discard Δ u → Split Δ u u u
  duplicate nil = nil
  duplicate (skip d) = skip (duplicate d)
  duplicate (copy c d) = both c (duplicate d)

  -- `Split` は可換で、結合的である。
  split-comm : Split Δ u u₁ u₂ → Split Δ u u₂ u₁
  split-comm nil = nil
  split-comm (left s) = right (split-comm s)
  split-comm (right s) = left (split-comm s)
  split-comm (both c s) = both c (split-comm s)
  split-comm (skip s) = skip (split-comm s)

  split-assoc : Split Δ u u₁ u' → Split Δ u' u₂ u₃ →
    Σ[ v ∈ Usage ] Split Δ u v u₃ × Split Δ v u₁ u₂
  split-assoc nil nil = _ , nil , nil
  split-assoc (left s) (skip t) = let (_ , s' , t') = split-assoc s t in _ , left s' , left t'
  split-assoc (right s) (left t) = let (_ , s' , t') = split-assoc s t in _ , left s' , right t'
  split-assoc (right s) (right t) = let (_ , s' , t') = split-assoc s t in _ , right s' , skip t'
  split-assoc (right s) (both c t) = let (_ , s' , t') = split-assoc s t in _ , both c s' , right t'
  split-assoc (both c s) (left t) = let (_ , s' , t') = split-assoc s t in _ , left s' , both c t'
  split-assoc (both c s) (right t) = let (_ , s' , t') = split-assoc s t in _ , both c s' , left t'
  split-assoc (both c s) (both _ t) =
    let (_ , s' , t') = split-assoc s t in _ , both c s' , both c t'
  split-assoc (skip s) (skip t) = let (_ , s' , t') = split-assoc s t in _ , skip s' , skip t'

  -- 引数の導出 `d₁` を、変数に置く。
  -- 引数の値を複製できるなら、`d₁` が所有する変数も、どれも複製できるとする。
  module _ {Δ₀ : List Ty} {v : Usage} (d₁ : HasType Δ₀ v e₁ σ) (dup : Copy σ → Discard Δ₀ v) where

    -- 添字 `k` の変数を `d₁` で置き換える前と後の関係。
    data Put : ℕ → Relation where
      -- 前の項が、置き換える変数を所有する。後の項は、代わりに `d₁` の変数を所有する。
      used : Split Δ₀ u v u₂ →
        Put 0 (σ ∷ Δ₀) Δ₀ (λ γ → denote d₁ γ , γ) (λ γ → measure d₁ γ .fst) (true ∷ u₂) u
      unused :
        Put 0 (σ ∷ Δ₀) Δ₀ (λ γ → denote d₁ γ , γ) (λ γ → measure d₁ γ .fst) (false ∷ u) u
      bind : Put k Δ Δ' g π u u' → Put (suc k) (τ ∷ Δ) (τ ∷ Δ')
        (λ γ → γ .fst , g (γ .snd)) (λ γ → π (γ .snd)) (o ∷ u) (o ∷ u')

    put-halve : Put k Δ Δ' g π u u' → Split Δ u u₁ u₂ → Halves (Put k Δ Δ' g π) Δ' u₁ u₂ u'
    put-halve (used s) (left t) =
      let (_ , s' , t') = split-assoc s t in halves s' (used t') unused
    put-halve (used s) (right t) =
      let (_ , s' , t') = split-assoc s (split-comm t) in halves (split-comm s') unused (used t')
    put-halve (used s) (both c t) =
      let (_ , s₁ , t₁) = split-assoc (split-comm s) (duplicate (dup c))
          (_ , s₂ , t₂) = split-assoc (split-comm t₁) (split-comm t)
          (_ , s₃ , t₃) = split-assoc (split-comm s₁) (split-comm s₂)
      in halves s₃ (used t₃) (used t₂)
    put-halve unused (skip s) = halves s unused unused
    put-halve (bind r) s = bind-halves bind (put-halve r) s

    put-discard : Put k Δ Δ' g π u u' → Discard Δ u → Discard Δ' u'
    put-discard (used s) (copy c d) = weaken-discard (absorb (split-comm s) (dup c)) d
    put-discard unused (skip d) = d
    put-discard (bind r) (skip d) = skip (put-discard r d)
    put-discard (bind r) (copy c d) = copy c (put-discard r d)

    -- 変数を置き換えた結果。束縛を `k` 個くぐった先に移した `d₁` か、ほかの変数である。
    data Leaf (k : ℕ) (Δ' : List Ty) (u' : Usage) :
        Maybe ℕ → ℕ → (τ : Ty) → (Env Δ' → ⟦ τ ⟧) → (Env Δ' → Cost) → Type where
      found : Weaken (raise k 0) Δ₀ Δ' g v u' →
        Leaf k Δ' u' nothing 1 σ (λ γ → denote d₁ (g γ)) (λ γ → measure d₁ (g γ) .fst)
      other : {f : Env Δ' → ⟦ τ ⟧} (x : Var Δ' u' j τ) → (∀ γ → get x γ ≡ f γ) →
        Leaf k Δ' u' (just j) 0 τ f π

    bind-leaf : {f : Env Δ' → ⟦ τ ⟧} {j' : Maybe ℕ} → Droppable o a → Leaf k Δ' u' j' n τ f π →
      Leaf (suc k) (a ∷ Δ') (o ∷ u') (map-Maybe suc j') n τ (λ γ → f (γ .snd)) (λ γ → π (γ .snd))
    bind-leaf c (found w) = found (new c w)
    bind-leaf c (other x q) = other (there c x) λ γ → q (γ .snd)

    put-leaf : Put k Δ Δ' g π u u' → (x : Var Δ u i τ) →
      Leaf k Δ' u' (remove k i) (occurs k i) τ (λ γ → get x (g γ)) π
    put-leaf (used s) (here d) = found (absorb s d)
    put-leaf (used s) (there c x) =
      let (x' , q) = weaken-var (absorb (split-comm s) (dup c)) x in other x' q
    put-leaf unused (there _ x) = other x λ _ → refl
    put-leaf (bind r) (here d) = other (here (put-discard r d)) λ _ → refl
    put-leaf (bind r) (there c x) = bind-leaf c (put-leaf r x)

    leaf-typed : {f : Env Δ' → ⟦ τ ⟧} {j' : Maybe ℕ} → Leaf k Δ' u' j' n τ f π →
      Σ[ d ∈ HasType Δ' u' (Maybe.rec (weaken k e₁) var j') τ ]
        (∀ γ → Extra (π γ) use n (measure d γ) (use , f γ))
    leaf-typed {k = k} (found {g = g} w) =
      let (d , q) = typed (weakening k) (w , λ _ → refl) d₁ in d , λ γ →
        extra (q γ .value) λ ω → once (uses 0 d₁ (g γ)) (ω var) (q γ .count ω)
      where
      once : (n k : ℕ) {i j : ℕ} → i + n · k ≡ n · k + j → i + 1 · k ≡ 1 · j + k
      once n k e = cong₂ _+_ (inj-m+ {m = n · k} (+-comm (n · k) _ ∙ e) ∙ sym (·-identityˡ _))
        (·-identityˡ k)
    leaf-typed (other x q) = var x , λ γ → extra (q γ) λ _ → +-zero _

    -- `inline` が使う置き換えの型付け。
    inlining : Replacement (λ k i → Maybe.rec (weaken k e₁) var (remove k i))
    inlining = record
      { S = Put ; bind = bind ; halve = put-halve ; discard = put-discard
      ; leaf = λ r x → leaf-typed (put-leaf r x) }

-- 展開した項は、変数を使う回数だけ、変数を使うコストの代わりに、引数のコストを払う。
-- 純粋な意味は変わらない。
-- 引数の値を複製できるときは、引数が所有する変数も、どれも複製できると仮定する。
-- この仮定がないと、展開した項に型が付くとは限らない。
inline-cost : (s : Split Δ u u₁ u₂) (d₁ : HasType Δ u₁ e₁ σ)
  (d₂ : HasType (σ ∷ Δ) (true ∷ u₂) e₂ τ) → (Copy σ → Discard Δ u₁) →
  Σ[ d ∈ HasType Δ u (inline e₁ e₂) τ ]
    ((γ : Env Δ) → denote d γ ≡ denote (letIn s d₁ d₂) γ) ×
    ((ω : Prices) (γ : Env Δ) → cost ω d γ + uses 0 d₂ (denote d₁ γ , γ) · ω var ≡
      uses 0 d₂ (denote d₁ γ , γ) · cost ω d₁ γ + cost ω d₂ (denote d₁ γ , γ))
inline-cost s d₁ d₂ dup =
  let (d , q) = typed (inlining d₁ dup) (used s) d₂
  in d , (λ γ → q γ .value) , λ ω γ → q γ .count ω

-- 引数の型が `own` を含むなら、展開しても、純粋な意味は変わらない。
-- コストは、`letIn` 一つと、変数一つを使う分だけ減る。
inline-same : (s : Split Δ u u₁ u₂) (d₁ : HasType Δ u₁ e₁ σ)
  (d₂ : HasType (σ ∷ Δ) (true ∷ u₂) e₂ τ) → ¬ Copy σ →
  Σ[ d ∈ HasType Δ u (inline e₁ e₂) τ ]
    ((γ : Env Δ) → denote d γ ≡ denote (letIn s d₁ d₂) γ) ×
    ((ω : Prices) (γ : Env Δ) → cost ω d γ + (ω var + ω letIn) ≡ cost ω (letIn s d₁ d₂) γ)
inline-same s d₁ d₂ ¬copy =
  let (d , p , q) = inline-cost s d₁ d₂ λ c → ⊥.rec (¬copy c) in
  d , p , λ ω γ → once (cost ω d γ) (ω var) (cost ω d₁ γ) (ω letIn)
    (subst (λ n → cost ω d γ + n · ω var ≡ n · cost ω d₁ γ + cost ω d₂ (denote d₁ γ , γ))
      (used-once ¬copy d₂ _) (q ω γ))
  where
  once : (k v k₁ l : ℕ) {k₂ : ℕ} → k + 1 · v ≡ 1 · k₁ + k₂ → k + (v + l) ≡ l + (k₁ + k₂)
  once k v k₁ l {k₂} e =
    +-assoc k v l ∙
    cong (_+ l) (cong (k +_) (sym (·-identityˡ v)) ∙ e ∙ cong (_+ k₂) (·-identityˡ k₁)) ∙
    +-comm (k₁ + k₂) l

private
  both? : Dec A → Dec B → Dec (A × B)
  both? (yes x) (yes y) = yes (x , y)
  both? (no h) _ = no λ c → h (c .fst)
  both? _ (no h) = no λ c → h (c .snd)

  expandCall : Dec (Copy σ) → Tm → Tm → Tm
  expandCall (yes _) = letIn
  expandCall (no _) = inline

-- 型が `own` を含まないかどうかは、決定できる。
copy? : (τ : Ty) → Dec (Copy τ)
copy? u64 = yes tt
copy? (prod a b) = both? (copy? a) (copy? b)
copy? (sum a b) = both? (copy? a) (copy? b)
copy? (own _) = no λ ()

-- プログラムの中の呼び出しのうち、引数の型が `own` を含むものを、内側から順にすべて展開した項。
-- 引数の型は項に書いていないので、導出から読む。
expand : HasType Δ u e τ → Tm
expandCmd : HasCmd Δ u a c τ → Cmd
expand (var {i = i} _) = var i
expand (lit {n = n} _) = lit n
expand (binop {op = op} _ d₁ d₂) = binop op (expand d₁) (expand d₂)
expand (pair _ d₁ d₂) = pair (expand d₁) (expand d₂)
expand (letPair _ d₁ d₂) = letPair (expand d₁) (expand d₂)
expand (inl d) = inl (expand d)
expand (inr d) = inr (expand d)
expand (case _ d d₁ d₂) = case (expand d) (expand d₁) (expand d₂)
expand (letIn {σ = σ} _ d₁ d₂) = expandCall (copy? σ) (expand d₁) (expand d₂)
expand (alloc d) = alloc (expand d)
expand (free d) = free (expand d)
expand (replace _ d₁ d₂) = replace (expand d₁) (expand d₂)
expand (borrow _ d c) = borrow (expand d) (expandCmd c)
expandCmd (exchange d) = exchange (expand d)
expandCmd (ret d) = ret (expand d)
expandCmd (seq _ c₁ c₂) = seq (expandCmd c₁) (expandCmd c₂)
expandCmd (onFst c) = onFst (expandCmd c)
expandCmd (onSnd c) = onSnd (expandCmd c)
expandCmd (onOwn c) = onOwn (expandCmd c)
expandCmd (onSum c₁ c₂) = onSum (expandCmd c₁) (expandCmd c₂)

-- 導出を環境 `γ` で動かしたときに動く呼び出しのうち、引数の型が `own` を含むものの数。
calls : HasType Δ u e τ → Env Δ → ℕ
callsCmd : HasCmd Δ u a c τ → ⟦ a ⟧ → Env Δ → ℕ
calls (var _) _ = 0
calls (lit _) _ = 0
calls (binop _ d₁ d₂) γ = calls d₁ γ + calls d₂ γ
calls (pair _ d₁ d₂) γ = calls d₁ γ + calls d₂ γ
calls (letPair _ d₁ d₂) γ = calls d₁ γ + calls d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ)
calls (inl d) γ = calls d γ
calls (inr d) γ = calls d γ
calls (case _ d d₁ d₂) γ =
  calls d γ + ⊎.rec (λ x → calls d₁ (x , γ)) (λ y → calls d₂ (y , γ)) (denote d γ)
calls (letIn {σ = σ} _ d₁ d₂) γ =
  decRec (λ _ → 0) (λ _ → 1) (copy? σ) + (calls d₁ γ + calls d₂ (denote d₁ γ , γ))
calls (alloc d) γ = calls d γ
calls (free d) γ = calls d γ
calls (replace _ d₁ d₂) γ = calls d₁ γ + calls d₂ γ
calls (borrow _ d c) γ = calls d γ + callsCmd c (denote d γ) γ
callsCmd (exchange d) _ γ = calls d γ
callsCmd (ret d) _ γ = calls d γ
callsCmd (seq _ c₁ c₂) x γ = callsCmd c₁ x γ + callsCmd c₂ (act c₁ x γ .fst) (act c₁ x γ .snd , γ)
callsCmd (onFst c) (x , _) γ = callsCmd c x γ
callsCmd (onSnd c) (_ , y) γ = callsCmd c y γ
callsCmd (onOwn c) x γ = callsCmd c x γ
callsCmd (onSum c₁ _) (inl x) γ = callsCmd c₁ x γ
callsCmd (onSum _ c₂) (inr y) γ = callsCmd c₂ y γ

private
  expand-typed : (d : HasType Δ u e τ) → Σ[ d' ∈ HasType Δ u (expand d) τ ]
    (∀ γ → Extra none call (calls d γ) (measure d' γ) (measure d γ))
  expandCmd-typed : (d : HasCmd Δ u a c τ) →
    Σ[ d' ∈ HasCmd Δ u a (expandCmd d) τ ]
      (∀ x γ → Extra none call (callsCmd d x γ) (measureCmd d' x γ) (measureCmd d x γ))
  expand-typed (var x) = var x , λ _ → extra refl λ _ → +-zero _
  expand-typed (lit d) = lit d , λ _ → extra refl λ _ → +-zero _
  expand-typed (binop {op = op} s d₁ d₂) =
    let (d₁' , p) = expand-typed d₁
        (d₂' , q) = expand-typed d₂
    in binop s d₁' d₂' , λ γ → tick binop (andThen (eval op) (p γ) λ _ → q γ)
  expand-typed (pair s d₁ d₂) =
    let (d₁' , p) = expand-typed d₁
        (d₂' , q) = expand-typed d₂
    in pair s d₁' d₂' , λ γ → tick pair (andThen _,_ (p γ) λ _ → q γ)
  expand-typed (letPair s d₁ d₂) =
    let (d₁' , p) = expand-typed d₁
        (d₂' , q) = expand-typed d₂
    in letPair s d₁' d₂' , λ γ → tick letPair (andThen (λ _ v → v) (p γ) λ (x , y) → q (y , x , γ))
  expand-typed (inl d) =
    let (d' , p) = expand-typed d in inl d' , λ γ → andAlso inl inl (p γ)
  expand-typed (inr d) =
    let (d' , p) = expand-typed d in inr d' , λ γ → andAlso inr inr (p γ)
  expand-typed (case s d d₁ d₂) =
    let (d' , p) = expand-typed d
        (d₁' , q₁) = expand-typed d₁
        (d₂' , q₂) = expand-typed d₂
    in case s d' d₁' d₂' , λ γ →
      tick case (andThen (λ _ v → v) (p γ) (branch (λ x → q₁ (x , γ)) λ y → q₂ (y , γ)))
  expand-typed (letIn {Δ = Δ} {σ = σ} s d₁ d₂) with copy? σ | expand-typed d₁ | expand-typed d₂
  ... | yes _ | d₁' , p | d₂' , q =
    letIn s d₁' d₂' , λ γ → tick letIn (andThen (λ _ v → v) (p γ) λ x → q (x , γ))
  ... | no h | d₁' , p | d₂' , q =
    let (d , v , c) = inline-same s d₁' d₂' h
        n : Env Δ → ℕ
        n γ = calls d₁ γ + calls d₂ (denote d₁ γ , γ)
        r : ∀ γ → Extra none call (n γ) (measure (letIn s d₁' d₂') γ) (measure (letIn s d₁ d₂) γ)
        r = λ γ → tick letIn (andThen (λ _ v → v) (p γ) λ x → q (x , γ))
    in d , λ γ → extra (v γ ∙ r γ .value) λ ω →
      +-assoc (cost ω d γ) (call ω) (n γ · call ω) ∙ cong (λ k → k + n γ · call ω) (c ω γ) ∙
        r γ .count ω
  expand-typed (alloc d) =
    let (d' , p) = expand-typed d in alloc d' , λ γ → tick alloc (p γ)
  expand-typed (free d) =
    let (d' , p) = expand-typed d in free d' , λ γ → tick free (p γ)
  expand-typed (replace s d₁ d₂) =
    let (d₁' , p) = expand-typed d₁
        (d₂' , q) = expand-typed d₂
    in replace s d₁' d₂' , λ γ → tick replace (andThen (λ x y → y , x) (p γ) λ _ → q γ)
  expand-typed (borrow s d c) =
    let (d' , p) = expand-typed d
        (c' , q) = expandCmd-typed c
    in borrow s d' c' , λ γ → tick borrow (andThen (λ _ v → v) (p γ) λ x → q x γ)
  expandCmd-typed (exchange d) =
    let (d' , p) = expand-typed d in exchange d' , λ x γ → andAlso exchange (_, x) (p γ)
  expandCmd-typed (ret d) =
    let (d' , p) = expand-typed d in ret d' , λ x γ → andAlso ret (x ,_) (p γ)
  expandCmd-typed (seq s c₁ c₂) =
    let (c₁' , p) = expandCmd-typed c₁
        (c₂' , q) = expandCmd-typed c₂
    in seq s c₁' c₂' , λ x γ → tick seq (andThen (λ _ v → v) (p x γ) λ (y , v) → q y (v , γ))
  expandCmd-typed (onFst c) = let (c' , p) = expandCmd-typed c in
    onFst c' , λ (x , y) γ → andAlso onFst (λ (x , v) → (x , y) , v) (p x γ)
  expandCmd-typed (onSnd c) = let (c' , p) = expandCmd-typed c in
    onSnd c' , λ (x , y) γ → andAlso onSnd (λ (y , v) → (x , y) , v) (p y γ)
  expandCmd-typed (onOwn c) = let (c' , p) = expandCmd-typed c in
    onOwn c' , λ x γ → tick onOwn (p x γ)
  expandCmd-typed (onSum c₁ c₂) =
    let (c₁' , p) = expandCmd-typed c₁
        (c₂' , q) = expandCmd-typed c₂
    in onSum c₁' c₂' , λ where
      (inl x) γ → andAlso onSum (λ (x , v) → inl x , v) (p x γ)
      (inr y) γ → andAlso onSum (λ (y , v) → inr y , v) (q y γ)

-- 引数の型が `own` を含む呼び出しをすべて展開しても、純粋な意味は変わらない。
-- コストは、そのうち動いたもの一つにつき、`letIn` 一つと、変数一つを使う分だけ減る。
expand-same : (d : HasType Δ u e τ) →
  Σ[ d' ∈ HasType Δ u (expand d) τ ]
    ((γ : Env Δ) → denote d' γ ≡ denote d γ) ×
    ((ω : Prices) (γ : Env Δ) → cost ω d' γ + calls d γ · (ω var + ω letIn) ≡ cost ω d γ)
expand-same d = let (d' , p) = expand-typed d in
  d' , (λ γ → p γ .value) , λ ω γ → p γ .count ω ∙ sym (none-added (calls d γ) _)
  where
  none-added : (n k : ℕ) → k ≡ n · 0 + k
  none-added n k = solveℕ!

module _ (L : Allocator) where
  open SankhataTheory.Machine word64 L using (run)
  open SankhataTheory.Triple L using (CountedTriple)
  open SankhataTheory.Adequacy L using (fundamental)

  -- 適合性が呼び出しに与える三つ組を、展開した項も満たす。
  -- 同じ事前条件から始めて、同じ回数だけ確保し、同じ純粋な値の表現を返す。
  run-inline : (s : Split Δ u u₁ u₂) (d₁ : HasType Δ u₁ e₁ σ)
    (d₂ : HasType (σ ∷ Δ) (true ∷ u₂) e₂ τ) → ¬ Copy σ → (γ : Env Δ) (ρ : List Val) →
    let d = letIn s d₁ d₂
        Spec : Tm → Type
        Spec e = CountedTriple (allocs d γ) (REnv Δ u γ ρ) (run e ρ) (R τ (denote d γ))
    in Spec (letIn e₁ e₂) × Spec (inline e₁ e₂)
  run-inline {Δ = Δ} {u = u} {e₁ = e₁} {e₂ = e₂} {τ = τ} s d₁ d₂ ¬copy γ ρ =
    let (d , p , q) = inline-same s d₁ d₂ ¬copy in
    fundamental (letIn s d₁ d₂) γ ρ ,
    subst2 (λ k v → CountedTriple k (REnv Δ u γ ρ) (run (inline e₁ e₂) ρ) (R τ v))
      (sym (+-zero _) ∙ q onAlloc γ) (p γ) (fundamental d γ ρ)

-- 変数 `0` を二度使う項。
twice : Tm
twice = binop add (var 0) (var 0)

-- 引数が、受け取った領域を解放するなら、呼び出しに型が付いても、展開した項には型が付かない。
letIn-free-typed : HasType (own u64 ∷ []) (true ∷ []) (letIn (free (var 0)) twice) u64
letIn-free-typed = letIn (left nil) (free (var (here nil)))
  (binop (both tt (skip nil)) (var (here (skip nil))) (var (here (skip nil))))

inline-free-untypable : ¬ HasType (own u64 ∷ []) (true ∷ []) (inline (free (var 0)) twice) τ
inline-free-untypable (binop (left _) _ (free (var ())))
inline-free-untypable (binop (right _) (free (var ())) _)

module _ (n : Word64) where
  open SankhataTheory.Machine word64 bump

  -- 引数は、領域を確保してすぐに解放し、機械整数を返す。呼び出しにも、展開した項にも型が付く。
  letIn-typed : HasType [] [] (letIn (free (alloc (lit n))) twice) u64
  letIn-typed =
    letIn nil (free (alloc (lit nil))) (binop (both tt nil) (var (here nil)) (var (here nil)))

  inline-typed : HasType [] [] (inline (free (alloc (lit n))) twice) u64
  inline-typed = binop nil (free (alloc (lit nil))) (free (alloc (lit nil)))

  -- 呼び出しは一度だけ確保し、展開した項は二度確保する。導出の選び方によらない。
  letIn-allocs : (d : HasType [] [] (letIn (free (alloc (lit n))) twice) τ) → allocs d tt ≡ 1
  letIn-allocs (letIn _ (free (alloc (lit _))) (binop _ (var _) (var _))) = refl

  inline-allocs : (d : HasType [] [] (inline (free (alloc (lit n))) twice) τ) → allocs d tt ≡ 2
  inline-allocs (binop _ (free (alloc (lit _))) (free (alloc (lit _)))) = refl

  -- 変数を一度も使わない本体でも、呼び出しは引数を動かす。展開すると、引数がなくなる。
  letIn-unused : (d : HasType [] [] (letIn (free (alloc (lit n))) (lit n)) τ) → allocs d tt ≡ 1
  letIn-unused (letIn _ (free (alloc (lit _))) (lit _)) = refl

  inline-unused : (d : HasType [] [] (inline (free (alloc (lit n))) (lit n)) τ) → allocs d tt ≡ 0
  inline-unused (lit _) = refl

  -- 受け取った領域を解放する引数で展開した項は、機械 `bump` で、同じ領域を二度解放してエラーになる。
  inline-free-error : run (inline (free (var 0)) twice) (addr 0 ∷ []) (mem (single 0 (int n)) 1) ≡
    error (invalidFree 0)
  inline-free-error = refl

  -- 引数の型が `own` を含む呼び出し。引数の中にも、同じような呼び出しがある。
  layers : Tm
  layers = letIn (letIn (alloc (lit n)) (alloc (free (var 0)))) (free (var 0))

  layers-typed : Discard Δ u → HasType Δ u layers u64
  layers-typed d = letIn (duplicate d)
    (letIn (duplicate d) (alloc (lit d)) (alloc (free (var (here d))))) (free (var (here d)))

  -- 項 `e` を、引数、本体、`case` の枝、`borrow` の手続きに置いた項。
  -- いちばん外側の呼び出しは、引数の型が機械整数なので、展開しない。
  nested : Tm → Tm
  nested e = letIn e (borrow (alloc e) (seq (exchange e)
    (ret (case (inl e) (binop add e (var 0)) (binop add e (var 0))))))

  nested-typed : HasType [] [] (nested layers) (prod (own u64) u64)
  nested-typed = letIn nil (layers-typed nil) (borrow (both tt nil) (alloc (layers-typed d₁))
    (seq (both tt nil) (exchange (layers-typed d₁))
      (ret (case (duplicate d₂) (inl {b = u64} (layers-typed d₂)) arm arm))))
    where
    d₁ = copy tt nil
    d₂ = copy tt d₁
    arm = binop (duplicate (copy tt d₂)) (layers-typed (copy tt d₂)) (var (here d₂))

  -- どこにある呼び出しも展開する。`layers` は、通らない枝のものを除いて五回動き、
  -- 一回につき二つの呼び出しがある。
  expand-nested :
    (expand nested-typed ≡ nested (free (alloc (free (alloc (lit n)))))) ×
      (calls nested-typed tt ≡ 10)
  expand-nested = refl , refl
