-- 機械
--
-- ヒープのある抽象機械を、定義的インタプリタ `run` として与える。
-- GC はない。領域は `alloc` が確保し、`free` が解放する。
-- 機械は型も所有も見ない。型の付かない項も動かせて、そのときはエラーで止まりうる。
--
-- 機械は、機械整数の代数 `A` と割り当て器 `L` について一般に定義する。
-- C に写すのは、代数が `word64` の機械である。
open import SankhataTheory.Syntax hiding (alloc; free)
open import SankhataTheory.Allocator

module SankhataTheory.Machine (A : Alg) (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (nothing; just)
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Heap
open import SankhataTheory.Value

open Allocator L

private
  -- この機械の値。
  V : Type
  V = Val[ A .Int ]

-- 機械のメモリ。確保されている領域ごとに機械の値を一つ持つヒープと、割り当て器の状態の組である。
record Mem : Type where
  constructor mem
  field
    heap : Heap V
    next : State

open Mem public

-- 空のヒープから始める機械のメモリ。
init : Mem
init = mem ∅ start

private variable
  B C : Type

-- 機械の計算の結果。エラーか、結果と新しいメモリの組である。
data Res (B : Type) : Type where
  ok : B → Mem → Res B
  error : Err → Res B

ok-inj-val : {a a' : B} {σ σ' : Mem} → ok a σ ≡ ok a' σ' → a ≡ a'
ok-inj-val {a = a} = cong λ { (ok x _) → x ; (error _) → a }

ok-inj-mem : {a a' : B} {σ σ' : Mem} → ok a σ ≡ ok a' σ' → σ ≡ σ'
ok-inj-mem {σ = σ} = cong λ { (ok _ τ) → τ ; (error _) → σ }

ok≢error : {a : B} {σ : Mem} {e : Err} → ok a σ ≡ error e → ⊥
ok≢error p = subst (λ { (ok _ _) → Unit ; (error _) → ⊥ }) p tt

-- 機械の計算。メモリを受け取り、結果を返す。
M : Type → Type
M B = Mem → Res B

module M where

  -- 結果を返すだけで、メモリに触れない。
  pure : B → M B
  pure a σ = ok a σ

  bindRes : Res B → (B → M C) → Res C
  bindRes (ok a σ) k = k a σ
  bindRes (error e) _ = error e

  infixl 1 _>>=_

  -- `m` のあとに `k` を動かす。`m` がエラーなら、そこで止まる。
  _>>=_ : M B → (B → M C) → M C
  (m >>= k) σ = bindRes (m σ) k

  -- エラーで止まる。
  fail : Err → M B
  fail e _ = error e

  -- 領域を一つ確保して `w` を入れ、そのアドレスを返す。メモリは無限で、確保は失敗しない。
  alloc : V → M Addr
  alloc w σ = ok (pick (σ .next)) (mem (insert (σ .heap) (pick (σ .next)) w) (taken (σ .next)))

  -- アドレス `a` の領域を解放して、中身を返す。
  free : Addr → M V
  free a σ =
    Maybe.rec (error (invalidFree a))
      (λ w → ok w (mem (erase (σ .heap) a) (released a (σ .next)))) (σ .heap a)

  -- 場所 `(a , o)` にある値を読む。
  load : Place → M V
  load (a , o) σ =
    Maybe.rec (error (invalidAccess a))
      (λ r → Maybe.rec (error stuck) (λ (w , _) → ok w σ) (focusAt o r)) (σ .heap a)

  -- 場所 `(a , o)` にある値を、その場で `w` に書き換える。古い値を返す。
  swap : Place → V → M V
  swap (a , o) w σ =
    Maybe.rec (error (invalidAccess a))
      (λ r → Maybe.rec (error stuck)
        (λ (old , k) → ok old (mem (insert (σ .heap) a (k w)) (σ .next))) (focusAt o r))
      (σ .heap a)

open M using (_>>=_)

-- 機械の値の形で分岐する。形が合わなければ、`stuck` で止まる。
matchInt : V → (A .Int → M B) → M B
matchInt (int n) k = k n
matchInt _ _ = M.fail stuck

matchPair : V → (V → V → M B) → M B
matchPair (pair w₁ w₂) k = k w₁ w₂
matchPair _ _ = M.fail stuck

matchSum : V → (V → M B) → (V → M B) → M B
matchSum (inl w) k₁ _ = k₁ w
matchSum (inr w) _ k₂ = k₂ w
matchSum _ _ _ = M.fail stuck

matchAddr : V → (Addr → M B) → M B
matchAddr (addr a) k = k a
matchAddr _ _ = M.fail stuck

-- 機械の実行。`run e ρ σ` は、項 `e` を、環境 `ρ` とメモリ `σ` から動かす。
-- 環境は機械の値の並びで、de Bruijn 添字で引く。
-- 変数を使っても環境からは消えない。同じ `own` の値を二度使う項も動く。
run : Tm → List V → M V

-- 借りた場所 `p` を使う手続きの実行。
-- 対の成分に進むときは位置が変わるだけで、メモリに触れない。
runCmd : Cmd → Place → List V → M V

run (var i) ρ = Maybe.rec (M.fail stuck) M.pure (lookup ρ i)
run (lit n) _ = M.pure (int (A .const n))
run (binop op e₁ e₂) ρ = do
  w₁ ← run e₁ ρ
  w₂ ← run e₂ ρ
  matchInt w₁ λ x → matchInt w₂ λ y → M.pure (int (A .apply op x y))
run (pair e₁ e₂) ρ = do
  w₁ ← run e₁ ρ
  w₂ ← run e₂ ρ
  M.pure (pair w₁ w₂)
run (letPair e₁ e₂) ρ = do
  w ← run e₁ ρ
  matchPair w λ w₁ w₂ → run e₂ (w₂ ∷ w₁ ∷ ρ)
run (inl e) ρ = do
  w ← run e ρ
  M.pure (inl w)
run (inr e) ρ = do
  w ← run e ρ
  M.pure (inr w)
run (case e e₁ e₂) ρ = do
  w ← run e ρ
  matchSum w (λ w' → run e₁ (w' ∷ ρ)) (λ w' → run e₂ (w' ∷ ρ))
run (letIn e₁ e₂) ρ = do
  w ← run e₁ ρ
  run e₂ (w ∷ ρ)
run (Tm.alloc e) ρ = do
  w ← run e ρ
  a ← M.alloc w
  M.pure (addr a)
run (Tm.free e) ρ = do
  w ← run e ρ
  matchAddr w M.free
run (replace e₁ e₂) ρ = do
  w₁ ← run e₁ ρ
  w₂ ← run e₂ ρ
  matchAddr w₁ λ a → do
    old ← M.swap (a , []) w₂
    M.pure (pair (addr a) old)
-- 貸すときも返すときも、メモリに触れない。`own` の値は、同じアドレスのまま持ち主に残る。
run (borrow e c) ρ = do
  w ← run e ρ
  matchAddr w λ a → do
    r ← runCmd c (a , []) ρ
    M.pure (pair (addr a) r)

runCmd (exchange e) p ρ = do
  w ← run e ρ
  M.swap p w
runCmd (ret e) _ ρ = run e ρ
runCmd (seq c₁ c₂) p ρ = do
  w ← runCmd c₁ p ρ
  runCmd c₂ p (w ∷ ρ)
runCmd (onFst c) (a , o) ρ = runCmd c (a , π₁ ∷ o) ρ
runCmd (onSnd c) (a , o) ρ = runCmd c (a , π₂ ∷ o) ρ
runCmd (onOwn c) p ρ = do
  w ← M.load p
  matchAddr w λ a → runCmd c (a , []) ρ
runCmd (onSum c₁ c₂) (a , o) ρ = do
  w ← M.load (a , o)
  matchSum w (λ _ → runCmd c₁ (a , ι₁ ∷ o) ρ) (λ _ → runCmd c₂ (a , ι₂ ∷ o) ρ)
