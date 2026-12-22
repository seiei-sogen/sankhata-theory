-- 機械
--
-- ヒープのある抽象機械を、定義的インタプリタ `run` として与える。
-- GC はない。領域は `alloc` が確保し、`free` が解放する。
-- 機械は型も所有も見ない。型の付かない項も動かせて、そのときはエラーで止まりうる。
module SankhataTheory.Machine where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
-- 機械の操作 `M.alloc`、`M.free` と名前が重なるので、項の構成子は `Tm.alloc`、`Tm.free` と書く。
open import SankhataTheory.Syntax hiding (alloc; free)
open import SankhataTheory.Heap

-- 機械の値。対と和は値の中に直接並べ、領域を使わない。
-- 領域を指すのは `addr` だけである。
data Val : Type where
  int : (n : Word64) → Val
  pair : (w₁ w₂ : Val) → Val
  inl : (w : Val) → Val
  inr : (w : Val) → Val
  addr : (a : Addr) → Val

-- 機械のメモリ。確保されている領域ごとに機械の値を一つ持つヒープと、次に確保するアドレスの組である。
-- 機械は `next` から順にアドレスを確保し、解放したアドレスを二度と使わない。
record Mem : Type where
  constructor mem
  field
    heap : Heap Val
    next : Addr

open Mem public

-- 空のヒープから始める機械のメモリ。
init : Mem
init = mem ∅ 0

-- 機械のエラー。はじめの二つがメモリエラーである。
data Err : Type where
  -- 領域のないアドレス `a` を読み書きした。
  invalidAccess : (a : Addr) → Err
  -- 領域のないアドレス `a` を解放した。
  invalidFree : (a : Addr) → Err
  -- 値の形が演算に合わない。
  stuck : Err

private variable
  A B : Type

-- 機械の計算の結果。エラーか、結果と新しいメモリの組である。
data Res (A : Type) : Type where
  ok : A → Mem → Res A
  error : Err → Res A

ok-inj-val : {a a' : A} {σ σ' : Mem} → ok a σ ≡ ok a' σ' → a ≡ a'
ok-inj-val {a = a} = cong λ { (ok x _) → x ; (error _) → a }

ok-inj-mem : {a a' : A} {σ σ' : Mem} → ok a σ ≡ ok a' σ' → σ ≡ σ'
ok-inj-mem {σ = σ} = cong λ { (ok _ τ) → τ ; (error _) → σ }

ok≢error : {a : A} {σ : Mem} {e : Err} → ok a σ ≡ error e → ⊥
ok≢error p = subst (λ { (ok _ _) → Unit ; (error _) → ⊥ }) p tt

int-inj : {n m : Word64} → int n ≡ int m → n ≡ m
int-inj {n = n} = cong λ { (int k) → k ; _ → n }

-- 機械の計算。メモリを受け取り、結果を返す。
M : Type → Type
M A = Mem → Res A

module M where

  -- 結果を返すだけで、メモリに触れない。
  pure : A → M A
  pure a σ = ok a σ

  bindRes : Res A → (A → M B) → Res B
  bindRes (ok a σ) k = k a σ
  bindRes (error e) _ = error e

  infixl 1 _>>=_

  -- `m` のあとに `k` を動かす。`m` がエラーなら、そこで止まる。
  _>>=_ : M A → (A → M B) → M B
  (m >>= k) σ = bindRes (m σ) k

  -- エラーで止まる。
  fail : Err → M A
  fail e _ = error e

  -- 領域を一つ確保して `w` を入れ、そのアドレスを返す。メモリは無限で、確保は失敗しない。
  alloc : Val → M Addr
  alloc w σ = ok (σ .next) (mem (insert (σ .heap) (σ .next) w) (suc (σ .next)))

  -- アドレス `a` の領域を解放して、中身を返す。
  free : Addr → M Val
  free a σ =
    Maybe.rec (error (invalidFree a)) (λ w → ok w (mem (erase (σ .heap) a) (σ .next))) (σ .heap a)

  -- アドレス `a` の領域の中身を、その場で `w` に書き換える。古い中身を返す。
  swap : Addr → Val → M Val
  swap a w σ =
    Maybe.rec (error (invalidAccess a)) (λ old → ok old (mem (insert (σ .heap) a w) (σ .next)))
      (σ .heap a)

open M using (_>>=_)

-- 環境を de Bruijn 添字で引く。
lookup : List A → ℕ → Maybe A
lookup [] _ = nothing
lookup (x ∷ _) zero = just x
lookup (_ ∷ xs) (suc i) = lookup xs i

-- 機械の値の形で分岐する。形が合わなければ、`stuck` で止まる。
matchInt : Val → (Word64 → M A) → M A
matchInt (int n) k = k n
matchInt _ _ = M.fail stuck

matchPair : Val → (Val → Val → M A) → M A
matchPair (pair w₁ w₂) k = k w₁ w₂
matchPair _ _ = M.fail stuck

matchSum : Val → (Val → M A) → (Val → M A) → M A
matchSum (inl w) k₁ _ = k₁ w
matchSum (inr w) _ k₂ = k₂ w
matchSum _ _ _ = M.fail stuck

matchAddr : Val → (Addr → M A) → M A
matchAddr (addr a) k = k a
matchAddr _ _ = M.fail stuck

-- 機械の実行。`run e ρ σ` は、項 `e` を、環境 `ρ` とメモリ `σ` から動かす。
-- 環境は機械の値の並びで、de Bruijn 添字で引く。
-- 変数を使っても環境からは消えない。同じ `own` の値を二度使う項も動き、
-- そのアドレスが解放済みならメモリエラーで止まる。
run : Tm → List Val → M Val
run (var i) ρ = Maybe.rec (M.fail stuck) M.pure (lookup ρ i)
run (lit n) _ = M.pure (int n)
run (binop op e₁ e₂) ρ = do
  w₁ ← run e₁ ρ
  w₂ ← run e₂ ρ
  matchInt w₁ λ x → matchInt w₂ λ y → M.pure (int (eval op x y))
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
    old ← M.swap a w₂
    M.pure (pair (addr a) old)
