-- 一つの項の、二つの実行の対応
--
-- 割り当て器 `L₁` の機械の計算と、`L₂` の機械の計算との間の関係 `Rel` を考える。
-- `Rel` が、機械の計算の作り方で閉じているとする (`Closed`)。
-- つまり、値を返す計算、エラー、逐次合成と、領域の四つの操作で閉じているとする。
-- このとき、どの項の二つの実行も、移り合う環境から始めれば、`Rel` で対応する (`run-rel`)。
-- 項に型が付く必要はない。
--
-- アドレスを付け替えて二つの実行を並べる帰納法は、ここに一つだけある。
-- `Invariance` は、これを、一つの機械を二つのメモリから動かすときに使う。
-- `Transfer` は、これを、`bump` の機械とほかの割り当て器の機械を並べて動かすときに使う。
-- `Freed` は、これを、解放の回数も数える機械と、もとの機械を並べて動かすときに使う。
-- `LowerBound` は、これを、一つの実行だけについて使い、確保したアドレスを集める。
-- 機械整数の代数を取り替えて二つの実行を並べる帰納法は、`Symbolic` にある。
open import SankhataTheory.Allocator

module SankhataTheory.Simulation (L₁ L₂ : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Renaming
import SankhataTheory.Machine

private
  module M₁ = SankhataTheory.Machine word64 L₁
  module M₂ = SankhataTheory.Machine word64 L₂

private variable
  A B : Type
  T U : Ren → A → A → Type
  a b : Addr
  w w' : Val
  ρ ρ' : List Val

-- 計算の間の関係 `Rel` は、機械の計算の作り方で閉じている。
--
-- `W` の要素は計算の段階を表し、段階 `x` での付け替えが `ren x` である。
-- `Rel T x m m'` は、段階 `x` から始めた `m` と `m'` の結果が、`T` で対応することを表す。
record Closed {ℓ ℓ' : Level} {W : Type ℓ} (ren : W → Ren)
    (Rel : {A : Type} → (Ren → A → A → Type) → W → M₁.M A → M₂.M A → Type ℓ') :
    Type (ℓ-max (ℓ-suc ℓ-zero) (ℓ-max ℓ ℓ')) where
  field
    pure-rel : ∀ {x} {a a' : A} → T (ren x) a a' → Rel T x (M₁.M.pure a) (M₂.M.pure a')
    fail-rel : ∀ {x err} → Rel {A} T x (M₁.M.fail err) (M₂.M.fail err)
    -- 続きの計算は、付け替えを広げたどの段階でも対応すればよい。
    bind-rel : ∀ {x} {m : M₁.M A} {m' : M₂.M A} {k : A → M₁.M B} {k' : A → M₂.M B} → Rel T x m m' →
      (∀ {y a a'} → Le (ren x) (ren y) → T (ren y) a a' → Rel U y (k a) (k' a')) →
      Rel U x (m M₁.M.>>= k) (m' M₂.M.>>= k')
    alloc-rel : ∀ {x} → ValRel (ren x) w w' → Rel (λ β → β) x (M₁.M.alloc w) (M₂.M.alloc w')
    free-rel : ∀ {x} → ren x a b → Rel ValRel x (M₁.M.free a) (M₂.M.free b)
    load-rel : ∀ {x} (o : Offset) → ren x a b →
      Rel ValRel x (M₁.M.load (a , o)) (M₂.M.load (b , o))
    swap-rel : ∀ {x} (o : Offset) → ren x a b → ValRel (ren x) w w' →
      Rel ValRel x (M₁.M.swap (a , o) w) (M₂.M.swap (b , o) w')

  private variable
    x : W

  -- 機械の値の形で分岐する計算。移り合う二つの値は、同じ形をしている。
  matchInt-rel : {k : Word64 → M₁.M A} {k' : Word64 → M₂.M A} → ValRel (ren x) w w' →
    (∀ n → Rel T x (k n) (k' n)) → Rel T x (M₁.matchInt w k) (M₂.matchInt w' k')
  matchInt-rel int h = h _
  matchInt-rel (pair _ _) _ = fail-rel
  matchInt-rel (inl _) _ = fail-rel
  matchInt-rel (inr _) _ = fail-rel
  matchInt-rel (addr _) _ = fail-rel

  matchPair-rel : {k : Val → Val → M₁.M A} {k' : Val → Val → M₂.M A} → ValRel (ren x) w w' →
    (∀ {v₁ v₁' v₂ v₂'} → ValRel (ren x) v₁ v₁' → ValRel (ren x) v₂ v₂' →
      Rel T x (k v₁ v₂) (k' v₁' v₂')) →
    Rel T x (M₁.matchPair w k) (M₂.matchPair w' k')
  matchPair-rel (pair h₁ h₂) h = h h₁ h₂
  matchPair-rel int _ = fail-rel
  matchPair-rel (inl _) _ = fail-rel
  matchPair-rel (inr _) _ = fail-rel
  matchPair-rel (addr _) _ = fail-rel

  matchSum-rel : {k₁ k₂ : Val → M₁.M A} {k₁' k₂' : Val → M₂.M A} → ValRel (ren x) w w' →
    (∀ {v v'} → ValRel (ren x) v v' → Rel T x (k₁ v) (k₁' v')) →
    (∀ {v v'} → ValRel (ren x) v v' → Rel T x (k₂ v) (k₂' v')) →
    Rel T x (M₁.matchSum w k₁ k₂) (M₂.matchSum w' k₁' k₂')
  matchSum-rel (inl hw) h₁ _ = h₁ hw
  matchSum-rel (inr hw) _ h₂ = h₂ hw
  matchSum-rel int _ _ = fail-rel
  matchSum-rel (pair _ _) _ _ = fail-rel
  matchSum-rel (addr _) _ _ = fail-rel

  matchAddr-rel : {k : Addr → M₁.M A} {k' : Addr → M₂.M A} → ValRel (ren x) w w' →
    (∀ {a b} → ren x a b → Rel T x (k a) (k' b)) →
    Rel T x (M₁.matchAddr w k) (M₂.matchAddr w' k')
  matchAddr-rel (addr r) h = h r
  matchAddr-rel int _ = fail-rel
  matchAddr-rel (pair _ _) _ = fail-rel
  matchAddr-rel (inl _) _ = fail-rel
  matchAddr-rel (inr _) _ = fail-rel

  -- どの項の実行も、移り合う環境から始めれば対応する。
  run-rel : (e : Tm) → ValRels (ren x) ρ ρ' → Rel ValRel x (M₁.run e ρ) (M₂.run e ρ')

  -- 借りた場所を使う手続きの実行も、場所のアドレスが結ばれていれば対応する。
  runCmd-rel : (c : Cmd) (o : Offset) → ren x a b → ValRels (ren x) ρ ρ' →
    Rel ValRel x (M₁.runCmd c (a , o) ρ) (M₂.runCmd c (b , o) ρ')

  run-rel {x = x} {ρ = ρ} {ρ' = ρ'} (var i) hρ =
    go (lookup ρ i) (lookup ρ' i) (ValRels-lookup ρ ρ' i hρ)
    where
    go : (o o' : Maybe Val) → MaybeRel (ValRel (ren x)) o o' → Rel ValRel x
      (Maybe.rec (M₁.M.fail stuck) M₁.M.pure o) (Maybe.rec (M₂.M.fail stuck) M₂.M.pure o')
    go (just _) (just _) h = pure-rel h
    go nothing nothing _ = fail-rel
    go (just _) nothing ()
    go nothing (just _) ()
  run-rel (lit n) _ = pure-rel int
  run-rel (binop op e₁ e₂) hρ =
    bind-rel (run-rel e₁ hρ) λ l hw₁ →
      bind-rel (run-rel e₂ (ValRels-mono l _ _ hρ)) λ l' hw₂ →
        matchInt-rel (ValRel-mono hw₁ l') λ _ → matchInt-rel hw₂ λ _ → pure-rel int
  run-rel (pair e₁ e₂) hρ =
    bind-rel (run-rel e₁ hρ) λ l hw₁ →
      bind-rel (run-rel e₂ (ValRels-mono l _ _ hρ)) λ l' hw₂ →
        pure-rel (pair (ValRel-mono hw₁ l') hw₂)
  run-rel (letPair e₁ e₂) hρ =
    bind-rel (run-rel e₁ hρ) λ l hw →
      matchPair-rel hw λ hw₁ hw₂ → run-rel e₂ (hw₂ , hw₁ , ValRels-mono l _ _ hρ)
  run-rel (inl e) hρ = bind-rel (run-rel e hρ) λ _ hw → pure-rel (inl hw)
  run-rel (inr e) hρ = bind-rel (run-rel e hρ) λ _ hw → pure-rel (inr hw)
  run-rel (case e e₁ e₂) hρ =
    bind-rel (run-rel e hρ) λ l hw →
      matchSum-rel hw (λ hv → run-rel e₁ (hv , ValRels-mono l _ _ hρ))
        (λ hv → run-rel e₂ (hv , ValRels-mono l _ _ hρ))
  run-rel (letIn e₁ e₂) hρ =
    bind-rel (run-rel e₁ hρ) λ l hw → run-rel e₂ (hw , ValRels-mono l _ _ hρ)
  run-rel (alloc e) hρ =
    bind-rel (run-rel e hρ) λ _ hw → bind-rel (alloc-rel hw) λ _ h → pure-rel (addr h)
  run-rel (free e) hρ = bind-rel (run-rel e hρ) λ _ hw → matchAddr-rel hw free-rel
  run-rel (replace e₁ e₂) hρ =
    bind-rel (run-rel e₁ hρ) λ l hw₁ →
      bind-rel (run-rel e₂ (ValRels-mono l _ _ hρ)) λ l' hw₂ →
        matchAddr-rel (ValRel-mono hw₁ l') λ h →
          bind-rel (swap-rel [] h hw₂) λ l'' hv → pure-rel (pair (addr (l'' _ _ h)) hv)
  run-rel (borrow e c) hρ =
    bind-rel (run-rel e hρ) λ l hw →
      matchAddr-rel hw λ h →
        bind-rel (runCmd-rel c [] h (ValRels-mono l _ _ hρ)) λ l' hv →
          pure-rel (pair (addr (l' _ _ h)) hv)

  runCmd-rel (exchange e) o h hρ = bind-rel (run-rel e hρ) λ l hw → swap-rel o (l _ _ h) hw
  runCmd-rel (ret e) _ _ hρ = run-rel e hρ
  runCmd-rel (seq c₁ c₂) o h hρ =
    bind-rel (runCmd-rel c₁ o h hρ) λ l hw →
      runCmd-rel c₂ o (l _ _ h) (hw , ValRels-mono l _ _ hρ)
  runCmd-rel (onFst c) o h hρ = runCmd-rel c (π₁ ∷ o) h hρ
  runCmd-rel (onSnd c) o h hρ = runCmd-rel c (π₂ ∷ o) h hρ
  runCmd-rel (onOwn c) o h hρ =
    bind-rel (load-rel o h) λ l hw →
      matchAddr-rel hw λ h' → runCmd-rel c [] h' (ValRels-mono l _ _ hρ)
  runCmd-rel (onSum c₁ c₂) o h hρ =
    bind-rel (load-rel o h) λ l hw →
      matchSum-rel hw (λ _ → runCmd-rel c₁ (ι₁ ∷ o) (l _ _ h) (ValRels-mono l _ _ hρ))
        (λ _ → runCmd-rel c₂ (ι₂ ∷ o) (l _ _ h) (ValRels-mono l _ _ hρ))
