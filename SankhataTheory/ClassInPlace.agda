-- 領域の種類を保つ、確保しない導出が計算する関数の特徴づけ
--
-- 領域を種類に分け、どの `replace` も、古い中身と同じ種類の中身を入れる導出を考える。
-- このような導出で、一度も確保せずに純粋な関数 `f` を計算できるのは、
-- `f` が形ごとに一様で、どの種類の領域の数も増やさないとき、そのときに限る
-- (`class-in-place`、`class-in-place⁻`)。
-- `borrow` に課す条件 `B` は何でもよい。`borrow` を許しても禁じても、計算できる関数は変わらない。
--
-- 行きは、領域の重さを中身の大きさとみなして示す (`typed-in-place-bounded`)。
-- `replace` が重さを増やさなければ、新しい中身はいつも領域に入る。だから `Capacity` の定理が使える。
-- `replace` に課す条件と、領域の重さの付け方について一般に述べるので、`Fits` でも使う。
-- 帰りは、`Assemble` で導出を組み立てる。空いた領域の中から、出力に要る種類の領域を順に探す (`adjust`)。
-- どの種類にも、暗黙に捨ててよい中身があることを使う。領域を空けるときに、代わりに入れる値が要るからである。
--
-- 種類を中身の型そのものとすると、`own` を含む型の種類には、そのような中身がない。
-- このとき `borrow` を禁じると、二つの条件を満たしても、確保せずには計算できない関数がある
-- (`TypePreserving.no-typePreserving-addOne`)。
open import Cubical.Foundations.Prelude
open import SankhataTheory.Class

module SankhataTheory.ClassInPlace (B : Type) where

open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-k+-cancel; ≤SumLeft)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
import SankhataTheory.Capacity as Capacity
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Symbolic bump using (denote-uniform)

private variable
  σ τ : Ty

-- どの `replace` も `P` を満たし、確保しない導出が計算する関数は、形ごとに一様である。
-- `P` を満たす `replace` が領域の重さ `w` を増やさなければ、関数は重さの和を増やさない。
typed-in-place-bounded : {P : Ty → Ty → Type} {f : ⟦ σ ⟧ → ⟦ τ ⟧} → TypedInPlace B P σ τ f →
  Uniform σ τ f × ((w : Ty → ℕ) → (∀ {a b} → P a b → w b ≤ w a) →
    (v : ⟦ σ ⟧) → weight w τ (f v) ≤ weight w σ v)
typed-in-place-bounded {σ = σ} {τ = τ} p@(_ , d , _ , spec) =
  subst (Uniform σ τ) (funExt λ v → spec v .fst) (denote-uniform d) ,
  λ w shrink → Capacity.tight-bounded w (λ n → n) (Capacity.typed-room w shrink p) (λ q → q)

module _ (C : Classification) where
  open Classification C
  open import SankhataTheory.Code B SameClass
  open import SankhataTheory.Assemble B C SameClass (λ p → p)

  private
    -- どの種類の領域も足りていれば、空いた領域の並びを、確保せずに変えられる。
    adjust : (ks ms : List Class) →
      ((k : Class) → total (tally k) ms ≤ total (tally k) ks) → Refit ks ms 0
    adjust ks [] _ = release ks
    adjust ks (m ∷ ms) enough =
      let some = ≤-trans (≤-trans (indicator-yes (m ≟ m) refl) ≤SumLeft) (enough m)
          (k , ks' , k≡m , same , _ , c) = find (_≟ m) ks some
          rest = λ j → ≤-k+-cancel {k = tally j m}
            (subst (_ ≤_) (same _ ∙ cong (λ k → total (tally j) (k ∷ ks')) k≡m) (enough j))
      in _ , subst (λ k → Refit ks (k ∷ ks') 0) k≡m (_ , c) .snd ⨾ second (adjust ks' ms rest .snd)

  -- 領域の種類を保つ導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
  ClassInPlace : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
  ClassInPlace = TypedInPlace B SameClass

  -- 領域の種類を保ち、確保しない導出が計算する関数は、形ごとに一様で、どの種類の領域の数も増やさない。
  class-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → ClassInPlace σ τ f →
    Uniform σ τ f × ((k : Class) (v : ⟦ σ ⟧) → cellsOf k τ (f v) ≤ cellsOf k σ v)
  class-in-place p =
    let (u , le) = typed-in-place-bounded p in u , λ k → le _ λ q → 0 , cong (tally k) (sym q)

  -- 逆に、そのような関数には、それを計算する、領域の種類を保ち、確保しない導出がある。
  class-in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
    ((k : Class) (v : ⟦ σ ⟧) → cellsOf k τ (f v) ≤ cellsOf k σ v) → ClassInPlace σ τ f
  class-in-place⁻ = assemble-in-place tally adjust
