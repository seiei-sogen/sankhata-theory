-- 領域の大きさを覚えておく規則で、確保せずに計算できる関数
--
-- `Fits` の規則は、新しい中身を、そのときの中身と比べる。
-- だから、小さい中身を入れたあとは、領域に余りがあっても、もとの大きさの中身を入れ直せない。
-- ここでは、新しい中身を、領域の大きさと比べる (`Capacity`)。
-- 領域の大きさは、確保したときの中身の大きさで決まり、そのあと変わらない。
-- この規則は、`Fits` の規則が認めない導出も認める (`reinsert-stays`、`reinsert-not-fits`)。
--
-- それでも、入力の領域に余りがなければ、確保せずに計算できる関数は増えない。
-- つまり、入力の領域がどれも中身とちょうど同じ大きさなら、計算できる関数は、
-- 二つの規則で同じである (`fits-room`、`room-fits`)。
-- 大きさが `n` 以上の中身は、大きさが `n` 以上の領域にある。
-- そのような領域の数は、確保しなければ増えないからである (`room-in-place`)。
--
-- 入力の領域に余りがあれば、計算できる関数は増える。
-- 一語の入った二語の領域からは、機械整数を複製した対を作れる (`twice-in-room`)。
-- 一語の領域からは作れない (`twice-not-tight`)。
--
-- `Fits` と同じく、この定理も、導出とその純粋な意味についてのものである。
-- 領域の大きさを型に書く規則は、ここでは定義しない。
-- 型の付く導出が、上のような入力のどれについても `Stays` を満たすなら、
-- どんな規則でも、計算できる関数は増えない。
module SankhataTheory.Rooms where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ¬m<m)
open import Cubical.Data.Sigma using (_×_; _,_; fst)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Class using (EveryReplace)
open import SankhataTheory.Pure
open import SankhataTheory.Uniform using (Uniform)
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Symbolic bump using (denote-uniform)
open import SankhataTheory.Sized using (size; twice)
open import SankhataTheory.Fits
open import SankhataTheory.Capacity size

private variable
  B : Type
  σ τ : Ty
  e : Tm

-- `Fits` の規則に従う導出では、入力の領域が何であっても、新しい中身は領域に入る。
fits-room : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {ρ : (v : ⟦ σ ⟧) → Room σ v} →
  FitsInPlace B σ τ f → RoomInPlace σ τ ρ f
fits-room = typed-room λ p → p

-- 領域に入る中身だけを入れ直し、確保しない導出が計算する関数は、形ごとに一様で、
-- どの `n` についても、出力にある大きさ `n` 以上の中身の数は、入力にある大きさ `n` 以上の領域の数を
-- 超えない。
room-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {ρ : (v : ⟦ σ ⟧) → Room σ v} → RoomInPlace σ τ ρ f →
  Uniform σ τ f × ((n : ℕ) (v : ⟦ σ ⟧) → atLeast n τ (f v) ≤ weightRoom (tally≥ n) σ v (ρ v))
room-in-place {σ = σ} {τ = τ} p@(_ , d , spec) =
  subst (Uniform σ τ) (funExt λ v → spec v .fst) (denote-uniform d) ,
  λ n → room-bounded (tally≥ n) p (tally≥-mono n)

-- 入力の領域が中身とちょうど同じ大きさなら、そのような関数は、`Fits` の規則でも計算できる。
-- `B` は何でもよいので、`borrow` も要らない。
room-fits : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → RoomInPlace σ τ (tight σ) f → FitsInPlace B σ τ f
room-fits p =
  fits-in-place⁻ (room-in-place p .fst) λ n → tight-bounded (tally≥ n) p (tally≥-mono n)

-- 領域の中身を取り出し、代わりに一語を入れておき、取り出した中身から作った値を入れ直す。
refill : HasType (σ ∷ own u64 ∷ own σ ∷ []) (true ∷ false ∷ false ∷ []) e τ →
  HasType (own σ ∷ []) (true ∷ [])
    (letPair (replace (var 0) (lit (fromℕ 0))) (letPair (replace (var 1) e) (var 1))) (own τ)
refill d =
  letPair (left nil) (replace (left nil) (var (here nil)) (lit (skip nil)))
    (letPair (left (left (skip nil)))
      (replace (right (left (skip nil))) (var (there tt (here (skip nil)))) d)
      (var (there tt (here (skip (skip (skip nil)))))))

-- 二語の領域から対を取り出し、同じ対を入れ直す。
reinsert : HasType (own (prod u64 u64) ∷ []) (true ∷ []) _ (own (prod u64 u64))
reinsert = refill (var (here (skip (skip nil))))

-- 一語を入れているあいだも、領域は二語のままなので、対は領域に入る。
reinsert-stays : (v : ⟦ own (prod u64 u64) ⟧) →
  Stays reinsert (v , tt) (tight (own (prod u64 u64)) v , tt)
reinsert-stays _ = (_ , _ , (1 , refl) , _) , (_ , _ , ≤-refl , _) , _

-- `Fits` の規則は、対を、代わりに入れた一語と比べるので、この導出を認めない。
reinsert-not-fits : ¬ EveryReplace B Fits reinsert
reinsert-not-fits (_ , (p , _) , _) = ¬m<m p

-- 入力の領域が二語なら、中身が一語でも、機械整数を複製した対を入れ直せる。
twice-in-room : RoomInPlace (own u64) (own (prod u64 u64)) (λ _ → (2 , 1 , refl) , tt) twice
twice-in-room =
  _ , refill (pair (both tt (skip (skip nil))) x x) ,
  λ _ → refl , refl , (_ , _ , (1 , refl) , _) , (_ , _ , ≤-refl , _) , _
  where
  x = var (here (skip (skip nil)))

-- 入力の領域が一語なら、対は入らない。
twice-not-tight : ¬ RoomInPlace (own u64) (own (prod u64 u64)) (tight (own u64)) twice
twice-not-tight p = twice-not-fits-in-place {B = Unit} (room-fits p)
