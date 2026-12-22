-- 領域に入る中身だけを入れ直す、確保しない導出が計算する関数の特徴づけ
--
-- 領域の大きさが確保したときに決まるなら、大きい中身を入れ直すことはできず、小さい中身は入れ直せる。
-- そこで、どの `replace` も、古い中身より大きくない型の中身を入れる導出を考える (`Fits`)。
-- このような導出で、確保せずに計算できる純粋な関数は、形ごとに一様で、
-- どの `n` についても、大きさが `n` 以上の領域の数を増やさない関数である
-- (`fits-in-place`、`fits-in-place⁻`)。
--
-- 逆向きの証明では、出力に要る領域を、大きいものから順に割り当てる (`adjust`)。
-- 残りはどれも、割り当てたものより大きくない。だから、入る領域のうち、どれを割り当ててもよい。
--
-- この条件は、大きさを等しく保つことより緩い (`sized-fits`)。
-- 対の一つ目だけを残す関数は、この条件なら確保せずに計算でき、大きさを等しく保つと計算できない
-- (`fst-fits-in-place`、`fst-not-sized-in-place`)。
--
-- 比べるのは、そのときの中身の型の大きさである。領域そのものの大きさは、型に現れない。
-- だから、小さい中身を入れたあとに、もとの大きさの中身を入れ直すことは、領域には入るが、認めない。
--
-- `Sized` と同じく、この定理も、導出とその純粋な意味についてのものである。
-- 導出の項が機械の上でも確保しないことは、`fits-runs` で示す。
module SankhataTheory.Fits where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; injSuc; snotz)
open import Cubical.Data.Nat.Order
  using (_≤_; ≤Dec; splitℕ-≤; zero-≤; suc-≤-suc; pred-≤-pred; predℕ-≤-predℕ; ≤-refl; ≤-trans;
    ≤-+k; ≤SumLeft; ≤SumRight; <-weaken; ¬-<-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Class
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.Conservation using (swap-left)
open import SankhataTheory.Allocator
open import SankhataTheory.InPlace using (InPlace; typed-in-place)
open import SankhataTheory.ClassInPlace using (typed-in-place-bounded)
open import SankhataTheory.Sized

private variable
  B N : Type
  σ τ : Ty

-- 型 `σ` の中身が入っていた領域に、型 `τ` の中身が入る。
Fits : Ty → Ty → Type
Fits σ τ = size τ ≤ size σ

-- `k` が `n` 以上なら `1`、そうでなければ `0`。
tally≥ : ℕ → ℕ → ℕ
tally≥ n k = indicator (≤Dec n k)

-- 純粋な値の表現が所有する領域のうち、中身の大きさが `n` 以上のものの数。
atLeast : ℕ → (τ : Ty) → ⟦ τ ⟧[ N ] → ℕ
atLeast n = weight λ a → tally≥ n (size a)

private
  tally≥-mono : (n : ℕ) {j k : ℕ} → j ≤ k → tally≥ n j ≤ tally≥ n k
  tally≥-mono n {j} {k} p with ≤Dec n j
  ... | yes q = indicator-yes (≤Dec n k) (≤-trans q p)
  ... | no _ = zero-≤

-- 新しい中身が古い中身より大きくならない導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
FitsInPlace : (B : Type) (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
FitsInPlace B = TypedInPlace B Fits

-- 入る中身だけを入れ直し、確保しない導出が計算する関数は、形ごとに一様で、
-- どの `n` についても、大きさが `n` 以上の領域の数を増やさない。
fits-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → FitsInPlace B σ τ f →
  Uniform σ τ f × ((n : ℕ) (v : ⟦ σ ⟧) → atLeast n τ (f v) ≤ atLeast n σ v)
fits-in-place p =
  let (u , le) = typed-in-place-bounded _ sizes p in u , λ n → le _ (tally≥-mono n)

module _ {B : Type} where
  open import SankhataTheory.Code B Fits
  open import SankhataTheory.Assemble B sizes Fits (λ p → 0 , sym p)

  private
    -- 空いた領域に入れておく中身は、領域の大きさの順に大きくなる。
    blank-fits : {m k : ℕ} → m ≤ k →
      Fits (Classification.blank sizes k) (Classification.blank sizes m)
    blank-fits p =
      subst2 _≤_ (sym (size-words _)) (sym (size-words _)) (suc-≤-suc (predℕ-≤-predℕ p))

    -- 並び `m ∷ ms` のうち、いちばん大きいもの `t` を先頭に出す。残りの並びは `ls` である。
    largest : (m : ℕ) (ms : List ℕ) → Σ[ t ∈ ℕ ] Σ[ ls ∈ List ℕ ]
      ((n : ℕ) → ¬ n ≤ t → total (tally≥ n) (m ∷ ms) ≡ 0) ×
      ((w : ℕ → ℕ) → total w (m ∷ ms) ≡ total w (t ∷ ls)) × Refit (t ∷ ls) (m ∷ ms) 0
    largest m [] =
      m , [] , (λ n p → cong (_+ 0) (indicator-no (≤Dec n m) p)) , (λ _ → refl) , _ , code-var
    largest m (i ∷ ms) with largest i ms
    ... | (t , ls , top , same , _ , c) with splitℕ-≤ t m
    ... | inl t≤m =
      m , i ∷ ms ,
      (λ n p → cong₂ _+_ (indicator-no (≤Dec n m) p) (top n λ q → p (≤-trans q t≤m))) ,
      (λ _ → refl) , _ , code-var
    ... | inr m<t =
      t , m ∷ ls ,
      (λ n p → cong₂ _+_ (indicator-no (≤Dec n m) λ q → p (≤-trans q (<-weaken m<t))) (top n p)) ,
      (λ w → cong (w m +_) (same w) ∙ swap-left (w m) (w t) _) , _ , left-comm ⨾ second c

    -- どの `n` についても、大きさが `n` 以上の領域が足りていれば、確保せずに並びを変えられる。
    -- `l` は並び `ms` の長さで、再帰が止まることを示すために使う。
    adjust : (l : ℕ) (ks ms : List ℕ) → total (λ _ → 1) ms ≡ l →
      ((n : ℕ) → total (tally≥ n) ms ≤ total (tally≥ n) ks) → Refit ks ms 0
    adjust _ ks [] _ _ = release ks
    adjust zero _ (_ ∷ _) p _ = ⊥.rec (snotz p)
    adjust (suc l) ks (m ∷ ms) p enough with largest m ms
    ... | (t , ls , top , same , _ , c)
      with find (≤Dec t) ks (≤-trans (≤-trans (indicator-yes (≤Dec t t) ≤-refl) ≤SumLeft)
        (subst (_≤ total (tally≥ t) ks) (same _) (enough t)))
    ... | (k , ks' , t≤k , same' , _ , c') =
      _ , c' ⨾ relabel {k} {t} (blank-fits t≤k) .snd ⨾
        second (adjust l ks' ls (injSuc (sym (same λ _ → 1) ∙ p)) rest .snd) ⨾ c
      where
      -- `n` が `t` 以下なら、両辺から一つずつ減る。`t` を超えるなら、左辺は `0` である。
      rest : (n : ℕ) → total (tally≥ n) ls ≤ total (tally≥ n) ks'
      rest n with ≤Dec n t | ≤Dec n k | subst2 _≤_ (same (tally≥ n)) (same' (tally≥ n)) (enough n)
      ... | yes _ | yes _ | q = pred-≤-pred q
      ... | yes n≤t | no n≰k | _ = ⊥.rec (n≰k (≤-trans n≤t t≤k))
      ... | no n≰t | _ | _ =
        ≤-trans (subst (total (tally≥ n) ls ≤_) (sym (same _) ∙ top n n≰t) ≤SumRight) zero-≤

  -- 逆に、そのような関数には、それを計算する、入る中身だけを入れ直し、確保しない導出がある。
  fits-in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Uniform σ τ f →
    ((n : ℕ) (v : ⟦ σ ⟧) → atLeast n τ (f v) ≤ atLeast n σ v) → FitsInPlace B σ τ f
  fits-in-place⁻ = assemble-in-place tally≥ λ ks ms → adjust _ ks ms refl

-- このような導出の項は、どの割り当て器のもとでも、機械の上で確保せずに `f` を計算する。
fits-runs : {f : ⟦ σ ⟧ → ⟦ τ ⟧} (L : Allocator) → FitsInPlace B σ τ f → InPlace L σ τ f
fits-runs L (_ , d , _ , spec) = typed-in-place L d spec

-- 大きさを保つ導出で計算できる関数は、どれも、入る中身だけを入れ直す導出で計算できる。
sized-fits : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → SizedInPlace B σ τ f → FitsInPlace B σ τ f
sized-fits p =
  let (u , le) = typed-in-place-bounded _ sizes p
  in fits-in-place⁻ u λ n → le _ λ q → 0 , cong (tally≥ n) (sym q)

-- 二語の領域にある対の一つ目だけを残すことは、確保しないで計算できる。
fst-fits-in-place : FitsInPlace ⊥ (own (prod u64 u64)) (own u64) fst
fst-fits-in-place =
  fits-in-place⁻ ((λ _ → var (inl tt)) , λ _ → refl) λ n _ → ≤-+k (tally≥-mono n (1 , refl))

-- 大きさを等しく保つなら、一語の領域が手元にないので、確保が要る。
fst-not-sized-in-place : ¬ SizedInPlace B (own (prod u64 u64)) (own u64) fst
fst-not-sized-in-place p = ¬-<-zero (sized-in-place p .snd 1 (fromℕ 0 , fromℕ 0))

-- 機械整数を複製して対にすると、一語の領域には入らない。
twice-not-fits-in-place : ¬ FitsInPlace B (own u64) (own (prod u64 u64)) twice
twice-not-fits-in-place p = ¬-<-zero (fits-in-place p .snd 2 (fromℕ 0))
