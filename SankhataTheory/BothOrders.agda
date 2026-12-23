-- どちらの順でも使える断片は、別々に使えるか
--
-- ヒープ述語 `P`、`Q`、`R`、`S` について、断片の三つの使い方を比べる。
--
-- - 別々に使う (`Apart`)。断片は、二つの分離含意 `P −∗ Q` と `R −∗ S` に分かれる。
-- - 順に使う (`Seq`)。`P` を渡すと `Q` が返り、その残りに `R` を渡すと `S` が返る。
-- - 櫛の形で使う (`Comb`)。`P` を渡し、`Q` から `R` を作る断片を渡すと、`S` が返る。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
-- 言語も機械も出てこない。断片の中身の型 `A` は、何でもよい。
module SankhataTheory.BothOrders where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import SankhataTheory.Heap
open import SankhataTheory.HProp

private variable
  A : Type

-- 順に使う。`P` を渡すと `Q` が返り、その残りに `R` を渡すと `S` が返る。
Seq : (P Q R S : HProp A) → HProp A
Seq P Q R S = P −∗ (Q ∗ (R −∗ S))

-- 別々に使う。
Apart : (P Q R S : HProp A) → HProp A
Apart P Q R S = (P −∗ Q) ∗ (R −∗ S)

-- 二つの述語が、断片について食い違わない。一つのヒープの部分のうち、`Q` を満たすものと `Q'` を満たすものは、等しい。
Agree : (Q Q' : HProp A) → Type
Agree {A = A} Q Q' = ∀ {h₁ h₂ H : Heap A} → Q h₁ → Q' h₂ → h₁ ⊆ H → h₂ ⊆ H → h₁ ≡ h₂

-- 精密である。一つのヒープの部分のうち、`Q` を満たすものは、高々一つである。
Precise : HProp A → Type
Precise Q = Agree Q Q

-- 余地がある。`P` を満たす断片と `R` を満たす断片を、`h` とも、互いにも、交わらないように取れる。
Room : (P R : HProp A) → Heap A → Type
Room {A = A} P R h =
  Σ[ p ∈ Heap A ] Σ[ r ∈ Heap A ] P p × R r × Disjoint p r × Disjoint h p × Disjoint h r

-- 予想 1。別々に使えるなら、どちらの順でも使える。
ApartBoth : Type₁
ApartBoth = {A : Type} (P Q R S : HProp A) (h : Heap A) →
  Apart P Q R S h → Seq P Q R S h × Seq R S P Q h

-- 予想 2。余地があれば、どちらの順でも使える断片は、別々に使える。述語には、何も仮定しない。
BothApartAny : Type₁
BothApartAny = {A : Type} (P Q R S : HProp A) (h : Heap A) → Room P R h →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 3。返す述語が二つとも精密で、`P` を満たす断片と `R` を満たす断片を、それぞれ `h` と交わらないように取れるなら、
-- どちらの順でも使える断片は、別々に使える。二つの断片が互いに交わらないことは、仮定しない。
BothApartOwnRoom : Type₁
BothApartOwnRoom = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Precise S →
  (Σ[ p ∈ Heap A ] P p × Disjoint h p) → (Σ[ r ∈ Heap A ] R r × Disjoint h r) →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 4。返す述語の片方が精密で、余地があれば、どちらの順でも使える断片は、別々に使える。
BothApart : Type₁
BothApart = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Room P R h →
  Seq P Q R S h → Seq R S P Q h → Apart P Q R S h

-- 予想 5。予想 4 を、渡す断片と返る断片が添字を持ち、返る断片が順によって違ってよい形に広げる。
-- 先に `P i` を渡す順では `Q i` と `S i j` が返り、先に `R j` を渡す順では `S' j` と `Q' j i` が返る。
-- 一組の添字 `i`、`j` について、`Q i` と `Q' j i` が食い違わず、余地があれば、断片は、別々の二つの分離含意に分かれる。
BothApartAll : Type₁
BothApartAll = {A I J : Type} (P : I → HProp A) (R : J → HProp A)
  (Q : I → HProp A) (S : I → J → HProp A) (S' : J → HProp A) (Q' : J → I → HProp A)
  (h : Heap A) (i : I) (j : J) → Agree (Q i) (Q' j i) → Room (P i) (R j) h →
  (all λ i → P i −∗ (Q i ∗ all λ j → R j −∗ S i j)) h →
  (all λ j → R j −∗ (S' j ∗ all λ i → P i −∗ Q' j i)) h →
  ((all λ i → P i −∗ Q' j i) ∗ (all λ j → R j −∗ S i j)) h

-- 櫛の形。`P` を渡し、`Q` から `R` を作る断片を渡すと、`S` が返る。
-- Kissinger & Uijlen (2019) が、片方向にだけ信号を送れる過程に付ける型 `A ⊸ (A' ⊸ B) ⊸ B'` を、分離論理の結合子で写したものである。
Comb : (P Q R S : HProp A) → HProp A
Comb P Q R S = P −∗ ((Q −∗ R) −∗ S)

-- 予想 6。順に使える断片は、櫛の形でも使える。
SeqComb : Type₁
SeqComb = {A : Type} (P Q R S : HProp A) (h : Heap A) → Seq P Q R S h → Comb P Q R S h

-- 予想 7。返す述語が二つとも精密で、余地があれば、どちらの順の櫛の形でも使える断片は、別々に使える。
CombBothApart : Type₁
CombBothApart = {A : Type} (P Q R S : HProp A) (h : Heap A) → Precise Q → Precise S → Room P R h →
  Comb P Q R S h → Comb R S P Q h → Apart P Q R S h
