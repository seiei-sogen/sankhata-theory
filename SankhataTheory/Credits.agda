-- コストを、値が所有する資源として数える
--
-- 資源は、確保一回分の権利の数と、ヒープの断片との組である。
-- 分離積 `⊛` は、権利の数を足し、交わらない断片を合わせて、組を二つに分ける。
--
-- `CreditTriple P m Q` は、割り当て器の数える回数が増えた分だけ、権利を使う計算の仕様である。
-- 残る権利の数まで `Q` に書けば、上界ではなく、ちょうどの回数を述べる。
-- 逐次合成の規則 `credit-bind` は、回数を足さない。
-- フレーム規則 `credit-frame` は、使わない断片と一緒に、使わない権利も脇に置く。
--
-- 受け取る権利の数と残す権利の数を決めれば、`CountedTriple` と同じことを言う
-- (`counted→credit`、`credit→counted`)。確保の回数は、二つの数の差である。
-- だから、型の付いた項は、確保の回数だけ権利を渡すと、ちょうど使い切る (`credit-adequacy`)。
--
-- 権利を、値の表現が所有するものとして書くこともできる。
-- `Slot` は、一つの領域と、その中のもう一つの領域か、確保一回分の権利を持つ。
-- どちらを持つかは、領域の中のタグで決まる。アドレスからは分からない。
-- `store` は、`Slot` の領域を解放し、受け取った値を、中にあった領域か、新しく確保した領域に入れる。
-- 権利で数えれば、どちらの場合も一つの仕様で書ける (`store-credit`)。
-- 二度続けて入れるときも、回数の足し算は現れない (`store-twice`)。
-- 回数を書く `CountedTriple` では、受け取る機械の値ごとに回数を選んでよいとしても、
-- どちらの場合にも合う回数がない (`store-uncounted`)。
open import SankhataTheory.Allocator

module SankhataTheory.Credits (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm; +-zero; inj-+m; znots)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Dependent using (place; ⌜⌝-represented)

open Allocator L
open M using (_>>=_)

-- 権利の数と断片の組についての述語。
CProp : Type₁
CProp = ℕ → HProp Val

private variable
  A B : Type
  τ : Ty
  j k : ℕ
  h : Heap Val
  p : HProp Val
  q : A → HProp Val
  P F : CProp
  Q S : A → CProp
  m : M A

private
  swap-right : (l m n : ℕ) → (l + m) + n ≡ (l + n) + m
  swap-right l m n = sym (+-assoc l m n) ∙ cong (l +_) (+-comm m n) ∙ +-assoc l n m

infixr 6 _⊛_
infix 5 _holding_

-- 分離積。権利を二つに分け、断片を交わらない二つに分けて、`P` と `Q` に一つずつ渡す。
data _⊛_ (P Q : CProp) : CProp where
  sep : ∀ {n₁ n₂ h₁ h₂} → Disjoint h₁ h₂ → P n₁ h₁ → Q n₂ h₂ → (P ⊛ Q) (n₁ + n₂) (h₁ ∪ h₂)

-- 断片は `p` を満たし、権利はちょうど `k` 個ある。
data _holding_ (p : HProp Val) (k : ℕ) : CProp where
  hold : p h → (p holding k) k h

-- 計算 `m` は、`Triple` の言うとおりに動く。
-- 始めに持つ権利の数は、終わりに残る権利の数と、割り当て器の数える回数が増えた分との和に等しい。
record CreditTriple (P : CProp) (m : M A) (Q : A → CProp) : Type where
  constructor credited
  field
    spec : ∀ {n h} f s → P n h → Disjoint h f → Valid (h ∪ f) s →
      Σ[ a ∈ A ] Σ[ n' ∈ ℕ ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
        (m (mem (h ∪ f) s) ≡ ok a (mem (h' ∪ f) s')) × Disjoint h' f × Valid (h' ∪ f) s' ×
          Q a n' h' × (count s' + n' ≡ n + count s)

open CreditTriple public

-- 逐次合成。一つ目が残した権利を、二つ目が使う。
credit-bind : {g : A → M B} → CreditTriple P m Q → (∀ a → CreditTriple (Q a) (g a) S) →
  CreditTriple P (m >>= g) S
credit-bind {g = g} hm hg .spec f s hP hd hv =
  let (a , n₁ , _ , s₁ , e₁ , hd₁ , hv₁ , hQ , c₁) = hm .spec f s hP hd hv
      (b , n₂ , h₂ , s₂ , e₂ , hd₂ , hv₂ , hS , c₂) = hg a .spec f s₁ hQ hd₁ hv₁
  in b , n₂ , h₂ , s₂ , cong (λ r → M.bindRes r g) e₁ ∙ e₂ , hd₂ , hv₂ , hS ,
     c₂ ∙ +-comm n₁ (count s₁) ∙ c₁

-- フレーム規則。計算は、`F` が所有する断片を書き換えず、`F` が所有する権利を使わない。
credit-frame : (F : CProp) → CreditTriple P m Q → CreditTriple (P ⊛ F) m (λ a → Q a ⊛ F)
credit-frame {m = m} F hm .spec f s (sep {n₁ = n₁} {n₂ = n₂} {h₁ = h₁} {h₂ = h₂} d₁₂ hP hF) hd hv =
  let (d₁ , d₂) = disjoint-union-left-inv hd
      (a , n' , h' , s' , e , hd' , hv' , hQ , c) =
        hm .spec (h₂ ∪ f) s hP (disjoint-union-right d₁₂ d₁)
          (subst (λ H → Valid H s) (union-assoc h₁ h₂ f) hv)
      (d₁₂' , d₁') = disjoint-union-right-inv hd'
  in a , n' + n₂ , h' ∪ h₂ , s' ,
     cong (λ H → m (mem H s)) (union-assoc h₁ h₂ f) ∙ e ∙
       cong (λ H → ok a (mem H s')) (sym (union-assoc h' h₂ f)) ,
     disjoint-union-left d₁' d₂ ,
     subst (λ H → Valid H s') (sym (union-assoc h' h₂ f)) hv' ,
     sep d₁₂' hQ hF ,
     +-assoc (count s') n' n₂ ∙ cong (_+ n₂) c ∙ swap-right n₁ (count s) n₂

-- `⊛` の左右を入れ替える。
⊛-comm : ∀ {n} → (P ⊛ F) n h → (F ⊛ P) n h
⊛-comm {P = P} {F = F} (sep {n₁ = n₁} {n₂ = n₂} d p f) =
  subst2 (F ⊛ P) (+-comm n₂ n₁) (union-comm (disjoint-sym d)) (sep (disjoint-sym d) f p)

-- 事前条件を強め、事後条件を弱める。
credit-conseq : {P' : CProp} {Q' : A → CProp} → (∀ {n h} → P' n h → P n h) →
  CreditTriple P m Q → (∀ a {n h} → Q a n h → Q' a n h) → CreditTriple P' m Q'
credit-conseq pre hm post .spec f s hP hd hv =
  let (a , n' , h' , s' , e , hd' , hv' , hQ , c) = hm .spec f s (pre hP) hd hv
  in a , n' , h' , s' , e , hd' , hv' , post a hQ , c

-- 何もしない計算は、権利を使わない。
credit-pure : {a : A} → (∀ {n h} → P n h → Q a n h) → CreditTriple P (M.pure a) Q
credit-pure post .spec {n = n} {h = h} _ s hP hd hv =
  _ , n , h , s , refl , hd , hv , post hP , +-comm (count s) n

-- `k` 回確保する計算は、`k + j` 個の権利を受け取って、`j` 個を残す。
counted→credit : CountedTriple k p m q → CreditTriple (p holding k + j) m (λ a → q a holding j)
counted→credit {k = k} {j = j} hm .spec f s (hold hp) hd hv =
  let (a , h' , s' , e , hd' , hv' , hq , c) = hm .spec _ f s hp hd hv
  in a , j , h' , s' , e , hd' , hv' , hold hq , cong (_+ j) c ∙ swap-right k (count s) j

-- 逆も言える。受け取る権利と残す権利の差が、確保の回数である。
credit→counted : CreditTriple (p holding k + j) m (λ a → q a holding j) → CountedTriple k p m q
credit→counted {k = k} {j = j} hm .spec _ f s hp hd hv with hm .spec f s (hold hp) hd hv
... | a , _ , h' , s' , e , hd' , hv' , hold hq , c =
  a , h' , s' , e , hd' , hv' , hq , inj-+m {m = j} (c ∙ swap-right k j (count s))

-- 確保は、権利を一つ使う。
credit-alloc : (w : Val) → CreditTriple (emp holding 1) (M.alloc w) (λ a → a ↦ w holding 0)
credit-alloc w = counted→credit (triple-alloc w)

-- 適合性。型の付いた項に、確保の回数 `allocs d γ` だけ権利を渡すと、ちょうど使い切る。
credit-adequacy : ∀ {Δ u e} (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  CreditTriple (REnv Δ u γ ρ holding allocs d γ) (run e ρ) (λ w → R τ (denote d γ) w holding 0)
credit-adequacy {τ = τ} {Δ = Δ} {u = u} {e = e} d γ ρ =
  subst (λ n → CreditTriple (REnv Δ u γ ρ holding n) (run e ρ) (λ w → R τ (denote d γ) w holding 0))
    (+-zero (allocs d γ)) (counted→credit (fundamental d γ ρ))

-- `Slot` の持つ値の型。領域の中に、もう一つの領域か、機械整数を置く。
Box : Ty
Box = own (sum (own u64) u64)

-- 外側の領域と、その中の領域か、確保一回分の権利を持つ。権利を持つときの機械整数は、使わない。
data Slot (w : Val) : CProp where
  region : ∀ {n} → R Box (inl n) w h → Slot w 0 h
  credit : ∀ {n} → R Box (inr n) w h → Slot w 1 h

-- 変数 `0` の `Slot` を使って、変数 `1` の値を領域に入れる項。外側の領域は解放する。
-- 中に領域があれば中身を取り替え、なければ確保する。
store : Tm
store = case (free (var 0)) (letPair (replace (var 0) (var 2)) (var 1)) (alloc (var 2))

-- `store` には型が付く。タグが `inl` なら確保せず、`inr` なら一度だけ確保する。
store-typed : HasType (Box ∷ τ ∷ []) (true ∷ true ∷ []) store (own τ)
store-typed = case (left (right nil)) (free (var (here (skip nil))))
  (letPair (left (skip (left nil)))
    (replace (left (skip (right nil))) (var (here (skip (skip nil))))
      (var (there _ (there _ (here nil)))))
    (var (there _ (here (skip (skip (skip nil)))))))
  (alloc (var (there _ (there _ (here nil)))))

-- `store` は、`Slot` の持つ領域か権利を、ちょうど使い切る。確保したかどうかは、仕様に現れない。
store-credit : ∀ {w₁ w₂} (v : ⟦ τ ⟧) → CreditTriple (Slot w₁ ⊛ (R τ v w₂ holding 0))
  (run store (w₁ ∷ w₂ ∷ [])) (λ w → R (own τ) v w holding 0)
store-credit {w₁ = w₁} {w₂} v .spec f s (sep d (region {n = n} r) (hold r₂)) hd hv =
  credit-adequacy store-typed (inl n , v , tt) (w₁ ∷ w₂ ∷ []) .spec f s
    (hold (sep d r (sep-emp⁻ r₂))) hd hv
store-credit {w₁ = w₁} {w₂} v .spec f s (sep d (credit {n = n} r) (hold r₂)) hd hv =
  credit-adequacy store-typed (inr n , v , tt) (w₁ ∷ w₂ ∷ []) .spec f s
    (hold (sep d r (sep-emp⁻ r₂))) hd hv

-- 二つの `Slot` に続けて入れる。確保は 0 回から 2 回までありうるが、回数の足し算は現れない。
store-twice : ∀ {σ w₁ w₂ w₃ w₄} (v : ⟦ σ ⟧) (v' : ⟦ τ ⟧) →
  CreditTriple ((Slot w₁ ⊛ (R σ v w₂ holding 0)) ⊛ (Slot w₃ ⊛ (R τ v' w₄ holding 0)))
    (run store (w₁ ∷ w₂ ∷ []) >>= λ w → run store (w₃ ∷ w₄ ∷ []) >>= λ w' → M.pure (pair w w'))
    (λ w → R (prod (own σ) (own τ)) (v , v') w holding 0)
store-twice v v' =
  credit-bind (credit-frame _ (store-credit v)) λ _ →
    credit-bind (credit-conseq ⊛-comm (credit-frame _ (store-credit v')) λ _ → ⊛-comm) λ _ →
      credit-pure λ { (sep d (hold r) (hold r')) → hold (prod (sep d r r')) }

-- 同じところから始まる一つの計算について、二つの三つ組が述べる回数は等しい。
counts-agree : ∀ {p' : HProp Val} {q' f s} → CountedTriple j p m q → CountedTriple k p' m q' →
  p h → p' h → Disjoint h f → Valid (h ∪ f) s → j ≡ k
counts-agree {s = s} hm hm' hp hp' hd hv =
  let (_ , _ , _ , e , _ , _ , _ , c) = hm .spec _ _ s hp hd hv
      (_ , _ , _ , e' , _ , _ , _ , c') = hm' .spec _ _ s hp' hd hv
  in inj-+m {m = count s} (sym c ∙ cong count (cong next (ok-inj-mem (sym e ∙ e'))) ∙ c')

-- どちらの場合かを隠すと、受け取る機械の値ごとに回数を選んでも、`store` に合う回数はない。
-- 同じアドレスの領域に、`inl` の値があれば 0 回、`inr` の値があれば 1 回確保するからである。
store-uncounted : (n : Word64) (k : Val → Val → ℕ) → ¬ (∀ {w₁ w₂} →
  CountedTriple (k w₁ w₂) (ex (λ x → R Box x w₁) ∗ R u64 n w₂) (run store (w₁ ∷ w₂ ∷ []))
    (R (own u64) n))
store-uncounted n k H =
  let (_ , _ , _ , r , d , hv) = place L (⌜⌝-represented L Box) (inl n) start-valid
  in clash r d hv
  where
  at : (x : ⟦ Box ⟧) {w : Val} {f : Heap Val} {s : State} → R Box x w h → Disjoint h f →
    Valid (h ∪ f) s → k w (int n) ≡ allocs (store-typed {τ = u64}) (x , n , tt)
  at x r d hv = counts-agree H (fundamental (store-typed {τ = u64}) (x , n , tt) (_ ∷ _ ∷ []))
    (sep-mono (x ,_) u64 (sep-emp⁻ r)) (sep-mono (λ r → r) (λ e → sep-emp⁻ (u64 e)) (sep-emp⁻ r))
    d hv
  -- 外側の領域の中身だけを `inr` の値に取り替える。中にあった領域は、使わない断片とみる。
  clash : ∀ {w s} → R Box (inl n) w h → Disjoint h ∅ → Valid (h ∪ ∅) s → ⊥
  clash {s = s} r@(own {w = c} {p = p} (sep d₁₂ pts _)) d hv = znots (sym (at (inl n) r d hv) ∙
    at (inr n) (own (sep-mono (λ r → r) (λ e → inr (u64 e)) (sep-emp⁻ pts)))
      (disjoint-single-left {a = p} (disjoint-single-left-inv {a = p} {w = c} d₁₂))
      (write-valid p c (inr (int n)) (subst (λ h → Valid h s) (union-empty _) hv)))
