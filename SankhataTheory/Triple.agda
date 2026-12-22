-- 機械の計算の仕様
--
-- `Triple P m Q` は、分離論理の三つ組である。
-- フレームを定義に入れてあるので、三つのことを一度に言う。
-- 計算はメモリエラーを起こさずに停止する。
-- 計算は、自分が所有しない断片に触れない。
-- 停止したときに残る断片は、事後条件が述べるものだけである。
module SankhataTheory.Triple where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Maybe as Maybe using (just)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Machine

open M using (_>>=_)

private variable
  A B C X : Type

-- 機械の計算 `m` の仕様。
-- `P` を満たす断片 `h` と、`h` と交わらないどんな断片 `f` に対しても、
-- `m` は `h ∪ f` から始めてエラーなく停止する。
-- 停止したときのヒープは `h' ∪ f` の形で、結果 `a` と `h'` は `Q a h'` を満たす。
--
-- `n` は機械が次に確保するアドレスである。
-- `h ∪ f` が `n` 以上のアドレスを使っていないことを仮定し、停止したときにも同じことが成り立つと結論する。
--
-- レコードで包むのは、`P`、`m`、`Q` を型検査器が推論できるようにするためである。
record Triple (P : HProp Val) (m : M A) (Q : A → HProp Val) : Type where
  constructor triple
  field
    spec : ∀ h f n → P h → Disjoint h f → Fresh (h ∪ f) n →
      Σ[ a ∈ A ] Σ[ h' ∈ Heap Val ] Σ[ n' ∈ Addr ]
        (m (mem (h ∪ f) n) ≡ ok a (mem (h' ∪ f) n')) × Disjoint h' f × Fresh (h' ∪ f) n' × Q a h'

open Triple public

private variable
  P P' P₁ P₂ F : HProp Val
  Q Q' Q₁ : A → HProp Val
  Q₂ : B → HProp Val
  S : C → HProp Val
  m : M A
  m₂ : M B

triple-pure : {a : A} → P ⊢ Q a → Triple P (M.pure a) Q
triple-pure {a = a} hQ .spec h _ n hP hd hn = a , h , n , refl , hd , hn , hQ hP

triple-bind : {k : A → M B} → Triple P m Q → (∀ a → Triple (Q a) (k a) S) → Triple P (m >>= k) S
triple-bind {k = k} hm hk .spec h f n hP hd hn =
  let (a , h₁ , n₁ , e₁ , hd₁ , hn₁ , hQ) = hm .spec h f n hP hd hn
      (b , h₂ , n₂ , e₂ , hd₂ , hn₂ , hS) = hk a .spec h₁ f n₁ hQ hd₁ hn₁
  in b , h₂ , n₂ , cong (λ r → M.bindRes r k) e₁ ∙ e₂ , hd₂ , hn₂ , hS

-- 事前条件を強め、事後条件を弱める。
triple-conseq : P' ⊢ P → Triple P m Q → (∀ a → Q a ⊢ Q' a) → Triple P' m Q'
triple-conseq hP hm hQ .spec h f n hP' hd hn =
  let (a , h' , n' , e , hd' , hn' , hQa) = hm .spec h f n (hP hP') hd hn
  in a , h' , n' , e , hd' , hn' , hQ a hQa

triple-exists : {P : X → HProp Val} → (∀ x → Triple (P x) m Q) → Triple (ex P) m Q
triple-exists H .spec h f n (x , hP) = H x .spec h f n hP

-- フレーム規則。計算は、`F` が所有する断片に触れない。
triple-frame : (F : HProp Val) → Triple P m Q → Triple (P ∗ F) m (λ a → Q a ∗ F)
triple-frame {m = m} F hm .spec _ f n (sep {h₁ = h₁} {h₂ = h₂} d₁₂ hP hF) hd hn =
  let (d₁ , d₂) = disjoint-union-left-inv hd
      (a , h₁' , n' , e , hd' , hn' , hQ) =
        hm .spec h₁ (h₂ ∪ f) n hP (disjoint-union-right d₁₂ d₁)
          (subst (λ H → Fresh H n) (union-assoc h₁ h₂ f) hn)
      (d₁₂' , d₁') = disjoint-union-right-inv hd'
  in a , h₁' ∪ h₂ , n' ,
     cong (λ H → m (mem H n)) (union-assoc h₁ h₂ f) ∙ e ∙
       cong (λ H → ok a (mem H n')) (sym (union-assoc h₁' h₂ f)) ,
     disjoint-union-left d₁' d₂ ,
     subst (λ H → Fresh H n') (sym (union-assoc h₁' h₂ f)) hn' ,
     sep d₁₂' hQ hF

-- `m` が `P₁` だけを使い、残りの `F` を続きの計算に渡す。
triple-bind-frame : {k : A → M B} → P ⊢ P₁ ∗ F → Triple P₁ m Q₁ →
  (∀ a → Triple (Q₁ a ∗ F) (k a) S) → Triple P (m >>= k) S
triple-bind-frame {F = F} hP hm hk =
  triple-bind (triple-conseq hP (triple-frame F hm) (λ _ hQ → hQ)) hk

-- 二つの計算を順に動かす。事前条件を二つに分けて、一つずつ渡す。
triple-bind₂ : {k : A → B → M C} → P ⊢ P₁ ∗ P₂ → Triple P₁ m Q₁ → Triple P₂ m₂ Q₂ →
  (∀ a b → Triple (Q₁ a ∗ Q₂ b) (k a b) S) → Triple P (m >>= λ a → m₂ >>= λ b → k a b) S
triple-bind₂ hP h₁ h₂ hk =
  triple-bind-frame hP h₁ λ a →
    triple-bind-frame sep-comm h₂ λ b → triple-conseq sep-comm (hk a b) (λ _ hQ → hQ)

-- 確保は、新しい領域を一つ作る。
triple-alloc : (w : Val) → Triple emp (M.alloc w) (λ a → a ↦ w)
triple-alloc w .spec _ f n ε _ hn =
  n , single n w , suc n , cong (λ H → ok n (mem H (suc n))) (insert≡single-union f n w) ,
  disjoint-single-left (hn n ≤-refl) ,
  fresh-union (fresh-single ≤-refl) (fresh-mono hn ≤-sucℕ) , pts

-- 解放は、領域を一つ消費して、中身を返す。
triple-free : (a : Addr) (w : Val) → Triple (a ↦ w) (M.free a) (λ r → ⌜ r ≡ w ⌝)
triple-free a w .spec _ f n pts hd hn =
  w , ∅ , n ,
  cong (Maybe.rec _ _) (subset-union-left (single a w) f a w (single-same a w)) ∙
    cong (λ H → ok w (mem H n)) (erase-single-union {a = a} {w = w} hd) ,
  disjoint-empty-left f , fresh-union-inv {h₁ = single a w} hn .snd , lift refl

-- その場での書き換えは、領域を保ったまま中身を取り替え、古い中身を返す。
triple-swap : (a : Addr) (w w' : Val) →
  Triple (a ↦ w) (M.swap a w') (λ r → ⌜ r ≡ w ⌝ ∗ a ↦ w')
triple-swap a w w' .spec _ f n pts hd hn =
  let (hn₁ , hn₂) = fresh-union-inv {h₁ = single a w} hn in
  w , single a w' , n ,
  cong (Maybe.rec _ _) (subset-union-left (single a w) f a w (single-same a w)) ∙
    cong (λ H → ok w (mem H n)) (insert-single-union a w w' f) ,
  disjoint-single-left (disjoint-single-left-inv {a = a} {w = w} hd) ,
  fresh-union (fresh-single (fresh-single-inv {a = a} {w = w} hn₁)) hn₂ , lift-sep⁻ refl pts
