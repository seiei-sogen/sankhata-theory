-- 機械の計算の仕様
--
-- `Triple P m Q` は、分離論理の三つ組である。
-- フレームを定義に入れてあるので、三つのことを一度に言う。
-- 計算はメモリエラーを起こさずに停止する。
-- 計算は、自分が所有しない断片を書き換えない。
-- 停止したときに残る断片は、事後条件が述べるものだけである。
--
-- `CountedTriple k P m Q` は、これに確保の回数を加えたものである。
-- 規則はこちらについて示す。割り当て器 `L` は何でもよい。
open import SankhataTheory.Allocator

module SankhataTheory.Triple (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Maybe as Maybe using (just)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm; +-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import SankhataTheory.Syntax using (word64)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Machine word64 L

open Allocator L
open M using (_>>=_)

private variable
  A B C X : Type

-- 機械の計算 `m` の仕様。
-- `P` を満たす断片 `h` と、`h` と交わらないどんな断片 `f` に対しても、
-- `m` は `h ∪ f` から始めてエラーなく停止する。
-- 停止したときのヒープは `h' ∪ f` の形で、結果 `a` と `h'` は `Q a h'` を満たす。
--
-- `s` は割り当て器の状態である。
-- `s` が `h ∪ f` に合っていることを仮定し、停止したときにも同じことが成り立つと結論する。
--
-- レコードで包むのは、`P`、`m`、`Q` を型検査器が推論できるようにするためである。
record Triple (P : HProp Val) (m : M A) (Q : A → HProp Val) : Type where
  constructor triple
  field
    spec : ∀ h f s → P h → Disjoint h f → Valid (h ∪ f) s →
      Σ[ a ∈ A ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
        (m (mem (h ∪ f) s) ≡ ok a (mem (h' ∪ f) s')) × Disjoint h' f × Valid (h' ∪ f) s' × Q a h'

-- `Triple P m Q` が成り立ち、`m` はちょうど `k` 回だけ確保する。
record CountedTriple (k : ℕ) (P : HProp Val) (m : M A) (Q : A → HProp Val) : Type where
  constructor counted
  field
    spec : ∀ h f s → P h → Disjoint h f → Valid (h ∪ f) s →
      Σ[ a ∈ A ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
        (m (mem (h ∪ f) s) ≡ ok a (mem (h' ∪ f) s')) × Disjoint h' f × Valid (h' ∪ f) s' ×
          Q a h' × (count s' ≡ k + count s)

open Triple public
open CountedTriple public

private variable
  i j k : ℕ
  P P' P₁ P₂ F : HProp Val
  Q Q' Q₁ : A → HProp Val
  Q₂ : B → HProp Val
  S : C → HProp Val
  m : M A
  m₂ : M B

-- 確保の回数を忘れる。
forget : CountedTriple k P m Q → Triple P m Q
forget hm .spec h f s hP hd hv =
  let (a , h' , s' , e , hd' , hv' , hQ , _) = hm .spec h f s hP hd hv
  in a , h' , s' , e , hd' , hv' , hQ

-- 等しい回数に取り替える。
triple-count : i ≡ j → CountedTriple i P m Q → CountedTriple j P m Q
triple-count {P = P} {m = m} {Q = Q} e = subst (λ k → CountedTriple k P m Q) e

triple-pure : {a : A} → P ⊢ Q a → CountedTriple 0 P (M.pure a) Q
triple-pure {a = a} hQ .spec h _ s hP hd hv = a , h , s , refl , hd , hv , hQ hP , refl

triple-bind : {g : A → M B} → CountedTriple i P m Q → (∀ a → CountedTriple j (Q a) (g a) S) →
  CountedTriple (i + j) P (m >>= g) S
triple-bind {i = i} {j = j} {g = g} hm hg .spec h f s hP hd hv =
  let (a , h₁ , s₁ , e₁ , hd₁ , hv₁ , hQ , c₁) = hm .spec h f s hP hd hv
      (b , h₂ , s₂ , e₂ , hd₂ , hv₂ , hS , c₂) = hg a .spec h₁ f s₁ hQ hd₁ hv₁
  in b , h₂ , s₂ , cong (λ r → M.bindRes r g) e₁ ∙ e₂ , hd₂ , hv₂ , hS ,
     c₂ ∙ cong (j +_) c₁ ∙ +-assoc j i (count s) ∙ cong (_+ count s) (+-comm j i)

-- 続きの計算が確保しないとき。
triple-then : {g : A → M B} → CountedTriple i P m Q → (∀ a → CountedTriple 0 (Q a) (g a) S) →
  CountedTriple i P (m >>= g) S
triple-then hm hg = triple-count (+-zero _) (triple-bind hm hg)

-- 事前条件を強め、事後条件を弱める。
triple-conseq : P' ⊢ P → CountedTriple k P m Q → (∀ a → Q a ⊢ Q' a) → CountedTriple k P' m Q'
triple-conseq hP hm hQ .spec h f s hP' hd hv =
  let (a , h' , s' , e , hd' , hv' , hQa , c) = hm .spec h f s (hP hP') hd hv
  in a , h' , s' , e , hd' , hv' , hQ a hQa , c

triple-exists : {P : X → HProp Val} → (∀ x → CountedTriple k (P x) m Q) → CountedTriple k (ex P) m Q
triple-exists H .spec h f s (x , hP) = H x .spec h f s hP

-- フレーム規則。計算は、`F` が所有する断片に触れない。
triple-frame : (F : HProp Val) → CountedTriple k P m Q → CountedTriple k (P ∗ F) m (λ a → Q a ∗ F)
triple-frame {m = m} F hm .spec _ f s (sep {h₁ = h₁} {h₂ = h₂} d₁₂ hP hF) hd hv =
  let (d₁ , d₂) = disjoint-union-left-inv hd
      (a , h₁' , s' , e , hd' , hv' , hQ , c) =
        hm .spec h₁ (h₂ ∪ f) s hP (disjoint-union-right d₁₂ d₁)
          (subst (λ H → Valid H s) (union-assoc h₁ h₂ f) hv)
      (d₁₂' , d₁') = disjoint-union-right-inv hd'
  in a , h₁' ∪ h₂ , s' ,
     cong (λ H → m (mem H s)) (union-assoc h₁ h₂ f) ∙ e ∙
       cong (λ H → ok a (mem H s')) (sym (union-assoc h₁' h₂ f)) ,
     disjoint-union-left d₁' d₂ ,
     subst (λ H → Valid H s') (sym (union-assoc h₁' h₂ f)) hv' ,
     sep d₁₂' hQ hF , c

-- `m` が `P₁` だけを使い、残りの `F` を続きの計算に渡す。
triple-bind-frame : {g : A → M B} → P ⊢ P₁ ∗ F → CountedTriple i P₁ m Q₁ →
  (∀ a → CountedTriple j (Q₁ a ∗ F) (g a) S) → CountedTriple (i + j) P (m >>= g) S
triple-bind-frame {F = F} hP hm hg =
  triple-bind (triple-conseq hP (triple-frame F hm) (λ _ hQ → hQ)) hg

-- 二つの計算を順に動かし、確保しない計算 `g` に結果を渡す。事前条件を二つに分けて、一つずつ渡す。
triple-bind₂ : {g : A → B → M C} → P ⊢ P₁ ∗ P₂ → CountedTriple i P₁ m Q₁ →
  CountedTriple j P₂ m₂ Q₂ → (∀ a b → CountedTriple 0 (Q₁ a ∗ Q₂ b) (g a b) S) →
  CountedTriple (i + j) P (m >>= λ a → m₂ >>= λ b → g a b) S
triple-bind₂ {i = i} hP h₁ h₂ hg =
  triple-bind-frame hP h₁ λ a →
    triple-count (+-zero _)
      (triple-bind-frame sep-comm h₂ λ b → triple-conseq sep-comm (hg a b) (λ _ hQ → hQ))

-- 確保は、新しい領域を一つ作る。
triple-alloc : (w : Val) → CountedTriple 1 emp (M.alloc w) (λ a → a ↦ w)
triple-alloc w .spec _ f s ε _ hv =
  pick s , single (pick s) w , taken s ,
  cong (λ H → ok (pick s) (mem H (taken s))) (insert≡single-union f (pick s) w) ,
  disjoint-single-left (pick-free hv) , taken-valid w hv , pts , count-taken s

-- 解放は、領域を一つ消費して、中身を返す。
triple-free : (a : Addr) (w : Val) → CountedTriple 0 (a ↦ w) (M.free a) (λ r → ⌜ r ≡ w ⌝)
triple-free a w .spec _ f s pts hd hv =
  w , ∅ , released a s ,
  cong (Maybe.rec _ _) (subset-union-left (single a w) f a w (single-same a w)) ∙
    cong (λ H → ok w (mem H (released a s))) (erase-single-union {a = a} {w = w} hd) ,
  disjoint-empty-left f , released-valid a w hd hv , lift refl , count-released a s

-- `C` は、位置 `o` にある値から、領域全体の値を作る。
record Hole (o : Offset) (C : Val → Val) : Type where
  constructor hole
  field
    filled : ∀ w → focusAt o (C w) ≡ just (w , C)

open Hole public

-- 読み込みは、領域を変えない。
triple-load : ∀ {o} (C : Val → Val) → Hole o C → (a : Addr) (w : Val) →
  CountedTriple 0 (a ↦ C w) (M.load (a , o)) (λ r → ⌜ r ≡ w ⌝ ∗ a ↦ C w)
triple-load C hC a w .spec _ f s pts hd hv =
  w , single a (C w) , s ,
  cong (Maybe.rec _ _) (subset-union-left (single a (C w)) f a (C w) (single-same a (C w))) ∙
    cong (Maybe.rec _ _) (hC .filled w) ,
  hd , hv , lift-sep⁻ refl pts , refl

-- その場での書き換えは、領域を保ったまま、位置 `o` にある値だけを取り替え、古い値を返す。
triple-swap : ∀ {o} (C : Val → Val) → Hole o C → (a : Addr) (w w' : Val) →
  CountedTriple 0 (a ↦ C w) (M.swap (a , o) w') (λ r → ⌜ r ≡ w ⌝ ∗ a ↦ C w')
triple-swap C hC a w w' .spec _ f s pts hd hv =
  w , single a (C w') , s ,
  cong (Maybe.rec _ _) (subset-union-left (single a (C w)) f a (C w) (single-same a (C w))) ∙
    cong (Maybe.rec _ _) (hC .filled w) ∙
    cong (λ H → ok w (mem H s)) (insert-single-union a (C w) (C w') f) ,
  disjoint-single-left (disjoint-single-left-inv {a = a} {w = C w} hd) ,
  write-valid a (C w) (C w') hv , lift-sep⁻ refl pts , refl
