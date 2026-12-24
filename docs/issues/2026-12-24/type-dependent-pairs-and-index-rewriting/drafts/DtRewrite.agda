-- 下書き。台帳 3 番、4 番、6 番の証明と、5 番の反例である。
-- `DependentRewrite` の予想の型に、項を付ける
-- (`freeTaggedTyped`、`rewriteIndex`、`unboxTyped`、`naive-rewrite-fails`)。
-- 5 番の反例は、同じフォルダの `DtAdequacy` の `adequateCmd` を使う。
-- 段 4 で、`SankhataTheory/DependentRewrite.agda` に移す。
-- このフォルダに置いたままでは、検査に掛からない。
-- 検査のしかたと、移す先は、一つ上のフォルダの `handover.adoc` に書いてある。
module SankhataTheory.DtRewrite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; just; just-inj)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; prod; inl; inr; own; R-copy)
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; resetTag)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite
open import SankhataTheory.DtAdequacy

private variable
  X Y : Type
  Γ : Ctx
  u : Usage
  a b τ : Ty

-- 足場の型の意味と、意味としての型の和、領域との読み替え。

own→Own : ∀ {x : ⟦ τ ⟧} {w} → R (own τ) x w ⊢ Own ⌜ τ ⌝ .Rep x w
own→Own (own r) = own r

Own→own : ∀ {x : ⟦ τ ⟧} {w} → Own ⌜ τ ⌝ .Rep x w ⊢ R (own τ) x w
Own→own (own r) = own r

sum→⊕ : ∀ {v : ⟦ sum a b ⟧} {w} → R (sum a b) v w ⊢ (⌜ a ⌝ ⊕ ⌜ b ⌝) .Rep v w
sum→⊕ (inl r) = inl r
sum→⊕ (inr r) = inr r

⊕→sum : ∀ {v : ⟦ sum a b ⟧} {w} → (⌜ a ⌝ ⊕ ⌜ b ⌝) .Rep v w ⊢ R (sum a b) v w
⊕→sum (inl r) = inl r
⊕→sum (inr r) = inr r

isInl : X ⊎ Y → Type
isInl (inl _) = Unit
isInl (inr _) = ⊥

inl≢inr : {x : X} {y : Y} → inl x ≡ inr y → ⊥
inl≢inr q = subst isInl q tt

-- 二つの枝が同じ型と値なら、`split` の結果は、その型と値である。
split-const : (v : X ⊎ Y) {T : Typed} → ∀ {w} →
  rep (split v (λ _ _ → T) (λ _ _ → T)) w ⊢ rep T w
split-const (inl _) r = r
split-const (inr _) r = r

-- 捨ててよい変数は、両方に渡してよい。
discard-split : DiscardD Γ u → SplitD Γ u u u
discard-split nil = nil
discard-split (skip d) = skip (discard-split d)
discard-split (copy c d) = both c (discard-split d)
discard-split (ghost d) = ghost (discard-split d)

-- 4. 添字を書き換える規則

rewriteIndex : RewriteIndex
rewriteIndex d k keep =
  post (onFst d) (λ γ → λ { (pair r) → pair (sep-mono (λ z → z) (keep γ) r) }) (λ _ r → r) ,
  λ _ → refl

-- 3. `freeTagged` の型付け

-- タグが `inl` なら、第二成分は、領域を所有する値である。
boxed : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inl n → ∀ {y : MaybeBoxed t .Pure} {w} →
  MaybeBoxed t .Rep y w ⊢ Own ⌜ u64 ⌝ .Rep (content (t , y)) w
boxed {t = inl _} _ (own r) = own r
boxed {t = inr _} q = ⊥.rec (inl≢inr (sym q))

-- タグが `inr` なら、第二成分は、機械整数である。
unboxed : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inr n → ∀ {y : MaybeBoxed t .Pure} {w} →
  MaybeBoxed t .Rep y w ⊢ R u64 (content (t , y)) w
unboxed {t = inl _} q = ⊥.rec (inl≢inr q)
unboxed {t = inr _} _ r = r

freeTaggedTyped : FreeTaggedTyped
freeTaggedTyped =
  letPair {A = λ _ → ⌜ own (sum u64 u64) ⌝} {B = λ _ → MaybeBoxed} {f = λ γ → γ .snd}
    {Q = λ γ → ⌜ u64 ⌝ ∋ content (γ .fst .snd , γ .snd)}
    (left nil) (var (here nil))
    (sub
      (case {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} {s = λ γ → γ .fst .snd}
        (right (left (skip nil)))
        (sub
          (free {A = λ _ → ⌜ sum u64 u64 ⌝} {f = λ γ → γ .fst .snd}
            (sub (var (there tt (here (skip nil)))) (λ _ → own→Own)))
          (λ _ → sum→⊕))
        (free {A = λ _ → ⌜ u64 ⌝} {f = λ γ → content (γ .fst .fst .fst .snd , γ .fst .fst .snd)}
          (sub (var (ghost (there (λ _ → R-copy tt) (here (skip (skip nil))))))
            (λ γ → boxed (γ .snd))))
        (sub (var (ghost (there (λ _ → R-copy tt) (here (skip (skip nil))))))
          (λ γ → unboxed (γ .snd))))
      (λ γ → split-const (γ .fst .snd)))

-- 6. タグを書き換える手続きの型付け

-- どの文脈でも、所有する変数が捨ててよいものだけなら、`unboxInPlace` に型が付く。
unbox : DiscardD Γ u → (m n : ⟪ Γ ⟫ → Word64) →
  HasCmdD Γ u (λ γ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inl (m γ) , n γ)) unboxInPlace
    (λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0)) (λ γ → ⌜ u64 ⌝ ∋ n γ)
unbox D m n =
  post
    (seq {S = λ γ → ⌜ own u64 ⌝ ∋ n γ} (discard-split D)
      (onSnd {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed} {v = λ γ → inl (m γ) , n γ}
        (exchange (lit D)))
      (seq {S = λ γ → ⌜ sum u64 u64 ⌝ ∋ inl (m (γ .fst))} (right (discard-split D))
        (onFst {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ _ → ⌜ u64 ⌝}
          {v = λ γ → inl (m (γ .fst)) , fromℕ 0}
          (exchange (inr {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit (skip D)))))
        (ret
          (free {A = λ _ → ⌜ u64 ⌝} {f = λ γ → γ .fst .snd}
            (sub (var (there (λ _ → R-copy (tt , tt)) (here D))) (λ _ → own→Own))))))
    (λ _ → λ { (pair r) → pair (sep-mono ⊕→sum (λ z → z) r) })
    (λ _ r → r)

unboxTyped : UnboxTyped
unboxTyped = unbox (ghost (ghost nil)) (λ γ → γ .fst .snd) (λ γ → γ .snd)

-- 5. 条件のない規則の反例

-- タグを `inl 0` に書き換える手続き `resetTag` の型付け。借りたときのタグは `inr 0` である。
resetTagD : HasCmdD ◇ [] (λ _ → ⌜ sum u64 u64 ⌝ ∋ inr (fromℕ 0)) resetTag
  (λ _ → ⌜ sum u64 u64 ⌝ ∋ inl (fromℕ 0)) (λ _ → ⌜ sum u64 u64 ⌝ ∋ inr (fromℕ 0))
resetTagD =
  exchange (sub (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit nil)) (λ _ → ⊕→sum))

private
  -- 同じ機械の値が、第二成分に、機械整数と、領域を所有する値の両方を持つことはない。
  clash : ∀ {x x' : ⟦ sum u64 u64 ⟧} {y y' : Word64} {w h₁ h₂} →
    (⌜ sum u64 u64 ⌝ ▸ λ _ → ⌜ u64 ⌝) .Rep (x , y) w h₁ →
    (⌜ sum u64 u64 ⌝ ▸ λ _ → ⌜ own u64 ⌝) .Rep (x' , y') w h₂ → ⊥
  clash (pair (sep _ _ (u64 _))) (pair (sep _ _ ()))

  -- 領域全体を占める場所の表現があれば、その領域の中身が分かる。
  at-cell : ∀ {A : Sem} {x : A .Pure} {p} {P : HProp Val} {h} → (At p (λ w → w) A x ∗ P) h →
    Σ[ w ∈ Val ] (h p ≡ just w) × (Σ[ k ∈ Heap Val ] A .Rep x w k)
  at-cell {p = p} (sep {h₂ = h₂} _ (w , sep {h₂ = k} _ pts r) _) =
    w ,
    subset-union-left (single p w ∪ k) h₂ p w
      (subset-union-left (single p w) k p w (single-same p w)) ,
    k , r

module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-root)

  private
    -- タグが `inr 0` で、第二成分が `0` の対を、一つだけ持つヒープ。
    cell : Val
    cell = pair (inr (int (fromℕ 0))) (int (fromℕ 0))

    here₀ : Addr
    here₀ = pick start

    before : (At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr (fromℕ 0) , fromℕ 0) ∗ emp)
      (single here₀ cell)
    before = sep-emp⁻ {P = At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) _}
      (cell , sep-mono (λ z → z)
        (λ { ε → pair (sep (disjoint-empty-left ∅) (inr (u64 ε)) (u64 ε)) })
        (sep-emp⁻ {P = here₀ ↦ cell} pts))

  private
    -- 同じ事前条件と同じ計算についての二つの三つ組が、返したときの場所の第二成分を、
    -- 一方は機械整数、他方は領域を所有する値と言うことはない。
    -- 二つの三つ組は、変数として受け取る。証明の中身を、型検査器が開かないようにするためである。
    disagree : ∀ {j k} {m : M Val} (y' : Word64) →
      CountedTriple j
        (At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr (fromℕ 0) , fromℕ 0) ∗ emp) m
        (λ r → At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ λ _ → ⌜ u64 ⌝) (inl (fromℕ 0) , fromℕ 0) ∗
          R (sum u64 u64) (inr (fromℕ 0)) r) →
      CountedTriple k
        (At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr (fromℕ 0) , fromℕ 0) ∗ emp) m
        (λ r → At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inl (fromℕ 0) , y') ∗
          R (sum u64 u64) (inr (fromℕ 0)) r) → ⊥
    disagree y' sound naive =
      let hd = disjoint-empty-right (single here₀ cell)
          hv = taken-valid cell start-valid
          (_ , h₁ , _ , e₁ , _ , _ , q₁ , _) = sound .spec _ ∅ (taken start) before hd hv
          (_ , h₂ , _ , e₂ , _ , _ , q₂ , _) = naive .spec _ ∅ (taken start) before hd hv
          same : h₁ ≡ h₂
          same = sym (union-empty h₁) ∙ cong heap (ok-inj-mem (sym e₁ ∙ e₂)) ∙ union-empty h₂
          (w₁ , c₁ , _ , r₁) = at-cell {A = ⌜ sum u64 u64 ⌝ ▸ λ _ → ⌜ u64 ⌝} q₁
          (w₂ , c₂ , k₂ , r₂) = at-cell {A = ⌜ sum u64 u64 ⌝ ▸ MaybeBoxed} q₂
          w≡ : w₁ ≡ w₂
          w≡ = just-inj w₁ w₂ (sym c₁ ∙ cong (λ H → H here₀) same ∙ c₂)
      in clash r₁ (subst (λ w → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Rep (inl (fromℕ 0) , y') w k₂)
           (sym w≡) r₂)

  -- 反例。`MaybeBoxed` のタグを、`resetTag` で `inr 0` から `inl 0` に書き換える。
  -- 書き換えたあとの場所は、どの `y'` についても、対 `(inl 0 , y')` を表さない。
  -- 割り当て器が最初に選ぶアドレスの領域で確かめる。
  resetTag-breaks : ∀ {k} (y' : Word64) →
    ¬ CountedTriple k
      (At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr (fromℕ 0) , fromℕ 0) ∗ emp)
      (runCmd (onFst resetTag) (here₀ , []) [])
      (λ r → At here₀ (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inl (fromℕ 0) , y') ∗
        R (sum u64 u64) (inr (fromℕ 0)) r)
  resetTag-breaks y' =
    disagree y'
      (adequateCmd L
        (onFst {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed}
          {v = λ _ → inr (fromℕ 0) , fromℕ 0} resetTagD)
        tt [] here₀ (λ w → w) hole-root)

  -- 添字を書き換える規則は、残った第二成分についての条件なしでは、健全でない。
  naive-rewrite-fails : ¬ NaiveRewrite L
  naive-rewrite-fails naive =
    let (y' , t) = naive {B = λ _ → MaybeBoxed} {v = λ _ → inr (fromℕ 0) , fromℕ 0} resetTagD
          tt [] here₀ (λ w → w) hole-root
    in resetTag-breaks y' t
