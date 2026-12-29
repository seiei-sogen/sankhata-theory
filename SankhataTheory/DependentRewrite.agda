-- 添字を書き換える手続きの型付けと、例
--
-- 依存する対 `A ▸ B` の第一成分は、第二成分の型を決める添字である。
-- 添字を貸した手続きが、添字を書き換えるときの規則を調べる。
--
-- 残った第二成分の表現が、新しい添字で決まる型の値も表すなら、添字を書き換える手続きに型が付く
-- (`rewriteIndex`)。機械の命令も、確保も増えない。
--
-- 足場の型が付かない項 `freeTagged` に、型が付く (`freeTaggedTyped`)。
--
-- ほかに、まだ証明を付けていない予想の型を置く (`UnboxTyped`、`NaiveRewrite`、`NaiveRewriteInside`、`KeepsSuffices`、`KeepsNeeded`)。
module SankhataTheory.DependentRewrite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ)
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
open import SankhataTheory.Rep using (R; u64; inl; inr; own; R-copy; R-precise)
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At)
open import SankhataTheory.DependentTyping

private variable
  A : Sem
  Γ : Ctx
  u : Usage

-- 添字を書き換える手続きの規則。
-- 添字を貸した手続き `c` が、添字を、型 `P₁ γ .ty` の値 `P₁ γ .val` に書き換えるとする。
-- 残った第二成分の表現が、新しい添字で決まる型 `B₁ γ (P₁ γ .val)` の値 `k γ` も表すなら、
-- `onFst c` は、対 `A γ ▸ B γ` のある場所を、対 `P₁ γ .ty ▸ B₁ γ` のある場所に書き換える手続きとして、型が付く。
-- 返したときの場所の型は、型付けに書いてある。条件は、場所に実際にある値についてだけ要る。
-- 確保の回数は、`c` の確保の回数である。
RewriteIndex : Type₁
RewriteIndex = ∀ {Γ u c} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
  {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
  {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem}
  (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) (k : (γ : ⟪ Γ ⟫) → B₁ γ (P₁ γ .val) .Pure) →
  (∀ γ {w} → B γ (v γ .fst) .Rep (v γ .snd) w ⊢ B₁ γ (P₁ γ .val) .Rep (k γ) w) →
  Σ[ d' ∈ HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onFst c)
      (λ γ → (P₁ γ .ty ▸ B₁ γ) ∋ (P₁ γ .val , k γ)) Q ]
    (∀ γ → allocsCmdD d' γ ≡ allocsCmdD d γ)

-- `RewriteIndex` の証明。
-- 規則 `onFst` は、第二成分を古い添字の型のまま残す。それを、`post` で、新しい添字の型の値に読み替える。
rewriteIndex : RewriteIndex
rewriteIndex d k keep =
  post (onFst d) (λ γ → λ { (pair r) → pair (sep-mono (λ z → z) (keep γ) r) }) (λ _ r → r) ,
  λ _ → refl

-- 足場の型が付かない項 `freeTagged` に、型が付く。計算する純粋な関数は、`content` である。
FreeTaggedTyped : Type₁
FreeTaggedTyped =
  HasTypeD (◇ ▹ (λ _ → ⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed)) (true ∷ []) freeTagged
    (λ γ → ⌜ u64 ⌝ ∋ content (γ .snd))

private
  isInl : {X Y : Type} → X ⊎ Y → Type
  isInl (inl _) = Unit
  isInl (inr _) = ⊥

  -- タグが `inl` なら、第二成分は、領域を所有する値である。
  boxed : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inl n → ∀ {y : MaybeBoxed t .Pure} {w} →
    MaybeBoxed t .Rep y w ⊢ Own ⌜ u64 ⌝ .Rep (content (t , y)) w
  boxed {t = inl _} _ r = own→Own r
  boxed {t = inr _} q = ⊥.rec (subst isInl (sym q) tt)

  -- タグが `inr` なら、第二成分は、機械整数である。
  unboxed : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inr n → ∀ {y : MaybeBoxed t .Pure} {w} →
    MaybeBoxed t .Rep y w ⊢ R u64 (content (t , y)) w
  unboxed {t = inl _} q = ⊥.rec (subst isInl q tt)
  unboxed {t = inr _} _ r = r

-- `FreeTaggedTyped` の証明。
-- 枝の文脈には、タグがその枝の形に等しいという等式が入る。第二成分の型は、その等式で決まる。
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

-- タグが `inl` の対は、第二成分に領域を持つ。
-- その領域を取り出して `0` を置き、タグを `inr 0` に書き換え、取り出した領域を解放して、中身を返す。
unboxInPlace : Cmd
unboxInPlace =
  seq (onSnd (exchange (lit (fromℕ 0))))
    (seq (onFst (exchange (inr (lit (fromℕ 0))))) (ret (free (var 1))))

-- `unboxInPlace` に、型が付く。
-- 文脈にあるのは、証明の層だけの変数が二つで、タグの中身 `m` と、領域の中身 `n` である。
-- 借りたときの場所の値は `(inl m , n)`、返したときの場所の値は `(inr 0 , 0)` で、結果は `n` である。
-- 場所の型は、どちらも `⌜ sum u64 u64 ⌝ ▸ MaybeBoxed` である。
UnboxTyped : Type₁
UnboxTyped =
  HasCmdD (◇ ▹ᵍ (λ _ → Word64) ▹ᵍ (λ _ → Word64)) []
    (λ γ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inl (γ .fst .snd) , γ .snd)) unboxInPlace
    (λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0))
    (λ γ → ⌜ u64 ⌝ ∋ γ .snd)

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-root)

  -- `RewriteIndex` から、残った第二成分についての条件を落とした主張。
  -- つまり、添字を貸した手続きが、添字を同じ型の値 `x₁ γ` に書き換えて終わると、
  -- 場所は、いつでも、新しい添字と、新しい添字で決まる型の何かの値 `y'` との対を表す。
  NaiveRewrite : Type₁
  NaiveRewrite = ∀ {Γ u c o} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {x₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {Q : ⟪ Γ ⟫ → Typed}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c (λ γ → A γ ∋ x₁ γ) Q) (γ : ⟪ Γ ⟫) (ρ : List Val)
    (p : Addr) (C : Val → Val) → Hole o C →
    Σ[ y' ∈ B γ (x₁ γ) .Pure ]
      CountedTriple (allocsCmdD d γ) (At p C (A γ ▸ B γ) (v γ) ∗ REnvD Γ u γ ρ)
        (runCmd (onFst c) (p , o) ρ)
        (λ r → At p C (A γ ▸ B γ) (x₁ γ , y') ∗ rep (Q γ) r)

  -- `NaiveRewrite` は、値 `y'` を、機械を動かす前に選ばせる。
  -- 次は、`y'` を、結果と、残る断片を見てから選んでよい形に弱めたものである。
  -- 計算がエラーなく停止することと、場所が、新しい添字と、新しい添字で決まる型の何かの値との対を表すことを言う。
  NaiveRewriteInside : Type₁
  NaiveRewriteInside = ∀ {Γ u c o} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {x₁ : (γ : ⟪ Γ ⟫) → A γ .Pure} {Q : ⟪ Γ ⟫ → Typed}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c (λ γ → A γ ∋ x₁ γ) Q) (γ : ⟪ Γ ⟫) (ρ : List Val)
    (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ) (At p C (A γ ▸ B γ) (v γ) ∗ REnvD Γ u γ ρ)
      (runCmd (onFst c) (p , o) ρ)
      (λ r → ex λ y' → At p C (A γ ▸ B γ) (x₁ γ , y') ∗ rep (Q γ) r)

  -- 残った第二成分についての、ちょうどの条件

  -- 組 `P` を表す機械の値と断片は、どれも、型 `B` の何かの値も表す。
  -- 断片は、割り当て器のある状態に合うヒープの一部だけを考える。三つ組が言うのも、そういう断片についてだけである。
  Keeps : Typed → Sem → Type
  Keeps P B = ∀ {w h g s} → rep P w h → Disjoint h g → Valid (h ∪ g) s →
    Σ[ y ∈ B .Pure ] B .Rep y w h

  -- 条件は、十分である。
  -- 添字を貸した手続きが、添字を、型 `P₁ γ .ty` の値 `P₁ γ .val` に書き換えて終わるとする。
  -- 残った第二成分について、`Keeps` が成り立つなら、場所は、新しい添字と、
  -- 新しい添字で決まる型の何かの値 `y₁` との対を表す。`y₁` は、結果と、残る断片を見てから選んでよい。
  -- `RewriteIndex` と同じく、新しい添字の型と、新しい型の族 `B₁ γ` は、もとと違ってよい。
  KeepsSuffices : Type₁
  KeepsSuffices = ∀ {Γ u c o} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
    {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) (γ : ⟪ Γ ⟫) →
    Keeps (B γ (v γ .fst) ∋ v γ .snd) (B₁ γ (P₁ γ .val)) →
    (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (allocsCmdD d γ) (At p C (A γ ▸ B γ) (v γ) ∗ REnvD Γ u γ ρ)
      (runCmd (onFst c) (p , o) ρ)
      (λ r → ex λ y₁ → At p C (P₁ γ .ty ▸ B₁ γ) (P₁ γ .val , y₁) ∗ rep (Q γ) r)

  -- 条件は、必要である。
  -- 添字を `v .fst` から `x₁` に書き換える、型の付いたどの手続きについても、
  -- 終わったときの場所が、`x₁` と、`B x₁` の何かの値との対を表すとする。
  -- 添字の型 `A` が `Precise` で `Represented` なら、残った第二成分について、`Keeps` が成り立つ。
  KeepsNeeded : Type₁
  KeepsNeeded = ∀ {A} {B : A .Pure → Sem} → Precise A → Represented L A →
    ∀ {v : (A ▸ B) .Pure} {x₁ : A .Pure} →
    (∀ {Γ u c o} {Q : ⟪ Γ ⟫ → Typed} (d : HasCmdD Γ u (λ _ → A ∋ v .fst) c (λ _ → A ∋ x₁) Q)
      (γ : ⟪ Γ ⟫) (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
      CountedTriple (allocsCmdD d γ) (At p C (A ▸ B) v ∗ REnvD Γ u γ ρ)
        (runCmd (onFst c) (p , o) ρ)
        (λ r → ex λ y₁ → At p C (A ▸ B) (x₁ , y₁) ∗ rep (Q γ) r)) →
    Keeps (B (v .fst) ∋ v .snd) (B x₁)
