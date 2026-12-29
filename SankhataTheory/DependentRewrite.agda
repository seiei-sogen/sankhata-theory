-- 添字を書き換える手続きの型付けと、例
--
-- 依存する対 `A ▸ B` の第一成分は、第二成分の型を決める添字である。
-- 添字を貸した手続きが、添字を書き換えるときの規則を調べる。
--
-- 残った第二成分の表現が、新しい添字で決まる型の、前もって選んだ値も表すなら、
-- 添字を書き換える手続きに型が付く (`rewriteIndexTyped`)。機械の命令も、確保も増えない。
-- 値を前もって選べなくても、残った第二成分の表現が、どれも、その型の何かの値も表すなら、
-- 返したときの第二成分の型を、値を忘れた型 `Some` にして、型が付く (`rewriteIndexSomeTyped`)。
--
-- 型付けではなく、手続きを機械で動かした結果だけを言うなら、新しい添字で決まる型の値は、
-- 機械が止まったあとに選んでよい。このときの条件は、`Keeps` で足りる (`keepsSuffices`)。
-- `Keeps` は、残った第二成分を表す機械の値と断片が、どれも、新しい添字で決まる型の何かの値も
-- 表すことである。
-- 断片は、割り当て器のどれかの状態に合うヒープの、一部になりうるものだけを考える。
-- 添字の型も、第二成分の型の族も変えず、文脈にも依らない書き換えについては、逆も言える。
-- 添字の型が `Precise` で `Represented` なら、型の付いたどの手続きでも場所が新しい対を表すのは、
-- `Keeps` が成り立つときだけである (`keepsNeeded`)。
-- 条件を落とした文は、割り当て器が何であっても、偽である
-- (`naive-rewrite-inside-fails`、`naive-rewrite-fails`)。
-- 反例は、タグで決まる値 `MaybeBoxed` のタグを、`inr` から `inl` に書き換える場合である。
-- 計算はエラーなく停止するが、残る機械整数は、領域を指さない。
-- 終わったときの場所は、この対の型のどの値も表さない (`MaybeBoxed-misread`)。
--
-- 例は三つある。
-- 足場の型が付かない項 `freeTagged` に、型が付く (`freeTaggedTyped`)。
-- タグを持つ対をその場で書き換える手続き `unboxInPlace` にも、型が付く (`unboxTyped`)。
-- この手続きは、先に第二成分を取り替え、それからタグを書き換える。
-- 途中では、場所の型が、タグによらない対になっている。タグの書き換えには、`rewriteIndexTyped` を使う。
-- `unboxInPlace` を使えるのは、タグが `inl` だと分かっている場所だけである。
-- 三つ目の `takeContent` は、タグが分からない場所でも使える (`takeContentTyped`)。
-- 古いタグを取り出し、それで分けて、古い第二成分を解放するかどうかを決める。
module SankhataTheory.DependentRewrite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; just)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; inl; inr; R-copy; R-precise)
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow
  using (At; cancel; at-precise; open-pair; resetTag; resetTag-typed; rewrite-index)
open import SankhataTheory.DependentTyping

private variable
  A : Sem
  Γ : Ctx
  u : Usage

-- 添字を書き換える手続きの規則。
-- 添字を貸した手続き `c` が、添字を、型 `P₁ γ .ty` の値 `P₁ γ .val` に書き換えるとする。
-- 残った第二成分の表現が、新しい添字で決まる型 `B₁ γ (P₁ γ .val)` の値 `k γ` も表すなら、
-- `onFst c` は、対 `A γ ▸ B γ` のある場所を、対 `P₁ γ .ty ▸ B₁ γ` のある場所に書き換える手続きとして、型が付く。
-- 返したときの場所の型は、型付けに書いてある。確保の回数は、`c` の確保の回数である。
-- 条件は、型付けに書いた純粋な値 `v γ .snd` についてだけ要る。
-- それを表す機械の値と断片は、すべて考える。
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
-- 規則 `onFst` は、第二成分を、もとの添字で決まる型のまま残す。
-- それを、`post` で、新しい添字で決まる型の値に読み替える。
-- `DependentBorrow` の `rewrite-index` は、足場の型の付いた手続きを、機械で動かした結果についての定理で、
-- これとは別のものである。
rewriteIndexTyped : RewriteIndex
rewriteIndexTyped d k keep =
  post (onFst d) (λ γ → λ { (pair r) → pair (sep-mono (λ z → z) (keep γ) r) }) (λ _ r → r) ,
  λ _ → refl

-- 新しい値を前もって書けないときの形。返したときの第二成分の型を、値を忘れた型 `Some` にする。
-- 条件は、残った第二成分を表す機械の値と断片が、どれも、新しい添字で決まる型の何かの値も表すことである。
-- 割り当て器は、条件に出てこない。`Some` の純粋な値は `tt` だけなので、何の値だったかは、型付けに残らない。
rewriteIndexSomeTyped : ∀ {Γ u c} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
  {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
  {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem} (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) →
  (∀ γ {w} → B γ (v γ .fst) .Rep (v γ .snd) w ⊢ ex λ y → B₁ γ (P₁ γ .val) .Rep y w) →
  Σ[ d' ∈ HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onFst c)
      (λ γ → (P₁ γ .ty ▸ λ x → Some (B₁ γ x)) ∋ (P₁ γ .val , tt)) Q ]
    (∀ γ → allocsCmdD d' γ ≡ allocsCmdD d γ)
rewriteIndexSomeTyped {B₁ = B₁} d keep =
  rewriteIndexTyped {B₁ = λ γ x → Some (B₁ γ x)} d (λ _ → tt) keep

-- 足場の型が付かない項 `freeTagged` に、型が付く。型付けに書く純粋な値は、対の中身 `content` である。
FreeTaggedTyped : Type₁
FreeTaggedTyped =
  HasTypeD (◇ ▹ (λ _ → ⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed)) (true ∷ []) freeTagged
    (λ γ → ⌜ u64 ⌝ ∋ content (γ .snd))

-- タグが `inl` なら、第二成分は、領域を所有する値である。
MaybeBoxed→Own : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inl n → ∀ {y : MaybeBoxed t .Pure} {w} →
  MaybeBoxed t .Rep y w ⊢ Own ⌜ u64 ⌝ .Rep (content (t , y)) w
MaybeBoxed→Own {t = inl _} _ r = own→Own r
MaybeBoxed→Own {t = inr _} q = ⊥.rec (inl≢inr (sym q))

-- タグが `inr` なら、第二成分は、機械整数である。
MaybeBoxed→u64 : ∀ {t : ⟦ sum u64 u64 ⟧} {n} → t ≡ inr n → ∀ {y : MaybeBoxed t .Pure} {w} →
  MaybeBoxed t .Rep y w ⊢ R u64 (content (t , y)) w
MaybeBoxed→u64 {t = inl _} q = ⊥.rec (inl≢inr q)
MaybeBoxed→u64 {t = inr _} _ r = r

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
            (λ γ → MaybeBoxed→Own (γ .snd))))
        (sub (var (ghost (there (λ _ → R-copy tt) (here (skip (skip nil))))))
          (λ γ → MaybeBoxed→u64 (γ .snd))))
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

private
  -- 第二成分に機械整数 `0` を置いたあとで、タグを `inr 0` に書き換える。古いタグ `t γ` が返る。
  -- 残った `0` は、新しいタグで決まる型の値でもあるので、`rewriteIndexTyped` が当たる。
  retagTyped : DiscardD Γ u → (t : ⟪ Γ ⟫ → ⟦ sum u64 u64 ⟧) →
    HasCmdD Γ u (λ γ → (⌜ sum u64 u64 ⌝ ▸ λ _ → ⌜ u64 ⌝) ∋ (t γ , fromℕ 0))
      (onFst (exchange (inr (lit (fromℕ 0)))))
      (λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0))
      (λ γ → ⌜ sum u64 u64 ⌝ ∋ t γ)
  retagTyped D t =
    rewriteIndexTyped {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ _ → ⌜ u64 ⌝} {v = λ γ → t γ , fromℕ 0}
      {B₁ = λ _ → MaybeBoxed}
      (exchange (sub (inr {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit D)) (λ _ → ⊕→sum)))
      (λ _ → fromℕ 0) (λ _ r → r) .fst

-- どの文脈でも、所有する変数が、捨ててよいものだけなら、`unboxInPlace` に型が付く。
unboxTypedIn : DiscardD Γ u → (m n : ⟪ Γ ⟫ → Word64) →
  HasCmdD Γ u (λ γ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inl (m γ) , n γ)) unboxInPlace
    (λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0)) (λ γ → ⌜ u64 ⌝ ∋ n γ)
unboxTypedIn D m n =
  seq {S = λ γ → ⌜ own u64 ⌝ ∋ n γ} (discard-split D)
    (onSnd {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed} {v = λ γ → inl (m γ) , n γ}
      (exchange (lit D)))
    (seq {S = λ γ → ⌜ sum u64 u64 ⌝ ∋ inl (m (γ .fst))} (right (discard-split D))
      (retagTyped (skip D) λ γ → inl (m (γ .fst)))
      (ret
        (free {A = λ _ → ⌜ u64 ⌝} {f = λ γ → γ .fst .snd}
          (sub (var (there (λ _ → R-copy (tt , tt)) (here D))) (λ _ → own→Own)))))

-- `unboxTypedIn` の、文脈の変数が、証明の層だけのもの二つの場合である。
unboxTyped : UnboxTyped
unboxTyped = unboxTypedIn (ghost (ghost nil)) (λ γ → γ .fst .snd) (λ γ → γ .snd)

-- 組 `P` の値 `P .val` だけを表す型。純粋な値は一つだけである。
-- 手続きの結果は、変数になると、純粋な値が何だったかを忘れる。結果にこの型を付けておけば、忘れない。
Exactly : Typed → Sem
Exactly P .Pure = Unit
Exactly P .Rep _ = rep P

-- 第二成分に `0` を、タグに `inr 0` を置き、取り出した古いタグで分ける。
-- 古いタグが `inl` なら、取り出した第二成分の領域を解放して中身を返し、`inr` なら、第二成分をそのまま返す。
takeContent : Cmd
takeContent =
  seq (onSnd (exchange (lit (fromℕ 0))))
    (seq (onFst (exchange (inr (lit (fromℕ 0)))))
      (ret (case (var 0) (free (var 2)) (var 2))))

-- `takeContent` に、型が付く。
-- 借りたときの場所の値は、型 `⌜ sum u64 u64 ⌝ ▸ MaybeBoxed` の、どの値 `v γ` でもよい。
-- 返したときの場所の値は `(inr 0 , 0)` で、結果は `content (v γ)` である。
takeContentTyped : DiscardD Γ u → (v : ⟪ Γ ⟫ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure) →
  HasCmdD Γ u (λ γ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ v γ) takeContent
    (λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0))
    (λ γ → ⌜ u64 ⌝ ∋ content (v γ))
takeContentTyped D v =
  seq (discard-split D)
    (onSnd {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed} {v = v} (exchange (lit D)))
    (seq {P₁ = λ _ → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 0) , fromℕ 0)}
      {S = λ γ → Exactly (⌜ sum u64 u64 ⌝ ∋ v (γ .fst) .fst) ∋ tt}
      {Q = λ γ → ⌜ u64 ⌝ ∋ content (v (γ .fst .fst) .fst , γ .fst .snd)} (right (discard-split D))
      (post (retagTyped (skip D) λ γ → v (γ .fst) .fst) (λ _ r → r) (λ _ r → r))
      (ret
        (sub
          (case {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} {s = λ γ → v (γ .fst .fst) .fst}
            (left (right (discard-split D))) (sub (var (here (skip D))) (λ _ → sum→⊕))
            (free {A = λ _ → ⌜ u64 ⌝}
              {f = λ γ → content (v (γ .fst .fst .fst .fst) .fst , γ .fst .fst .fst .snd)}
              (sub (var (ghost (there (λ _ → R-copy tt) (there tt (here D)))))
                (λ γ → MaybeBoxed→Own (γ .snd))))
            (sub (var (ghost (there (λ _ → R-copy tt) (there tt (here D)))))
              (λ γ → MaybeBoxed→u64 (γ .snd))))
          (λ γ → split-const (v (γ .fst .fst) .fst)))))

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-root)

  -- `RewriteIndex` から、残った第二成分についての条件を落とし、
  -- 添字の型も、第二成分の型の族も変えない書き換えに限って、機械の計算についての文にした主張。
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

  -- 機械の計算についての、残った第二成分の条件

  -- 組 `P` を表す機械の値と断片は、どれも、型 `B` の何かの値も表す。
  -- 断片は、割り当て器のどれかの状態に合うヒープの、一部になりうるものだけを考える。
  -- 三つ組が言うのも、そういう断片についてだけである。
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
  -- `Precise` のうち、証明が使うのは、断片が一つに決まることだけである。
  KeepsNeeded : Type₁
  KeepsNeeded = ∀ {A} {B : A .Pure → Sem} → Precise A → Represented L A →
    ∀ {v : (A ▸ B) .Pure} {x₁ : A .Pure} →
    (∀ {Γ u c o} {Q : ⟪ Γ ⟫ → Typed} (d : HasCmdD Γ u (λ _ → A ∋ v .fst) c (λ _ → A ∋ x₁) Q)
      (γ : ⟪ Γ ⟫) (ρ : List Val) (p : Addr) (C : Val → Val) → Hole o C →
      CountedTriple (allocsCmdD d γ) (At p C (A ▸ B) v ∗ REnvD Γ u γ ρ)
        (runCmd (onFst c) (p , o) ρ)
        (λ r → ex λ y₁ → At p C (A ▸ B) (x₁ , y₁) ∗ rep (Q γ) r)) →
    Keeps (B (v .fst) ∋ v .snd) (B x₁)

  private
    -- 事後条件を読み替える規則。
    -- 読み替えるときに、終わりの断片がフレームと交わらず、割り当て器の状態に合うことを使ってよい。
    triple-reread : {X : Type} {k : ℕ} {P : HProp Val} {m : M X} {Q Q' : X → HProp Val} →
      CountedTriple k P m Q →
      (∀ a {h f s} → Q a h → Disjoint h f → Valid (h ∪ f) s → Q' a h) → CountedTriple k P m Q'
    triple-reread H K .spec h f s hP d hv =
      let (a , h' , s' , e , d' , hv' , q , c) = H .spec h f s hP d hv
      in a , h' , s' , e , d' , hv' , K a q d' hv' , c

    -- 分離した断片の一方に、条件 `Keeps` を当てる。もう一方は、フレームと合わせて、残りのヒープになる。
    keeps-sep : ∀ {P B w E h f s} → Keeps P B → (rep P w ∗ E) h → Disjoint h f → Valid (h ∪ f) s →
      Σ[ y ∈ B .Pure ] (B .Rep y w ∗ E) h
    keeps-sep {f = f} {s = s} keep (sep {h₁ = h₁} {h₂ = h₂} d r t) dhf hv =
      let (y , r') = keep r (disjoint-union-right d (disjoint-union-left-inv dhf .fst))
            (subst (λ h → Valid h s) (union-assoc h₁ h₂ f) hv)
      in y , sep d r' t

    -- 場所と隣の断片から、対の第二成分の断片を前に出す。後ろの三つは、順を変えない。
    front : ∀ {P Q S T : HProp Val} → (P ∗ (Q ∗ S)) ∗ T ⊢ S ∗ ((P ∗ Q) ∗ T)
    front r = sep-assoc (sep-mono sep-comm (λ z → z) (sep-mono sep-assoc⁻ (λ z → z) r))

    back : ∀ {P Q S T : HProp Val} → S ∗ ((P ∗ Q) ∗ T) ⊢ (P ∗ (Q ∗ S)) ∗ T
    back r = sep-mono (λ r → sep-assoc (sep-comm r)) (λ z → z) (sep-assoc⁻ r)

  -- `KeepsSuffices` の証明。
  -- 規則 `onFst` は、第二成分を、もとの添字で決まる型のまま残す。それを、条件 `Keeps` で読み替える。
  keepsSuffices : KeepsSuffices
  keepsSuffices {A = A} {B = B} {v = v} {P₁ = P₁} {Q = Q} {B₁ = B₁} d γ keep ρ p C hC =
    triple-reread (adequateCmd L (onFst {A = A} {B = B} {v = v} d) γ ρ p C hC)
      λ { _ (sep d₁ (_ , sep d₂ pts (pair r)) t) dhf hv →
        let (y , r') = keeps-sep {P = B γ (v γ .fst) ∋ v γ .snd} {B = B₁ γ (P₁ γ .val)} keep
              (front (sep d₁ (sep d₂ pts r) t)) dhf hv
        in y , sep-mono (λ r → _ , sep-mono (λ z → z) pair r) (λ z → z) (back r') }

  private
    -- 連言の規則。機械の計算は決定的なので、二つの仕様は、同じ結果と、同じ終わりの断片について言う。
    triple-and : {X : Type} {k k' : ℕ} {P : HProp Val} {m : M X} {Q Q' : X → HProp Val} →
      CountedTriple k P m Q → CountedTriple k' P m Q' → CountedTriple k P m (λ a h → Q a h × Q' a h)
    triple-and {Q' = Q'} H H' .spec h f s hP d hv =
      let (a , h₁ , s₁ , e₁ , d₁ , hv₁ , q , c) = H .spec h f s hP d hv
          (_ , _ , _ , e₂ , d₂ , _ , q' , _) = H' .spec h f s hP d hv
          e = sym e₂ ∙ e₁
      in a , h₁ , s₁ , e₁ , d₁ , hv₁ ,
         (q , subst2 Q' (ok-inj-val e) (union-cancel-right d₂ d₁ (cong heap (ok-inj-mem e))) q') , c

    -- 仕様を、事前条件とフレーム `F` に分かれたヒープの全体で使う。
    run-on : {X : Type} {k : ℕ} {P F : HProp Val} {m : M X} {Q : X → HProp Val} → ∀ {h s} →
      CountedTriple k P m Q → (P ∗ F) h → Valid h s → Σ[ a ∈ X ] Σ[ h' ∈ Heap Val ] Q a h'
    run-on H (sep d hP _) hv =
      let (a , h' , _ , _ , _ , _ , q , _) = H .spec _ _ _ hP d hv in a , h' , q

    -- 機械の値が `w` で、断片が `k` であることだけを言う型。
    Only : Val → Heap Val → Sem
    Only w k .Pure = Unit
    Only w k .Rep _ w' h = (w' ≡ w) × (h ≡ k)

    only : (P : Val → HProp Val) → ∀ {w k w'} → P w k → Only w k .Rep tt w' ⊢ P w'
    only P r (e , e') = subst2 P (sym e) (sym e') r

    -- 場所の対も、値と断片を固定した型から、もとの型に読み替えられる。
    only-pair : {B : A .Pure → Sem} → ∀ {x y w₁ w₂ h₁ h₂ p} → A .Rep x w₁ h₁ → B x .Rep y w₂ h₂ →
      At p (λ w → w) (Only w₁ h₁ ▸ λ _ → Only w₂ h₂) _ ⊢ At p (λ w → w) (A ▸ B) (x , y)
    only-pair {A = A} {B = B} {x} {y} r₁ r₂ (_ , sep d pts (pair r)) =
      _ , sep d pts (pair (sep-mono (only (A .Rep x) r₁) (only (B x .Rep y) r₂) r))

    -- 変数の値を場所に書き込み、もとの値を返す手続き `exchange (var 0)` を、第一成分に当てる。
    -- 値と断片を固定した型を付けると、終わったときの断片が、もとの断片の並べ替えだと分かる。
    exactly : ∀ {w₁ w₂ w₃ h₁ h₂ h₃ p} →
      CountedTriple 0
        (At p (λ w → w) (Only w₁ h₁ ▸ λ _ → Only w₂ h₂) _ ∗ (Only w₃ h₃ .Rep tt w₃ ∗ emp))
        (runCmd (onFst (exchange (var 0))) (p , []) (w₃ ∷ []))
        (λ r → At p (λ w → w) (Only w₃ h₃ ▸ λ _ → Only w₂ h₂) _ ∗ Only w₁ h₁ .Rep tt r)
    exactly {w₁} {w₂} {w₃} {h₁} {h₂} {h₃} {p} =
      adequateCmd L (onFst {A = λ _ → Only w₁ h₁} {B = λ _ _ → Only w₂ h₂} {v = λ _ → tt , tt}
        (exchange {Q = λ _ → Only w₃ h₃ ∋ tt} (var (here nil))))
        (tt , tt) (w₃ ∷ []) p (λ w → w) hole-root

    -- 置いた順に並ぶ四つの断片を、場所と変数の表現とフレームに並べ替える。
    arrange : {P₁ P₂ : Val → HProp Val} {P₃ F : HProp Val} → ∀ {p w₁ w₂} →
      p ↦ pair w₁ w₂ ∗ (P₃ ∗ (P₁ w₁ ∗ (P₂ w₂ ∗ F))) ⊢
        (ex (λ w → p ↦ w ∗ Pair P₁ P₂ w) ∗ (P₃ ∗ emp)) ∗ F
    arrange r = sep-mono (sep-mono (λ r → _ , sep-mono (λ z → z) pair r) (λ z → z)) (λ z → z)
      (sep-mono sep-assoc⁻ (λ z → z) (sep-assoc⁻ (sep-mono (λ z → z)
        (λ r → sep-mono (λ r → sep-mono (λ z → z) sep-emp⁻ (sep-comm r)) (λ z → z)
          (sep-assoc⁻ (sep-mono (λ z → z) sep-assoc⁻ r))) r)))

    -- 終わったときの断片の、二つの読み方を比べる。
    -- 新しい添字 `x₁` と古い添字 `x` の断片は、`A` が精密なので、どちらの読み方でも同じである。
    -- だから、残りの断片と機械の値も同じで、それは `B x₁` の値 `y₁` を表す。
    remains : {B : A .Pure → Sem} → Precise A → ∀ {x x₁ y₁ w₁ w₂ w₃ h₁ h₂ h₃ h r p} →
      A .Rep x w₁ h₁ → A .Rep x₁ w₃ h₃ →
      (At p (λ w → w) (Only w₃ h₃ ▸ λ _ → Only w₂ h₂) _ ∗ Only w₁ h₁ .Rep tt r) h →
      (At p (λ w → w) (A ▸ B) (x₁ , y₁) ∗ A .Rep x r) h → B x₁ .Rep y₁ w₂ h₂
    remains {A = A} {B = B} pA {x} {x₁} {y₁} {p = p} r₁ r₃ (sep d (_ , sep {h₂ = k} d' pts
        (pair {w₁ = u₃} {w₂ = u₂} (sep {h₁ = k₃} {h₂ = k₂} d″ o₃ o₂))) o₁) t =
      let (c₃ , c₂) = disjoint-union-right-inv {f₁ = k₃} d'
          -- 古い添字の断片を取り除く。
          t₁ = cancel {P = A .Rep x _} {Q = At p (λ w → w) (A ▸ B) (x₁ , y₁)}
            (λ r r' s s' → pA r r' s s' .snd) (only (A .Rep x) r₁ o₁)
            (disjoint-sym d) (sep-comm t) (union-comm d)
          -- 対の領域と、新しい添字の断片を取り除く。
          t₂ = cancel {Q = B x₁ .Rep y₁ u₂} (at-precise {A = A} pA)
            (u₃ , sep c₃ pts (only (A .Rep x₁) r₃ o₃)) (disjoint-union-left c₂ d″)
            (open-pair {A = A} {B = B}
              (subset-union-left (single p (pair u₃ u₂)) k p _ (single-same p _)) t₁)
            (sym (union-assoc (single p (pair u₃ u₂)) k₃ k₂))
      in subst2 (B x₁ .Rep y₁) (o₂ .fst) (o₂ .snd) t₂

  -- `KeepsNeeded` の証明。
  -- 残った第二成分の隣に、古い添字と新しい添字の表現と、対の領域を置く。
  -- そこで `exchange (var 0)` を動かし、終わったときの断片を、`exactly` と、仮定した仕様とで読む。
  keepsNeeded : KeepsNeeded
  keepsNeeded {A = A} {B = B} pA rA {v = x , y} {x₁ = x₁} H {w = w₂} {h = h₂} {g = g} r₂ d hv =
    let (w₁ , h₁ , _ , r₁ , d₁ , hv₁) = place L rA x hv
        (w₃ , h₃ , s₃ , r₃ , d₃ , hv₃) = place L rA x₁ hv₁
        (_ , _ , q , y₁ , q') = run-on {F = λ _ → Unit}
          (triple-and exactly
            (triple-conseq (sep-mono (only-pair {A = A} {B = B} r₁ r₂) (λ z → z))
              (H (exchange (sub (var (here nil)) λ _ → only (A .Rep x₁) r₃))
                (tt , tt) (w₃ ∷ []) (pick s₃) (λ w → w) hole-root)
              λ _ z → z))
          (arrange {P₁ = Only w₁ h₁ .Rep tt} {P₂ = Only w₂ h₂ .Rep tt} {P₃ = Only w₃ h₃ .Rep tt w₃}
            (sep (disjoint-single-left (pick-free hv₃)) pts
              (sep d₃ (refl , refl) (sep d₁ (refl , refl) (sep d (refl , refl) tt)))))
          (taken-valid (pair w₁ w₂) hv₃)
    in y₁ , remains {B = B} pA r₁ r₃ q q'

  -- 条件が成り立たない例。`MaybeBoxed` のタグを、手続き `resetTag` で `inr n` から `inl 0` に書き換える。
  -- 計算は、エラーなく停止し、古いタグを返す。
  -- 終わったときの断片は、新しいタグ `inl 0` と、もとの機械整数 `m` が入った、領域一つである。
  -- 新しいタグの型 `own u64` は、機械整数ではなく、領域へのポインタを求める。
  -- だから、この断片は、対の型 `⌜ sum u64 u64 ⌝ ▸ MaybeBoxed` の、どの純粋な値も表さない。
  MaybeBoxed-misread : ∀ {n m} (p : Addr) →
    CountedTriple 0 (At p (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr n , m))
      (runCmd (onFst resetTag) (p , []) [])
      (λ r h → (r ≡ inr (int n)) × (p ↦ pair (inl (int (fromℕ 0))) (int m)) h ×
        (∀ v → ¬ At p (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) v h))
  MaybeBoxed-misread {n} {m} p =
    triple-conseq sep-emp⁻
      (rewrite-index L {B = λ _ → ⌜ u64 ⌝} resetTag-typed (inr n) tt [] (λ r → r)
        p (λ w → w) hole-root)
      λ { _ (sep d (_ , sep d' pts (pair (sep _ (inl (u64 ε)) (u64 ε)))) (inr (u64 ε))) →
        let cell = sep-emp {P = now} (sep d (sep-emp {P = now} (sep d' pts ε)) ε) in
        refl , cell , unread (at-cell cell) }
    where
    now : HProp Val
    now = p ↦ pair (inl (int (fromℕ 0))) (int m)

    at-cell : ∀ {h} → now h → h p ≡ just (pair (inl (int (fromℕ 0))) (int m))
    at-cell pts = single-same p _

    isInlPair : Maybe Val → Type
    isInlPair (just (pair (inl _) _)) = Unit
    isInlPair _ = ⊥

    -- `inl` のタグなら、第二成分は領域へのポインタである。`inr` のタグなら、`p` の中身のタグと違う。
    unread : ∀ {h} → h p ≡ just (pair (inl (int (fromℕ 0))) (int m)) →
      ∀ v → ¬ At p (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) v h
    unread e (inl _ , _) q with open-pair {A = ⌜ sum u64 u64 ⌝} {B = MaybeBoxed} e q
    ... | sep _ _ ()
    unread e (inr _ , _) (_ , sep {h₂ = k} _ pts (pair {w₂ = w₂} (sep _ (inr {w = w} _) _))) =
      subst isInlPair
        (sym e ∙ subset-union-left (single p (pair (inr w) w₂)) k p _ (single-same p _)) tt

  -- 値 `y'` をあとで選んでよい形でも、健全でない。
  -- 健全なら、どの添字の書き換えでも `Keeps` が成り立つ (`keepsNeeded`)。
  -- しかし、`MaybeBoxed` のタグを `inr 0` から `inl 0` に書き換えると、残るのは機械整数で、
  -- 新しいタグの型 `own u64` が求める、領域へのポインタではない。
  naive-rewrite-inside-fails : ¬ NaiveRewriteInside
  naive-rewrite-inside-fails naive = notPointer
    (keepsNeeded {B = MaybeBoxed} R-precise (⌜⌝-represented L (sum u64 u64))
      {v = v} {x₁ = inl (fromℕ 0)} (naive {B = λ _ → MaybeBoxed} {v = λ _ → v})
      (u64 ε) (disjoint-empty-left ∅) start-valid .snd)
    where
    v : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure
    v = inr (fromℕ 0) , fromℕ 0

    notPointer : ∀ {y h} → ¬ R (own u64) y (int (fromℕ 0)) h
    notPointer ()

  -- 値 `y'` を先に選ぶ形も、健全でない。先に選べるなら、あとで選んでもよいからである。
  naive-rewrite-fails : ¬ NaiveRewrite
  naive-rewrite-fails naive = naive-rewrite-inside-fails
    λ {_} {_} {_} {_} {A} {B} {v} {x₁} {Q} d γ ρ p C hC →
      let (y' , t) = naive {A = A} {B = B} {v = v} {x₁ = x₁} {Q = Q} d γ ρ p C hC in
      triple-conseq (λ r → r) t λ _ r → y' , r

  -- `takeContent` を機械で動かす。場所がどの値 `v` を表していても、エラーなく停止し、`v` の中身を返す。
  -- 場所には `(inr 0 , 0)` が残る。確保は一度もしない。
  takeContent-triple : ∀ {o} (v : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure) (p : Addr) (C : Val → Val) →
    Hole o C →
    CountedTriple 0 (At p C (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) v) (runCmd takeContent (p , o) [])
      (λ r → At p C (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (inr (fromℕ 0) , fromℕ 0) ∗ R u64 (content v) r)
  takeContent-triple v p C hC =
    triple-count (none v)
      (triple-conseq sep-emp⁻ (adequateCmd L (takeContentTyped nil λ _ → v) tt [] p C hC)
        (λ _ r → r))
    where
    none : ∀ v → allocsCmdD (takeContentTyped nil λ _ → v) tt ≡ 0
    none (inl _ , _) = refl
    none (inr _ , _) = refl
