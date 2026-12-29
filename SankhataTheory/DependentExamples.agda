-- 依存する型付けの例
--
-- 依存する型付けの定理を、具体的な項と入力に当てる。割り当て器は、断りがなければ `bump` である。
-- 型付けの言う純粋な値と確保の回数が、機械を動かした結果と合うことを見る。
module SankhataTheory.DependentExamples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe using (nothing; just)
open import Cubical.Data.Nat using (znots; +-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure using (⟦_⟧; denote)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
  using (_⊢_; emp; ε; _↦_; pts; sep; sep-mono; sep-emp⁻; emp-sep⁻)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; prod; inr; R-copy; R-precise)
open import SankhataTheory.Allocator using (Allocator; bump)
open Allocator bump using (taken-valid; start-valid)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Triple bump
open import SankhataTheory.Examples using (replaceThenFree-typed; addOneInside-typed)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; Padded; resetTag; resetTag-typed)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentConservative
open import SankhataTheory.DependentRewrite

private variable
  Γ : Ctx
  u u₁ u₂ : Usage
  e : Tm
  n : Word64
  τ : Ty

-- 足場の導出を写す

-- `replaceThenFree` は一回確保し、`addOneInside` は一度も確保しない。写した導出でも、同じである。
_ : allocsD (conservative nil replaceThenFree-typed .fst) tt ≡ 1
_ = refl

_ : ∀ n → allocsD (conservative (prog nil) addOneInside-typed .fst) (tt , n) ≡ 0
_ = λ _ → refl

-- 閉じた項の、足場の導出を写す。項の一部に足場の型が付くなら、その部分の導出は、これで済む。
closed : (d : HasType [] [] e τ) → HasTypeD ◇ [] e (λ _ → ⌜ τ ⌝ ∋ denote d tt)
closed d = conservative nil d .fst

-- 適合性

-- 型 `u64` の閉じた項を動かす。結果は型付けの言う機械整数で、ヒープは空に戻る。
-- 終わりの状態は、確保した回数である。
run-closed-u64 : (d : HasTypeD ◇ [] e (λ _ → ⌜ u64 ⌝ ∋ n)) →
  run e [] init ≡ ok (int n) (mem ∅ (allocsD d tt))
run-closed-u64 {n = n} d with adequate-closed bump d
... | _ , _ , _ , q , u64 ε , c = q ∙ cong (λ s → ok (int n) (mem ∅ s)) (c ∙ +-zero _)

-- タグ `inl 1` を入れた領域と、`9` を入れた領域の対を作り、`freeTagged` に渡す項。
passBoxed : Tm
passBoxed = letIn (pair (alloc (inl (lit (fromℕ 1)))) (alloc (lit (fromℕ 9)))) freeTagged

passBoxedTyped : HasTypeD ◇ [] passBoxed (λ _ → ⌜ u64 ⌝ ∋ fromℕ 9)
passBoxedTyped =
  letIn {P = λ _ → (⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed) ∋ (inl (fromℕ 1) , fromℕ 9)} nil
    (pair {A = λ _ → ⌜ own (sum u64 u64) ⌝} {B = λ _ → MaybeBoxed} nil
      (closed (alloc (inl (lit nil)))) (closed (alloc (lit nil))))
    freeTaggedTyped

-- タグ `inr 1` を入れた領域と、機械整数 `9` の対を作り、`freeTagged` に渡す項。
passWord : Tm
passWord = letIn (pair (alloc (inr (lit (fromℕ 1)))) (lit (fromℕ 9))) freeTagged

passWordTyped : HasTypeD ◇ [] passWord (λ _ → ⌜ u64 ⌝ ∋ fromℕ 9)
passWordTyped =
  letIn {P = λ _ → (⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 1) , fromℕ 9)} nil
    (pair {A = λ _ → ⌜ own (sum u64 u64) ⌝} {B = λ _ → MaybeBoxed} nil
      (closed (alloc (inr (lit nil)))) (closed (lit nil)))
    freeTaggedTyped

-- どちらの枝も、そのタグのもとでは正しい。それでも、`passBoxed` には、足場のどの型も付かない。
passBoxed-untypable : ∀ {Δ u τ} → ¬ HasType Δ u passBoxed τ
passBoxed-untypable (letIn _ _ d) = freeTagged-untypable d

-- 確保は、`passBoxed` で二回、`passWord` で一回である。どちらも、ヒープは空に戻る。
_ : (run passBoxed [] init ≡ ok (int (fromℕ 9)) (mem ∅ 2)) ×
  (run passWord [] init ≡ ok (int (fromℕ 9)) (mem ∅ 1))
_ = run-closed-u64 passBoxedTyped , run-closed-u64 passWordTyped

-- `Dependent` の `freeTagged-triple` は、型付けと適合性からも出る。
_ : (v : (⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed) .Pure) (w : Val) →
  CountedTriple 0 ((⌜ own (sum u64 u64) ⌝ ▸ MaybeBoxed) .Rep v w) (run freeTagged (w ∷ []))
    (R u64 (content v))
_ = λ v w → triple-count (none v)
  (triple-conseq sep-emp⁻ (adequate bump freeTaggedTyped (tt , v) (w ∷ [])) (λ _ r → r))
  where
  none : ∀ v → allocsD freeTaggedTyped (tt , v) ≡ 0
  none (inl _ , _) = refl
  none (inr _ , _) = refl

-- 適合性が言わないこと

-- 適合性が言うのは、結果が、書いた型の表現を満たすことまでである。表現の弱い型を書けば、言うことも弱くなる。
-- 次の型の表現は、純粋な値によらない。だから、同じ項に、どの純粋な値でも型が付く。
Blind : Sem
Blind .Pure = Word64
Blind .Rep _ _ = emp

_ : ∀ n → HasTypeD ◇ [] (lit (fromℕ 0)) (λ _ → Blind ∋ n)
_ = λ _ → sub (lit nil) (λ _ → R-copy {τ = u64} tt)

-- 次の型は、どの断片も受け入れる。だから、領域を残したままアドレスを捨てる項にも、型が付く。
Anything : Sem
Anything .Pure = Unit
Anything .Rep _ _ _ = Unit

leak : Tm
leak = letPair (pair (alloc (lit (fromℕ 7))) (lit (fromℕ 0))) (var 0)

-- 対の断片を、すべて第二成分のものに読み替える。第一成分のアドレスは、断片を持たないので、捨ててよい。
leakTyped : HasTypeD ◇ [] leak (λ _ → Anything ∋ tt)
leakTyped =
  letPair {A = λ _ → Blind} {B = λ _ _ → Anything} {f = λ _ → fromℕ 0 , tt}
    {Q = λ _ → Anything ∋ tt} nil
    (sub (closed (pair nil (alloc (lit nil)) (lit nil))) λ { _ (prod _) → pair (emp-sep⁻ tt) })
    (var (here (copy (λ _ r → r) nil)))

_ : Σ[ h ∈ Heap Val ]
  (run leak [] init ≡ ok (int (fromℕ 0)) (mem h 1)) × (h 0 ≡ just (int (fromℕ 7)))
_ = _ , refl , refl

-- 借りている間の、型の変化と、型の絞り込み

-- 領域の中の領域を借りて、その中身を、機械整数 `0` から `inl 1` に書き換える項。
intoSum : Tm
intoSum = borrow (alloc (alloc (lit (fromℕ 0)))) (onOwn (exchange (inl (lit (fromℕ 1)))))

-- 返ってくる領域の中の、内側の領域の中身は、和の型である。
intoSumTyped : HasTypeD ◇ [] intoSum
  (λ _ → (Own (Own (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝)) ▸ λ _ → ⌜ u64 ⌝) ∋ (inl (fromℕ 1) , fromℕ 0))
intoSumTyped =
  borrow {A = λ _ → Own ⌜ u64 ⌝} {f = λ _ → fromℕ 0} nil (alloc (alloc (lit nil)))
    (onOwn {A = λ _ → ⌜ u64 ⌝} (exchange (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit nil))))

-- 足場の型付けでは、借りている間、場所の中身の型を変えられない。だから、足場のどの型も付かない。
intoSum-untypable : ∀ {Δ u τ} → ¬ HasType Δ u intoSum τ
intoSum-untypable (borrow _ (alloc (alloc (lit _))) (onOwn (exchange ())))

_ : Σ[ h ∈ Heap Val ]
  (run intoSum [] init ≡ ok (pair (addr 1) (int (fromℕ 0))) (mem h 2)) ×
  (h 0 ≡ just (inl (int (fromℕ 1)))) × (h 1 ≡ just (addr 0))
_ = _ , refl , refl , refl

-- 和 `e` を領域に入れて借り、和の中身を、`inl` なら `inl 1` と、`inr` なら `inl 2` と取り替える項。
throughSum : Tm → Tm
throughSum e =
  borrow (alloc e) (onSum (exchange (inl (lit (fromℕ 1)))) (exchange (inl (lit (fromℕ 2)))))

-- 取り出したもとの中身の、型と純粋な値。`inl` なら機械整数を入れた領域、`inr` なら機械整数である。
Former : ⟦ sum (own u64) u64 ⟧ → Typed
Former (inl n) = ⌜ own u64 ⌝ ∋ n
Former (inr n) = ⌜ u64 ⌝ ∋ n

-- 規則 `onSum` では、動いた枝の側だけ、中身の型が変わり、動かなかった側の型は、もとのままである。
-- どちらの枝が動いたかは、`s γ` で決まる。だから、返すときに、場所の中身の型を、二つの枝に共通の型に
-- 読み替える。手続きが返す値の型は、枝ごとに違ってよい。結果の型は、`s γ` で決まる。
throughSumTyped : SplitD Γ u u₁ u₂ → DiscardD Γ u₂ → (s : ⟪ Γ ⟫ → ⟦ sum (own u64) u64 ⟧) →
  HasTypeD Γ u₁ e (λ γ → (⌜ own u64 ⌝ ⊕ ⌜ u64 ⌝) ∋ s γ) →
  HasTypeD Γ u (throughSum e)
    (λ γ → (Own ((⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ⊕ (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝)) ▸ λ _ → Former (s γ) .ty) ∋
      (⊎.map (λ _ → inl (fromℕ 1)) (λ _ → inl (fromℕ 2)) (s γ) , Former (s γ) .val))
throughSumTyped S D s d =
  borrow {A = λ _ → ⌜ own u64 ⌝ ⊕ ⌜ u64 ⌝} {f = s} S (alloc d)
    (post
      (onSum {A = λ _ → ⌜ own u64 ⌝} {B = λ _ → ⌜ u64 ⌝} {s = s}
        (exchange (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit (ghost D))))
        (exchange (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit (ghost D)))))
      (λ γ → widen (s γ)) (λ γ → split-at Former (s γ)))
  where
  widen : ∀ t {w} → rep (split t
      (λ _ _ → ((⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ⊕ ⌜ u64 ⌝) ∋ inl (inl (fromℕ 1)))
      (λ _ _ → (⌜ own u64 ⌝ ⊕ (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝)) ∋ inr (inl (fromℕ 2)))) w ⊢
    ((⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ⊕ (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝)) .Rep
      (⊎.map (λ _ → inl (fromℕ 1)) (λ _ → inl (fromℕ 2)) t) w
  widen (inl _) (inl r) = inl r
  widen (inr _) (inr r) = inr r

-- 和が文脈の変数で、どちらのタグか分からなくても、型が付く。
_ : HasTypeD (◇ ▹ (λ _ → ⌜ sum (own u64) u64 ⌝)) (true ∷ []) (throughSum (var 0))
  (λ γ → (Own ((⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ⊕ (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝)) ▸ λ _ → Former (γ .snd) .ty) ∋
    (⊎.map (λ _ → inl (fromℕ 1)) (λ _ → inl (fromℕ 2)) (γ .snd) , Former (γ .snd) .val))
_ = throughSumTyped (left nil) (skip nil) (λ γ → γ .snd) (sub (var (here nil)) (λ _ → sum→⊕))

-- 足場の型付けでは、同じ型の変数を渡すと、`intoSum` と同じ理由で、どの型も付かない。
-- 足場の `onSum` は、二つの枝が返す値の型も、同じであることを求める。
throughSum-untypable : ∀ {Δ u τ} → ¬ HasType (sum (own u64) u64 ∷ Δ) u (throughSum (var 0)) τ
throughSum-untypable (borrow _ (alloc (var (here _))) (onSum (exchange ()) _))

-- 同じ項を、機械で動かす。変数が `inl` なら、もとの中身は、`7` を入れた領域 0 である。
_ : Σ[ h ∈ Heap Val ]
  (run (throughSum (var 0)) (inl (addr 0) ∷ []) (mem (single 0 (int (fromℕ 7))) 1) ≡
    ok (pair (addr 1) (addr 0)) (mem h 2)) ×
  (h 0 ≡ just (int (fromℕ 7))) × (h 1 ≡ just (inl (inl (int (fromℕ 1)))))
_ = _ , refl , refl , refl

-- 変数が `inr` なら、もとの中身は、機械整数 `7` である。
_ : Σ[ h ∈ Heap Val ]
  (run (throughSum (var 0)) (inr (int (fromℕ 7)) ∷ []) init ≡
    ok (pair (addr 0) (int (fromℕ 7))) (mem h 1)) ×
  (h 0 ≡ just (inr (inl (int (fromℕ 2)))))
_ = _ , refl , refl

-- 借りた場所のタグが `inl` なら、変数 0 の領域を解放して中身を返し、`inr` なら、変数 0 を返す手続き。
byPlace : Cmd
byPlace = onSum (ret (free (var 0))) (ret (var 0))

-- 変数 0 の型は、場所にあるタグ `t γ` で決まる。枝の文脈に入る等式で、その型を絞る。
byPlaceTyped : DiscardD Γ u → (t : ⟪ Γ ⟫ → ⟦ sum u64 u64 ⟧) →
  HasCmdD (Γ ▹ (λ γ → MaybeBoxed (t γ))) (true ∷ u)
    (λ γ → (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ∋ t (γ .fst)) byPlace
    (λ γ → (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ∋ t (γ .fst)) (λ γ → ⌜ u64 ⌝ ∋ content (t (γ .fst) , γ .snd))
byPlaceTyped D t =
  post
    (onSum {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} {s = λ γ → t (γ .fst)}
      (ret (free {A = λ _ → ⌜ u64 ⌝} {f = λ γ → content (t (γ .fst .fst) , γ .fst .snd)}
        (sub (var (ghost (here D))) (λ γ → MaybeBoxed→Own (γ .snd .snd)))))
      (ret (sub (var (ghost (here D))) (λ γ → MaybeBoxed→u64 (γ .snd .snd)))))
    (λ γ → split-at ((⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ∋_) (t (γ .fst))) (λ γ → split-const (t (γ .fst)))

-- 足場の型付けでは、二つの枝が、変数 0 に違う型を求める。だから、足場のどの型も付かない。
byPlace-untypable : ∀ {Δ u a τ} → ¬ HasCmd Δ u a byPlace τ
byPlace-untypable (onSum (ret (free (var (here _)))) (ret (var ())))

-- タグ `e₁` と、そのタグで型が決まる値 `e₂` の対を分解し、タグを領域に入れて、その場所で `byPlace` を動かす項。
passPlace : Tm → Tm → Tm
passPlace e₁ e₂ = letPair (pair e₁ e₂) (borrow (alloc (var 1)) byPlace)

-- 分解した対を受け取る、本体の型付け。文脈には、タグと、タグで型が決まる値が、変数として並ぶ。
-- 導出は、タグの値によらない一つのものである。
passPlaceBodyTyped : HasTypeD
  (◇ ▹ (λ _ → ⌜ sum u64 u64 ⌝) ▹ (λ γ → MaybeBoxed (γ .snd))) (true ∷ true ∷ [])
  (borrow (alloc (var 1)) byPlace)
  (λ γ → (Own (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ▸ λ _ → ⌜ u64 ⌝) ∋
    (γ .fst .snd , content (γ .fst .snd , γ .snd)))
passPlaceBodyTyped =
  borrow {A = λ _ → ⌜ u64 ⌝ ⊕ ⌜ u64 ⌝} {f = λ γ → γ .fst .snd} (right (left nil))
    (alloc (sub (var (there tt (here nil))) (λ _ → sum→⊕)))
    (byPlaceTyped (skip nil) (λ γ → γ .snd))

-- タグは、どちらでもよい。返ってくる領域の中身はタグで、結果は、対の中身 `content v` である。
passPlaceTyped : ∀ {e₁ e₂} (v : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure) →
  HasTypeD ◇ [] e₁ (λ _ → ⌜ sum u64 u64 ⌝ ∋ v .fst) →
  HasTypeD ◇ [] e₂ (λ _ → MaybeBoxed (v .fst) ∋ v .snd) →
  HasTypeD ◇ [] (passPlace e₁ e₂)
    (λ _ → (Own (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ▸ λ _ → ⌜ u64 ⌝) ∋ (v .fst , content v))
passPlaceTyped v d₁ d₂ = letPair nil (pair nil d₁ d₂) passPlaceBodyTyped

-- タグが `inl 5` で `7` を領域に入れた対と、タグが `inr 5` で機械整数 `7` を持つ対を渡す。
placeBoxed placeWord : Tm
placeBoxed = passPlace (inl (lit (fromℕ 5))) (alloc (lit (fromℕ 7)))
placeWord = passPlace (inr (lit (fromℕ 5))) (lit (fromℕ 7))

placeBoxedTyped : HasTypeD ◇ [] placeBoxed
  (λ _ → (Own (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ▸ λ _ → ⌜ u64 ⌝) ∋ (inl (fromℕ 5) , fromℕ 7))
placeBoxedTyped = passPlaceTyped (inl _ , _) (closed (inl (lit nil))) (closed (alloc (lit nil)))

placeWordTyped : HasTypeD ◇ [] placeWord
  (λ _ → (Own (⌜ u64 ⌝ ⊕ ⌜ u64 ⌝) ▸ λ _ → ⌜ u64 ⌝) ∋ (inr (fromℕ 5) , fromℕ 7))
placeWordTyped = passPlaceTyped (inr _ , _) (closed (inr (lit nil))) (closed (lit nil))

-- `placeBoxed` では、`7` の入っていた領域 0 が解放され、領域 1 にタグが残る。
_ : Σ[ h ∈ Heap Val ]
  (run placeBoxed [] init ≡ ok (pair (addr 1) (int (fromℕ 7))) (mem h 2)) ×
  (h 0 ≡ nothing) × (h 1 ≡ just (inl (int (fromℕ 5))))
_ = _ , refl , refl , refl

_ : Σ[ h ∈ Heap Val ]
  (run placeWord [] init ≡ ok (pair (addr 0) (int (fromℕ 7))) (mem h 1)) ×
  (h 0 ≡ just (inr (int (fromℕ 5))))
_ = _ , refl , refl

-- その場での書き換え

-- タグ `inl 5` と、`7` を入れた領域の対を、領域に入れる項。
boxedSlot : Tm
boxedSlot = alloc (pair (inl (lit (fromℕ 5))) (alloc (lit (fromℕ 7))))

boxedSlotTyped : HasTypeD ◇ [] boxedSlot
  (λ _ → Own (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inl (fromℕ 5) , fromℕ 7))
boxedSlotTyped =
  alloc (pair {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed} nil
    (closed (inl (lit nil))) (closed (alloc (lit nil))))

-- タグ `inr 5` と、機械整数 `7` の対を、領域に入れる項。
wordSlot : Tm
wordSlot = alloc (pair (inr (lit (fromℕ 5))) (lit (fromℕ 7)))

wordSlotTyped : HasTypeD ◇ [] wordSlot
  (λ _ → Own (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ∋ (inr (fromℕ 5) , fromℕ 7))
wordSlotTyped =
  alloc (pair {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → MaybeBoxed} nil
    (closed (inr (lit nil))) (closed (lit nil)))

-- 借りた場所の中身を取り出したあとの、型と純粋な値。領域に `(inr 0 , 0)` が残り、取り出した中身は `7` である。
Emptied : Typed
Emptied =
  (Own (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) ▸ λ _ → ⌜ u64 ⌝) ∋ ((inr (fromℕ 0) , fromℕ 0) , fromℕ 7)

unboxSlotTyped : HasTypeD ◇ [] (borrow boxedSlot unboxInPlace) (λ _ → Emptied)
unboxSlotTyped = borrow nil boxedSlotTyped (unboxTypedIn nil (λ _ → fromℕ 5) (λ _ → fromℕ 7))

-- `takeContent` は、どちらのタグの場所にも使える。
takeBoxedTyped : HasTypeD ◇ [] (borrow boxedSlot takeContent) (λ _ → Emptied)
takeBoxedTyped = borrow nil boxedSlotTyped (takeContentTyped nil λ _ → inl (fromℕ 5) , fromℕ 7)

takeWordTyped : HasTypeD ◇ [] (borrow wordSlot takeContent) (λ _ → Emptied)
takeWordTyped = borrow nil wordSlotTyped (takeContentTyped nil λ _ → inr (fromℕ 5) , fromℕ 7)

-- 確保は、対を作るときだけである。
_ : (allocsD unboxSlotTyped tt ≡ 2) × (allocsD takeBoxedTyped tt ≡ 2) ×
  (allocsD takeWordTyped tt ≡ 1)
_ = refl , refl , refl

-- 機械で動かす。中身の入っていた領域 0 は解放され、領域 1 に `(inr 0 , 0)` が残る。
_ : Σ[ h ∈ Heap Val ]
  (run (borrow boxedSlot unboxInPlace) [] init ≡ ok (pair (addr 1) (int (fromℕ 7))) (mem h 2)) ×
  (h 0 ≡ nothing) × (h 1 ≡ just (pair (inr (int (fromℕ 0))) (int (fromℕ 0))))
_ = _ , refl , refl , refl

_ : Σ[ h ∈ Heap Val ]
  (run (borrow boxedSlot takeContent) [] init ≡ ok (pair (addr 1) (int (fromℕ 7))) (mem h 2)) ×
  (h 0 ≡ nothing) × (h 1 ≡ just (pair (inr (int (fromℕ 0))) (int (fromℕ 0))))
_ = _ , refl , refl , refl

_ : Σ[ h ∈ Heap Val ]
  (run (borrow wordSlot takeContent) [] init ≡ ok (pair (addr 0) (int (fromℕ 7))) (mem h 1)) ×
  (h 0 ≡ just (pair (inr (int (fromℕ 0))) (int (fromℕ 0))))
_ = _ , refl , refl

-- 添字の書き換え

-- `Padded` のタグを `inr 3` から `inl 0` に書き換える。
-- 残った機械整数 `9` は、何の値だったかを忘れた機械整数の型 `Padding` の値になる。
-- `rewriteIndexTyped` の条件は、成り立つ。
padWordTyped : HasCmdD ◇ []
  (λ _ → (⌜ sum u64 u64 ⌝ ▸ Padded) ∋ (inr (fromℕ 3) , fromℕ 9)) (onFst resetTag)
  (λ _ → (⌜ sum u64 u64 ⌝ ▸ Padded) ∋ (inl (fromℕ 0) , tt)) (λ _ → ⌜ sum u64 u64 ⌝ ∋ inr (fromℕ 3))
padWordTyped =
  rewriteIndexTyped {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → Padded} {B₁ = λ _ → Padded}
    (conservativeCmd nil resetTag-typed (λ _ → inr (fromℕ 3)) .fst) (λ _ → tt) (λ _ r → _ , r) .fst

_ : Σ[ h ∈ Heap Val ]
  (run (borrow (alloc (pair (inr (lit (fromℕ 3))) (lit (fromℕ 9)))) (onFst resetTag)) [] init ≡
    ok (pair (addr 0) (inr (int (fromℕ 3)))) (mem h 1)) ×
  (h 0 ≡ just (pair (inl (int (fromℕ 0))) (int (fromℕ 9))))
_ = _ , refl , refl

-- 逆に、`Padded` のタグを `inl` から `inr` に書き換えると、残るのは、何かの機械整数である。
-- 条件 `Keeps` は、割り当て器が何であっても成り立つ。だから、`keepsSuffices` が当たる。
padding-keeps : ∀ L → Keeps L (Padding ∋ tt) ⌜ u64 ⌝
padding-keeps _ r _ _ = r

-- しかし、どの機械整数かは、もとの純粋な値 `tt` からは決まらない。
-- 返したときの第二成分の型を、新しいタグで決まる型 `⌜ u64 ⌝` にすると、
-- `rewriteIndexTyped` の条件は、どの値 `n` を選んでも成り立たない。
padding-not-fixed : ∀ n → ¬ (∀ {w} → Padding .Rep tt w ⊢ ⌜ u64 ⌝ .Rep n w)
padding-not-fixed n k = znots (cong toℕ (sym (only (fromℕ 0)) ∙ only (fromℕ 1)))
  where
  only : ∀ m → n ≡ m
  only m with k (m , u64 ε)
  ... | u64 _ = refl

-- 返したときの第二成分の型を、値を忘れた型にすれば、型が付く。
unpadTyped : HasCmdD ◇ []
  (λ _ → (⌜ sum u64 u64 ⌝ ▸ Padded) ∋ (inl (fromℕ 3) , tt)) (onFst (exchange (inr (lit (fromℕ 0)))))
  (λ _ → (⌜ sum u64 u64 ⌝ ▸ λ x → Some (Padded x)) ∋ (inr (fromℕ 0) , tt))
  (λ _ → ⌜ sum u64 u64 ⌝ ∋ inl (fromℕ 3))
unpadTyped =
  rewriteIndexSomeTyped {A = λ _ → ⌜ sum u64 u64 ⌝} {B = λ _ → Padded} {B₁ = λ _ → Padded}
    (conservativeCmd nil (exchange (inr (lit nil))) (λ _ → inl (fromℕ 3)) .fst) (λ _ r → r) .fst

-- 添字の型も、第二成分の型の族も、もとと違ってよい。
-- 場所にあるのは、機械整数 `3` と、変数 0 のタグで決まる `MaybeBoxed` の型の何かの値との、依存しない対である。
-- `3` を、変数 0 のタグと取り替える。返したときの場所は、第二成分の型が隣のタグで決まる、依存する対になる。
-- 第二成分の型は、取り替える前も後も、変数 0 のタグで決まる同じ型である。だから、条件はそのまま成り立つ。
putTagTyped : HasCmdD (◇ ▹ (λ _ → ⌜ sum u64 u64 ⌝)) (true ∷ [])
  (λ γ → (⌜ u64 ⌝ ▸ λ _ → Some (MaybeBoxed (γ .snd))) ∋ (fromℕ 3 , tt)) (onFst (exchange (var 0)))
  (λ γ → (⌜ sum u64 u64 ⌝ ▸ λ x → Some (MaybeBoxed x)) ∋ (γ .snd , tt)) (λ _ → ⌜ u64 ⌝ ∋ fromℕ 3)
putTagTyped =
  rewriteIndexSomeTyped {A = λ _ → ⌜ u64 ⌝} {B = λ γ _ → Some (MaybeBoxed (γ .snd))}
    {B₁ = λ _ → MaybeBoxed} (exchange (var (here nil))) (λ _ r → r) .fst

-- `keepsNeeded` の仮定は、満たせる。
_ : Keeps bump (Padding ∋ tt) ⌜ u64 ⌝
_ = keepsNeeded bump {B = Padded} R-precise (⌜⌝-represented bump (sum u64 u64))
  {v = inl (fromℕ 0) , tt} {x₁ = inr (fromℕ 0)}
  λ d γ → keepsSuffices bump {B = λ _ → Padded} {v = λ _ → inl (fromℕ 0) , tt} {B₁ = λ _ → Padded}
    d γ (padding-keeps bump)

-- 条件のない規則の反例

-- `MaybeBoxed` のタグだけを `inr 0` から `inl 0` に書き換える。
-- そのあと、対を取り出し、新しいタグで分けて使う。
misread : Tm
misread =
  letPair (borrow (alloc (pair (inr (lit (fromℕ 0))) (lit (fromℕ 0)))) (onFst resetTag))
    (letPair (free (var 1)) (case (var 1) (free (var 1)) (var 1)))

-- 書き換えは、エラーなく終わる。しかし、残った第二成分は、新しいタグで決まる型のどの値も表さない
-- (`MaybeBoxed-misread`)。使うと、`inl` の枝が、領域のない機械整数 `0` を解放しようとして止まる。
_ : Σ[ h ∈ Heap Val ]
  (run (borrow (alloc (pair (inr (lit (fromℕ 0))) (lit (fromℕ 0)))) (onFst resetTag)) [] init ≡
    ok (pair (addr 0) (inr (int (fromℕ 0)))) (mem h 1)) ×
  (h 0 ≡ just (pair (inl (int (fromℕ 0))) (int (fromℕ 0))))
_ = _ , refl , refl

_ : run misread [] init ≡ error stuck
_ = refl

-- 定理 `MaybeBoxed-misread` を、`(inr 0 , 0)` の入った領域 0 だけのヒープに当てる。
-- 終わったときのヒープは、上の計算と同じ中身の領域 0 だけで、対の型の、どの純粋な値の場所でもない。
_ : Σ[ h ∈ Heap Val ] (0 ↦ pair (inl (int (fromℕ 0))) (int (fromℕ 0))) h ×
  (∀ v → ¬ At 0 (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) v h)
_ =
  let (_ , h , _ , _ , _ , _ , (_ , cell , unread) , _) =
        MaybeBoxed-misread bump 0 .spec (single 0 before) ∅ 1
          (before , sep-mono (λ r → r)
            (λ { ε → pair (sep (disjoint-empty-left ∅) (inr (u64 ε)) (u64 ε)) }) (sep-emp⁻ pts))
          (disjoint-empty-right _) (taken-valid before start-valid)
  in h , cell , unread
  where
  before : Val
  before = pair (inr (int (fromℕ 0))) (int (fromℕ 0))
