-- 項が計算する関数の一様性
--
-- 項 `e` が、`v` を表すどの入力からも、`f v` を表す結果を作るとする (`Computes`)。
-- このとき、純粋な関数 `f` は形ごとに一様である (`computes-uniform`)。
-- 項に型が付く必要はない。割り当て器 `L` は何でもよい。
--
-- 機械は機械整数の値で分岐しないので、機械の実行は、機械整数の代数の準同型と交換する
-- (`Naturality.run-map`)。
-- 証明では、入力の機械整数を変数に置き換え、式の代数の上で項を動かす。
-- その結果が、出力の形と、出力の位置ごとの式を与える。
-- 変数に機械整数を割り当てる写像は準同型なので、同じ形のどの入力での結果も、この式の値になる。
open import SankhataTheory.Allocator

module SankhataTheory.Symbolic (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_; map)
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just; map-Maybe)
open import Cubical.Data.Nat using (zero; suc; +-comm; discreteℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; decRec)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Uniform
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Renaming using (MaybeRel)
import SankhataTheory.Machine

open Allocator L

private variable
  N N' C D E F X : Type
  σ τ : Ty
  e : Tm

-- 純粋な値を入れて動かし、純粋な値を読み取る計算。代数 `A` は何でもよい。
module _ (A : Alg) where
  open SankhataTheory.Machine A L
  open M using (_>>=_)

  -- 純粋な値の表現を作る。`own` の値ごとに、領域を一つ確保する。
  layout : (τ : Ty) → ⟦ τ ⟧[ A .Int ] → M Val[ A .Int ]
  layout u64 n = M.pure (int n)
  layout (prod a b) (x , y) = do
    w₁ ← layout a x
    w₂ ← layout b y
    M.pure (pair w₁ w₂)
  layout (sum a b) (inl x) = do
    w ← layout a x
    M.pure (inl w)
  layout (sum a b) (inr y) = do
    w ← layout b y
    M.pure (inr w)
  layout (own a) x = do
    w ← layout a x
    p ← M.alloc w
    M.pure (addr p)

  -- 機械の値が表す純粋な値を読み取る。表現が所有する領域は、すべて解放する。
  collect : (τ : Ty) → Val[ A .Int ] → M ⟦ τ ⟧[ A .Int ]
  collect u64 w = matchInt w M.pure
  collect (prod a b) w = matchPair w λ w₁ w₂ → do
    x ← collect a w₁
    y ← collect b w₂
    M.pure (x , y)
  collect (sum a b) w =
    matchSum w (λ w' → collect a w' >>= λ x → M.pure (inl x))
      (λ w' → collect b w' >>= λ y → M.pure (inr y))
  collect (own a) w = matchAddr w M.free >>= collect a

  -- 計算の結果の値。エラーなら `nothing` である。
  result : Res C → Maybe C
  result (ok x _) = just x
  result (error _) = nothing

  -- 空のヒープから始めて、`v` の表現を作り、項 `e` を動かし、結果が表す純粋な値を読み取る。
  observe : (σ τ : Ty) → Tm → ⟦ σ ⟧[ A .Int ] → Maybe ⟦ τ ⟧[ A .Int ]
  observe σ τ e v = result ((layout σ v >>= λ w → run e (w ∷ []) >>= collect τ) init)

-- 機械の値が持つ機械整数を、一斉に写す。
mapVal : (N → N') → Val[ N ] → Val[ N' ]
mapVal g (int n) = int (g n)
mapVal g (pair w₁ w₂) = pair (mapVal g w₁) (mapVal g w₂)
mapVal g (inl w) = inl (mapVal g w)
mapVal g (inr w) = inr (mapVal g w)
mapVal g (addr a) = addr a

-- ヒープの領域の中身を、一斉に写す。
mapHeap : (C → D) → Heap C → Heap D
mapHeap g h a = map-Maybe g (h a)

private
  decRec-map : {P : Type} (g : C → D) {x : P → C} {y : ¬ P → C} (d : Dec P) →
    g (decRec x y d) ≡ decRec (λ p → g (x p)) (λ p → g (y p)) d
  decRec-map g (yes _) = refl
  decRec-map g (no _) = refl

  -- 領域の書き込みと取り除きは、写しと交換する。

  insert-map : (g : C → D) (h : Heap C) (a : Addr) (w : C) →
    mapHeap g (insert h a w) ≡ insert (mapHeap g h) a (g w)
  insert-map g h a w = funExt λ b → decRec-map (map-Maybe g) (discreteℕ a b)

  erase-map : (g : C → D) (h : Heap C) (a : Addr) → mapHeap g (erase h a) ≡ erase (mapHeap g h) a
  erase-map g h a = funExt λ b → decRec-map (map-Maybe g) (discreteℕ a b)

  -- 二つの焦点は、値も、値を取り替える関数も、`g` で写り合う。
  FocusMap : (N → N') →
    Val[ N ] × (Val[ N ] → Val[ N ]) → Val[ N' ] × (Val[ N' ] → Val[ N' ]) → Type
  FocusMap g (w , k) (w' , k') = (mapVal g w ≡ w') × (∀ x → mapVal g (k x) ≡ k' (mapVal g x))

  focus-map : (g : N → N') (δ : Dir) (w : Val[ N ]) →
    MaybeRel (FocusMap g) (focus w δ) (focus (mapVal g w) δ)
  focus-map g π₁ (pair _ _) = refl , λ _ → refl
  focus-map g π₂ (pair _ _) = refl , λ _ → refl
  focus-map g ι₁ (inl _) = refl , λ _ → refl
  focus-map g ι₂ (inr _) = refl , λ _ → refl
  focus-map g ι₁ (pair _ _) = tt
  focus-map g ι₂ (pair _ _) = tt
  focus-map g π₁ (inl _) = tt
  focus-map g π₂ (inl _) = tt
  focus-map g ι₂ (inl _) = tt
  focus-map g π₁ (inr _) = tt
  focus-map g π₂ (inr _) = tt
  focus-map g ι₁ (inr _) = tt
  focus-map g _ (int _) = tt
  focus-map g _ (addr _) = tt

  focusAt-map : (g : N → N') (o : Offset) (w : Val[ N ]) →
    MaybeRel (FocusMap g) (focusAt o w) (focusAt o (mapVal g w))
  focusAt-map g [] w = refl , λ _ → refl
  focusAt-map g (δ ∷ o) w with focusAt o w | focusAt o (mapVal g w) | focusAt-map g o w
  ... | nothing | nothing | _ = tt
  ... | just (v , k) | just (v' , k') | ev , ek
    with focus v δ | focus v' δ
      | subst (λ v' → MaybeRel (FocusMap g) (focus v δ) (focus v' δ)) ev (focus-map g δ v)
  ... | nothing | nothing | _ = tt
  ... | just (_ , l) | just _ | ex , el = ex , λ x → ek (l x) ∙ cong k' (el x)

-- 機械の実行は、代数の準同型と交換する。
module Naturality {A B : Alg} (h : Hom A B) where
  open Hom h

  private
    module S = SankhataTheory.Machine A L
    module T = SankhataTheory.Machine B L

  -- メモリの写し。領域のアドレスも、割り当て器の状態も変わらない。
  mapMem : S.Mem → T.Mem
  mapMem σ = T.mem (mapHeap (mapVal fun) (σ .S.heap)) (σ .S.next)

  -- 計算の結果の写し。
  mapRes : (C → D) → S.Res C → T.Res D
  mapRes k (S.ok a σ) = T.ok (k a) (mapMem σ)
  mapRes k (S.error e) = T.error e

  -- 代数 `A` の機械の計算 `m` は、写しによって、代数 `B` の機械の計算 `m'` に移る。
  -- レコードで包むのは、二つの計算を型検査器が推論できるようにするためである。
  record Commutes (k : C → D) (m : S.M C) (m' : T.M D) : Type where
    field
      eq : ∀ σ → mapRes k (m σ) ≡ m' (mapMem σ)

  open Commutes public

  private variable
    k : C → D
    l : E → F

  -- 機械の基本操作と逐次合成は、写しと交換する。
  private
    map-pure : ∀ {a a'} → k a ≡ a' → Commutes k (S.M.pure a) (T.M.pure a')
    map-pure p .eq σ = cong (λ a → T.ok a (mapMem σ)) p

    map-fail : ∀ {e} → Commutes k (S.M.fail e) (T.M.fail e)
    map-fail .eq _ = refl

    map-bind : ∀ {m m' f f'} → Commutes k m m' → (∀ a → Commutes l (f a) (f' (k a))) →
      Commutes l (m S.M.>>= f) (m' T.M.>>= f')
    map-bind {k = k} {l = l} {m = m} {f = f} {f'} hm hf .eq σ =
      go (m σ) ∙ cong (λ r → T.M.bindRes r f') (hm .eq σ)
      where
      go : ∀ r → mapRes l (S.M.bindRes r f) ≡ T.M.bindRes (mapRes k r) f'
      go (S.ok a σ') = hf a .eq σ'
      go (S.error _) = refl

    map-alloc : (w : Val[ A .Int ]) →
      Commutes (λ a → a) (S.M.alloc w) (T.M.alloc (mapVal fun w))
    map-alloc w .eq σ =
      cong (λ H → T.ok (pick (σ .S.next)) (T.mem H (taken (σ .S.next))))
        (insert-map (mapVal fun) (σ .S.heap) (pick (σ .S.next)) w)

    map-free : (a : Addr) → Commutes (mapVal fun) (S.M.free a) (T.M.free a)
    map-free a .eq σ with σ .S.heap a
    ... | nothing = refl
    ... | just w =
      cong (λ H → T.ok (mapVal fun w) (T.mem H (released a (σ .S.next))))
        (erase-map (mapVal fun) (σ .S.heap) a)

    map-load : (p : Place) → Commutes (mapVal fun) (S.M.load p) (T.M.load p)
    map-load (a , o) .eq σ with σ .S.heap a
    ... | nothing = refl
    ... | just w with focusAt o w | focusAt o (mapVal fun w) | focusAt-map fun o w
    ... | nothing | nothing | _ = refl
    ... | just _ | just _ | ew , _ = cong (λ w → T.ok w (mapMem σ)) ew

    map-swap : (p : Place) (w : Val[ A .Int ]) →
      Commutes (mapVal fun) (S.M.swap p w) (T.M.swap p (mapVal fun w))
    map-swap (a , o) w .eq σ with σ .S.heap a
    ... | nothing = refl
    ... | just r with focusAt o r | focusAt o (mapVal fun r) | focusAt-map fun o r
    ... | nothing | nothing | _ = refl
    ... | just (_ , k) | just _ | eo , ek =
      cong₂ (λ old H → T.ok old (T.mem H (σ .S.next))) eo
        (insert-map (mapVal fun) (σ .S.heap) a (k w) ∙ cong (insert (mapMem σ .T.heap) a) (ek w))

    -- 機械の値の形で分岐する計算は、どの枝の続きも写しと交換するなら、写しと交換する。

    map-matchInt : ∀ {f f'} (w : Val[ A .Int ]) → (∀ n → Commutes k (f n) (f' (fun n))) →
      Commutes k (S.matchInt w f) (T.matchInt (mapVal fun w) f')
    map-matchInt (int n) H = H n
    map-matchInt (pair _ _) _ = map-fail
    map-matchInt (inl _) _ = map-fail
    map-matchInt (inr _) _ = map-fail
    map-matchInt (addr _) _ = map-fail

    map-matchPair : ∀ {f f'} (w : Val[ A .Int ]) →
      (∀ w₁ w₂ → Commutes k (f w₁ w₂) (f' (mapVal fun w₁) (mapVal fun w₂))) →
      Commutes k (S.matchPair w f) (T.matchPair (mapVal fun w) f')
    map-matchPair (int _) _ = map-fail
    map-matchPair (pair w₁ w₂) H = H w₁ w₂
    map-matchPair (inl _) _ = map-fail
    map-matchPair (inr _) _ = map-fail
    map-matchPair (addr _) _ = map-fail

    map-matchSum : ∀ {f₁ f₁' f₂ f₂'} (w : Val[ A .Int ]) →
      (∀ w → Commutes k (f₁ w) (f₁' (mapVal fun w))) →
      (∀ w → Commutes k (f₂ w) (f₂' (mapVal fun w))) →
      Commutes k (S.matchSum w f₁ f₂) (T.matchSum (mapVal fun w) f₁' f₂')
    map-matchSum (int _) _ _ = map-fail
    map-matchSum (pair _ _) _ _ = map-fail
    map-matchSum (inl w) H₁ _ = H₁ w
    map-matchSum (inr w) _ H₂ = H₂ w
    map-matchSum (addr _) _ _ = map-fail

    map-matchAddr : ∀ {f f'} (w : Val[ A .Int ]) → (∀ a → Commutes k (f a) (f' a)) →
      Commutes k (S.matchAddr w f) (T.matchAddr (mapVal fun w) f')
    map-matchAddr (int _) _ = map-fail
    map-matchAddr (pair _ _) _ = map-fail
    map-matchAddr (inl _) _ = map-fail
    map-matchAddr (inr _) _ = map-fail
    map-matchAddr (addr a) H = H a

  -- 項の実行は、写しと交換する。項に型が付く必要はない。
  run-map : (e : Tm) (ρ : List Val[ A .Int ]) →
    Commutes (mapVal fun) (S.run e ρ) (T.run e (map (mapVal fun) ρ))

  -- 借りた場所を使う手続きの実行も、写しと交換する。
  runCmd-map : (c : Cmd) (p : Place) (ρ : List Val[ A .Int ]) →
    Commutes (mapVal fun) (S.runCmd c p ρ) (T.runCmd c p (map (mapVal fun) ρ))

  run-map (var i) [] = map-fail
  run-map (var zero) (_ ∷ _) = map-pure refl
  run-map (var (suc i)) (_ ∷ ρ) = run-map (var i) ρ
  run-map (lit n) ρ = map-pure (cong int (fun-const n))
  run-map (binop op e₁ e₂) ρ =
    map-bind (run-map e₁ ρ) λ w₁ → map-bind (run-map e₂ ρ) λ w₂ →
      map-matchInt w₁ λ x → map-matchInt w₂ λ y → map-pure (cong int (fun-apply op x y))
  run-map (pair e₁ e₂) ρ =
    map-bind (run-map e₁ ρ) λ _ → map-bind (run-map e₂ ρ) λ _ → map-pure refl
  run-map (letPair e₁ e₂) ρ =
    map-bind (run-map e₁ ρ) λ w → map-matchPair w λ w₁ w₂ → run-map e₂ (w₂ ∷ w₁ ∷ ρ)
  run-map (inl e) ρ = map-bind (run-map e ρ) λ _ → map-pure refl
  run-map (inr e) ρ = map-bind (run-map e ρ) λ _ → map-pure refl
  run-map (case e e₁ e₂) ρ =
    map-bind (run-map e ρ) λ w →
      map-matchSum w (λ w → run-map e₁ (w ∷ ρ)) (λ w → run-map e₂ (w ∷ ρ))
  run-map (letIn e₁ e₂) ρ = map-bind (run-map e₁ ρ) λ w → run-map e₂ (w ∷ ρ)
  run-map (alloc e) ρ =
    map-bind (run-map e ρ) λ w → map-bind (map-alloc w) λ a → map-pure {a = addr a} refl
  run-map (free e) ρ = map-bind (run-map e ρ) λ w → map-matchAddr w map-free
  run-map (replace e₁ e₂) ρ =
    map-bind (run-map e₁ ρ) λ w₁ → map-bind (run-map e₂ ρ) λ w₂ →
      map-matchAddr w₁ λ a → map-bind (map-swap (a , []) w₂) λ _ → map-pure refl
  run-map (borrow e c) ρ =
    map-bind (run-map e ρ) λ w →
      map-matchAddr w λ a → map-bind (runCmd-map c (a , []) ρ) λ _ → map-pure refl

  runCmd-map (exchange e) p ρ = map-bind (run-map e ρ) λ w → map-swap p w
  runCmd-map (ret e) _ ρ = run-map e ρ
  runCmd-map (seq c₁ c₂) p ρ = map-bind (runCmd-map c₁ p ρ) λ w → runCmd-map c₂ p (w ∷ ρ)
  runCmd-map (onFst c) (a , o) ρ = runCmd-map c (a , π₁ ∷ o) ρ
  runCmd-map (onSnd c) (a , o) ρ = runCmd-map c (a , π₂ ∷ o) ρ
  runCmd-map (onOwn c) p ρ =
    map-bind (map-load p) λ w → map-matchAddr w λ a → runCmd-map c (a , []) ρ
  runCmd-map (onSum c₁ c₂) (a , o) ρ =
    map-bind (map-load (a , o)) λ w →
      map-matchSum w (λ _ → runCmd-map c₁ (a , ι₁ ∷ o) ρ) (λ _ → runCmd-map c₂ (a , ι₂ ∷ o) ρ)

  -- 表現を作る計算と、純粋な値を読み取る計算も、写しと交換する。
  private
    layout-map : (τ : Ty) (v : ⟦ τ ⟧[ A .Int ]) →
      Commutes (mapVal fun) (layout A τ v) (layout B τ (mapPure τ fun v))
    layout-map u64 _ = map-pure refl
    layout-map (prod a b) (x , y) =
      map-bind (layout-map a x) λ _ → map-bind (layout-map b y) λ _ → map-pure refl
    layout-map (sum a b) (inl x) = map-bind (layout-map a x) λ _ → map-pure refl
    layout-map (sum a b) (inr y) = map-bind (layout-map b y) λ _ → map-pure refl
    layout-map (own a) x =
      map-bind (layout-map a x) λ w → map-bind (map-alloc w) λ a → map-pure {a = addr a} refl

    collect-map : (τ : Ty) (w : Val[ A .Int ]) →
      Commutes (mapPure τ fun) (collect A τ w) (collect B τ (mapVal fun w))
    collect-map u64 w = map-matchInt w λ _ → map-pure refl
    collect-map (prod a b) w =
      map-matchPair w λ w₁ w₂ →
        map-bind (collect-map a w₁) λ _ → map-bind (collect-map b w₂) λ _ → map-pure refl
    collect-map (sum a b) w =
      map-matchSum w (λ w → map-bind (collect-map a w) λ _ → map-pure refl)
        (λ w → map-bind (collect-map b w) λ _ → map-pure refl)
    collect-map (own a) w = map-bind (map-matchAddr w map-free) (collect-map a)

    result-map : (r : S.Res C) → map-Maybe k (result A r) ≡ result B (mapRes k r)
    result-map (S.ok _ _) = refl
    result-map (S.error _) = refl

  -- 入力の純粋な値から出力の純粋な値までの全体も、写しと交換する。
  observe-map : (σ τ : Ty) (e : Tm) (v : ⟦ σ ⟧[ A .Int ]) →
    map-Maybe (mapPure τ fun) (observe A σ τ e v) ≡ observe B σ τ e (mapPure σ fun v)
  observe-map σ τ e v =
    result-map _ ∙
      cong (result B)
        (map-bind (layout-map σ v) (λ w → map-bind (run-map e (w ∷ [])) (collect-map τ)) .eq S.init)

open SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Adequacy L using (fundamental; triple-free-own)

-- 配置は、領域を `cells τ v` 個だけ確保して、`v` の表現を作る。
layout-triple : (τ : Ty) (v : ⟦ τ ⟧) → CountedTriple (cells τ v) emp (layout word64 τ v) (R τ v)
layout-triple u64 _ = triple-pure u64
layout-triple (prod a b) (x , y) =
  triple-bind₂ emp-sep⁻ (layout-triple a x) (layout-triple b y) λ _ _ → triple-pure prod
layout-triple (sum a b) (inl x) = triple-then (layout-triple a x) λ _ → triple-pure inl
layout-triple (sum a b) (inr y) = triple-then (layout-triple b y) λ _ → triple-pure inr
layout-triple (own a) x =
  triple-count (+-comm (cells a x) 1)
    (triple-bind (layout-triple a x) λ w →
      triple-bind-frame emp-sep⁻ (triple-alloc w) λ _ → triple-pure own)

-- 読み取りは、`v` の表現を消費して `v` を返す。
collect-triple : (τ : Ty) {v : ⟦ τ ⟧} (w : Val) →
  CountedTriple 0 (R τ v w) (collect word64 τ w) (λ x → ⌜ x ≡ v ⌝)
collect-triple u64 _ .spec _ f s (u64 ε) hd hv = _ , ∅ , s , refl , hd , hv , lift refl , refl
collect-triple (prod a b) _ .spec h f s (prod r) =
  triple-bind₂ (λ r → r) (collect-triple a _) (collect-triple b _)
    (λ _ _ → triple-pure λ { (sep _ (lift p) (lift q)) → lift (cong₂ _,_ p q) }) .spec h f s r
collect-triple (sum a b) _ .spec h f s (inl r) =
  triple-then (collect-triple a _) (λ _ → triple-pure λ { (lift p) → lift (cong inl p) })
    .spec h f s r
collect-triple (sum a b) _ .spec h f s (inr r) =
  triple-then (collect-triple b _) (λ _ → triple-pure λ { (lift p) → lift (cong inr p) })
    .spec h f s r
collect-triple (own a) w = triple-bind (triple-free-own w) (collect-triple a)

-- 項 `e` は、純粋な関数 `f` を計算する。
-- `v` を表すどの入力からも、フレームを保ち、何も漏らさずに、`f v` を表す結果を作る。
Computes : (σ τ : Ty) → Tm → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
Computes σ τ e f = (v : ⟦ σ ⟧) (w : Val) → Triple (R σ v w) (run e (w ∷ [])) (R τ (f v))

private
  -- 確保の回数を数えない三つ組の逐次合成。
  bind : {P : HProp Val} {Q : C → HProp Val} {S : D → HProp Val} {m : M C} {g : C → M D} →
    Triple P m Q → (∀ a → Triple (Q a) (g a) S) → Triple P (m M.>>= g) S
  bind {g = g} hm hg .spec h f s hP hd hv =
    let (a , h₁ , s₁ , e₁ , hd₁ , hv₁ , hQ) = hm .spec h f s hP hd hv
        (b , h₂ , s₂ , e₂ , r) = hg a .spec h₁ f s₁ hQ hd₁ hv₁
    in b , h₂ , s₂ , cong (λ r → M.bindRes r g) e₁ ∙ e₂ , r

  -- 写した値があれば、もとの値もある。
  map-just : (g : C → D) (x : Maybe C) {d : D} → map-Maybe g x ≡ just d → Σ[ c ∈ C ] x ≡ just c
  map-just g (just c) _ = c , refl
  map-just g nothing p = ⊥.rec (¬nothing≡just p)

  -- `f` を計算する項を `v` から動かすと、`f v` を読み取って終わる。
  observe-computes : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Computes σ τ e f → (v : ⟦ σ ⟧) →
    observe word64 σ τ e v ≡ just (f v)
  observe-computes {σ = σ} {τ = τ} he v
    with bind (forget (layout-triple σ v))
           (λ w → bind (he v w) (λ w' → forget (collect-triple τ w')))
           .spec ∅ ∅ start ε (disjoint-empty-left ∅) start-valid
  ... | _ , _ , _ , e , _ , _ , lift p = cong (result word64) e ∙ cong just p

-- 項が計算する関数は、形ごとに一様である。
computes-uniform : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → Computes σ τ e f → Uniform σ τ f
computes-uniform {σ = σ} {τ = τ} {e = e} {f = f} he =
  (λ s → output s .fst) , λ v → cong f (sym (plug-ints σ v)) ∙ agree (shape σ v) (ints σ v)
  where
  -- 入力の機械整数を変数に置き換えて動かした結果。
  symbolic : (s : Shape σ) → Maybe ⟦ τ ⟧[ Expr (Pos σ s) ]
  symbolic s = observe (expr (Pos σ s)) σ τ e (plug σ s var)

  -- 変数に `ι` で機械整数を割り当てると、その機械整数を持つ入力から動かした結果に移る。
  assigned : (s : Shape σ) (ι : Pos σ s → Word64) →
    map-Maybe (mapPure τ (value ι)) (symbolic s) ≡ just (f (plug σ s ι))
  assigned s ι =
    Naturality.observe-map (extend word64 ι) σ τ e (plug σ s var) ∙
      cong (observe word64 σ τ e) (mapPure-plug σ s (value ι) var) ∙
      observe-computes {e = e} he (plug σ s ι)

  -- 変数を置いて動かしても、エラーは起きない。
  -- どの変数にも `0` を割り当てた実行で、エラーが起きないからである。
  output : (s : Shape σ) → Σ[ y ∈ ⟦ τ ⟧[ Expr (Pos σ s) ] ] symbolic s ≡ just y
  output s = map-just _ (symbolic s) (assigned s λ _ → fromℕ 0)

  -- 出力の式の変数に `ι` で機械整数を割り当てると、その機械整数を持つ入力での `f` の値になる。
  agree : (s : Shape σ) (ι : Pos σ s → Word64) →
    f (plug σ s ι) ≡ mapPure τ (value ι) (output s .fst)
  agree s ι = just-inj _ _ (sym (assigned s ι) ∙ cong (map-Maybe _) (output s .snd))

-- 型の付いた項は、導出の純粋な意味を計算する。
denote-computes : (d : HasType (σ ∷ []) (true ∷ []) e τ) → Computes σ τ e (λ v → denote d (v , tt))
denote-computes d v w =
  forget (triple-conseq sep-emp⁻ (fundamental d (v , tt) (w ∷ [])) (λ _ r → r))

-- 型の付いた項の純粋な意味は、形ごとに一様である。
denote-uniform : (d : HasType (σ ∷ []) (true ∷ []) e τ) → Uniform σ τ (λ v → denote d (v , tt))
denote-uniform {e = e} d = computes-uniform {e = e} (denote-computes d)
