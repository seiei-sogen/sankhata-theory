-- 適合性
--
-- 型の付いた項を機械で動かすと、メモリエラーを起こさずに停止し、結果が純粋な意味の値を表す。
-- 確保の回数は、型付けの導出と純粋な値だけで決まる。
-- 割り当て器 `L` は何でもよい。解放したアドレスを再利用してもしなくてもよい。
open import SankhataTheory.Allocator

module SankhataTheory.Adequacy (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using ()
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-comm)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L

open Allocator L

private variable
  A : Type
  a b σ τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  c : Cmd
  k : ℕ
  o : Offset
  C : Val → Val
  E : HProp Val
  Q : A → HProp Val

-- 機械整数を表す二つの値に、二項演算を行う。
triple-binop : ∀ {op v₁ v₂} (w₁ w₂ : Val) →
  CountedTriple 0 (R u64 v₁ w₁ ∗ R u64 v₂ w₂)
    (matchInt w₁ λ x → matchInt w₂ λ y → M.pure (int (eval op x y)))
    (R u64 (eval op v₁ v₂))
triple-binop _ _ .spec _ f s (sep _ (u64 ε) (u64 ε)) hd hv =
  _ , ∅ , s , refl , hd , hv , u64 ε , refl

-- 対を表す値を分解する。
triple-matchPair : ∀ {x y} {g : Val → Val → M A} (w : Val) →
  (∀ w₁ w₂ → CountedTriple k (R b y w₂ ∗ R a x w₁ ∗ E) (g w₁ w₂) Q) →
  CountedTriple k (R (prod a b) (x , y) w ∗ E) (matchPair w g) Q
triple-matchPair _ H .spec _ f s (sep d (prod r) hE) =
  H _ _ .spec _ f s (sep-assoc (sep-mono sep-comm (λ x → x) (sep d r hE)))

-- 和を表す値で分岐する。
triple-matchSum : {Q : ⟦ a ⟧ ⊎ ⟦ b ⟧ → A → HProp Val} {k : ⟦ a ⟧ ⊎ ⟦ b ⟧ → ℕ} {g₁ g₂ : Val → M A}
  (v : ⟦ a ⟧ ⊎ ⟦ b ⟧) (w : Val) →
  (∀ x w' → CountedTriple (k (inl x)) (R a x w' ∗ E) (g₁ w') (Q (inl x))) →
  (∀ y w' → CountedTriple (k (inr y)) (R b y w' ∗ E) (g₂ w') (Q (inr y))) →
  CountedTriple (k v) (R (sum a b) v w ∗ E) (matchSum w g₁ g₂) (Q v)
triple-matchSum _ _ H₁ H₂ .spec _ f s (sep d (inl r) hE) = H₁ _ _ .spec _ f s (sep d r hE)
triple-matchSum _ _ H₁ H₂ .spec _ f s (sep d (inr r) hE) = H₂ _ _ .spec _ f s (sep d r hE)

-- `own` を表す値から、アドレスと領域を取り出す。
triple-matchAddr : ∀ {v} {g : Addr → M A} (w : Val) →
  (∀ p → CountedTriple k (At p (λ w → w) a v ∗ E) (g p) Q) →
  CountedTriple k (R (own a) v w ∗ E) (matchAddr w g) Q
triple-matchAddr _ H .spec _ f s (sep d (own r) hE) = H _ .spec _ f s (sep d (_ , r) hE)

-- `own` を表す値を解放すると、中身を表す値が残る。
triple-free-own : ∀ {v} (w : Val) → CountedTriple 0 (R (own a) v w) (matchAddr w M.free) (R a v)
triple-free-own {a = a} {v = v} _ .spec h f s (own {w = w'} {p = p} r) =
  triple-conseq (λ x → x) (triple-frame (R a v w') (triple-free p w'))
    (λ c q → let (e , hR) = lift-sep q in subst (λ c → R a v c _) (sym e) hR) .spec h f s r

-- 場所にある値を読む。読んだ値は、場所にある値そのものである。
triple-load-at : (C : Val → Val) → Hole o C → (p : Addr) → ∀ {x} →
  CountedTriple 0 (At p C a x) (M.load (p , o)) (λ r → p ↦ C r ∗ R a x r)
triple-load-at {a = a} C hC p {x} .spec h f s (w , q) =
  triple-conseq (λ z → z) (triple-frame (R a x w) (triple-load C hC p w))
    (λ r q' → let (e , q'') = lift-sep (sep-assoc q') in
      subst (λ c → (p ↦ C c ∗ R a x c) _) (sym e) q'') .spec h f s q

-- 場所にある値を、`v` を表す値に書き換える。古い値が、もとの純粋な値 `x` を表して返る。
triple-swap-at : (C : Val → Val) → Hole o C → (p : Addr) (w' : Val) → ∀ {x v} →
  CountedTriple 0 (At p C b x ∗ R a v w') (M.swap (p , o) w') (λ r → At p C a v ∗ R b x r)
triple-swap-at {b = b} C hC p w' {x} .spec h f s (sep d (w , q) r) =
  triple-conseq sep-assoc (triple-frame _ (triple-swap C hC p w w'))
    (λ c q' → let (e , q'') = lift-sep (sep-assoc q') in
      sep-mono (λ z → w' , z) (λ r → subst (λ c → R b x c _) (sym e) r)
        (sep-assoc⁻ (sep-mono (λ z → z) sep-comm q''))) .spec h f s (sep d q r)

-- 論理関係の基本補題。適合性を三つ組で述べたものである。
-- 型の付いた項の実行は、環境の断片を消費して、純粋な意味の値を表す結果を作る。
-- 確保の回数は `allocs d γ` である。
fundamental : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  CountedTriple (allocs d γ) (REnv Δ u γ ρ) (run e ρ) (R τ (denote d γ))

-- 借りた場所を使う手続きの基本補題。
-- 手続きは、場所にある純粋な値 `x` を `act d x γ` の第一成分に書き換え、第二成分を表す結果を作る。
fundamentalCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) (ρ : List Val) (p : Addr)
  (C : Val → Val) → Hole o C →
  CountedTriple (costCmd 1 0 d x γ) (At p C a x ∗ REnv Δ u γ ρ) (runCmd c (p , o) ρ)
    (λ r → At p C a (act d x γ .fst) ∗ R τ (act d x γ .snd) r)

fundamental (var {i = i} x) γ ρ .spec h f s hP hd hv =
  let (w , e , r) = REnv-var x hP in
  w , h , s , cong (λ o → Maybe.rec (M.fail stuck) M.pure o (mem (h ∪ f) s)) e , hd , hv , r , refl
fundamental (lit d) γ ρ = triple-pure λ hP → u64 (REnv-discard d hP)
fundamental (binop {op = op} s d₁ d₂) γ ρ =
  triple-bind₂ (REnv-split s) (fundamental d₁ γ ρ) (fundamental d₂ γ ρ) (triple-binop {op = op})
fundamental (pair s d₁ d₂) γ ρ =
  triple-bind₂ (REnv-split s) (fundamental d₁ γ ρ) (fundamental d₂ γ ρ) λ _ _ →
    triple-pure λ r → prod r
fundamental (letPair s d₁ d₂) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d₁ γ ρ) λ w →
    triple-matchPair w λ w₁ w₂ →
      fundamental d₂ (denote d₁ γ .snd , denote d₁ γ .fst , γ) (w₂ ∷ w₁ ∷ ρ)
fundamental (inl d) γ ρ = triple-then (fundamental d γ ρ) λ _ → triple-pure λ r → inl r
fundamental (inr d) γ ρ = triple-then (fundamental d γ ρ) λ _ → triple-pure λ r → inr r
fundamental {τ = τ} (case s d d₁ d₂) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d γ ρ) λ w →
    triple-matchSum
      {Q = λ v → R τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v)}
      {k = ⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ))}
      (denote d γ) w
      (λ x w' → fundamental d₁ (x , γ) (w' ∷ ρ)) (λ y w' → fundamental d₂ (y , γ) (w' ∷ ρ))
fundamental (letIn s d₁ d₂) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d₁ γ ρ) λ w →
    fundamental d₂ (denote d₁ γ , γ) (w ∷ ρ)
fundamental (alloc d) γ ρ =
  triple-count (+-comm (allocs d γ) 1)
    (triple-bind (fundamental d γ ρ) λ w →
      triple-bind-frame emp-sep⁻ (triple-alloc w) λ _ → triple-pure λ r → own r)
fundamental (free d) γ ρ = triple-then (fundamental d γ ρ) triple-free-own
fundamental (replace s d₁ d₂) γ ρ =
  triple-bind₂ (REnv-split s) (fundamental d₁ γ ρ) (fundamental d₂ γ ρ) λ w₁ w₂ →
    triple-matchAddr w₁ λ p →
      triple-then (triple-swap-at (λ w → w) hole-root p w₂) λ _ →
        triple-pure λ r → prod (sep-mono own-at (λ z → z) r)
fundamental (borrow s d c) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d γ ρ) λ w →
    triple-matchAddr w λ p →
      triple-then (fundamentalCmd c (denote d γ) γ ρ p (λ w → w) hole-root) λ _ →
        triple-pure λ r → prod (sep-mono own-at (λ z → z) r)

fundamentalCmd (exchange d) x γ ρ p C hC =
  triple-count (+-zero _)
    (triple-bind-frame sep-comm (fundamental d γ ρ) λ w →
      triple-conseq sep-comm (triple-swap-at C hC p w) (λ _ r → r))
fundamentalCmd (ret d) x γ ρ p C hC =
  triple-conseq sep-comm (triple-frame _ (fundamental d γ ρ)) (λ _ → sep-comm)
fundamentalCmd (seq s c₁ c₂) x γ ρ p C hC =
  triple-bind-frame (λ r → sep-assoc⁻ (sep-mono (λ z → z) (REnv-split s) r))
    (fundamentalCmd c₁ x γ ρ p C hC) λ w →
      triple-conseq sep-assoc
        (fundamentalCmd c₂ (act c₁ x γ .fst) (act c₁ x γ .snd , γ) (w ∷ ρ) p C hC) (λ _ r → r)
fundamentalCmd (onFst c) (x , y) γ ρ p C hC
    .spec h f s (sep d (_ , sep d' z (prod {w₁ = w₁} {w₂ = w₂} r)) hE) =
  triple-lend {G = λ x → At p C _ (x , y)} (lend-fst C w₁ w₂)
    (fundamentalCmd c x γ ρ p _ (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC))
    .spec h f s (sep d (sep d' z r) hE)
fundamentalCmd (onSnd c) (x , y) γ ρ p C hC
    .spec h f s (sep d (_ , sep d' z (prod {w₁ = w₁} {w₂ = w₂} r)) hE) =
  triple-lend {G = λ y → At p C _ (x , y)} (lend-snd C w₁ w₂)
    (fundamentalCmd c y γ ρ p _ (hole-part C π₂ (pair w₁) (λ _ → refl) hC))
    .spec h f s (sep d (sep d' z r) hE)
fundamentalCmd {Δ = Δ} {u = u} (onOwn {a = a} {c = c} {τ = τ} d) x γ ρ p C hC =
  triple-bind (triple-frame _ (triple-load-at C hC p)) go
  where
  go : (w : Val) →
    CountedTriple (costCmd 1 0 d x γ) ((p ↦ C w ∗ R (own a) x w) ∗ REnv Δ u γ ρ)
      (matchAddr w λ q → runCmd c (q , []) ρ)
      (λ r → At p C (own a) (act d x γ .fst) ∗ R τ (act d x γ .snd) r)
  go _ .spec h f s (sep dj (sep dj' z (own {w = w} {p = q} r)) hE) =
    triple-lend {G = At p C (own a)} (lend-own C q w) (fundamentalCmd d x γ ρ q (λ w → w) hole-root)
      .spec h f s (sep dj (sep dj' z r) hE)
fundamentalCmd {Δ = Δ} {u = u} {o = o}
    (onSum {a = a} {c₁ = c₁} {τ = τ} {b = b} {c₂ = c₂} d₁ d₂) v γ ρ p C hC =
  triple-bind (triple-frame _ (triple-load-at C hC p)) (go v)
  where
  go : (v : ⟦ sum a b ⟧) (w : Val) →
    CountedTriple (costCmd 1 0 (onSum d₁ d₂) v γ) ((p ↦ C w ∗ R (sum a b) v w) ∗ REnv Δ u γ ρ)
      (matchSum w (λ _ → runCmd c₁ (p , ι₁ ∷ o) ρ) (λ _ → runCmd c₂ (p , ι₂ ∷ o) ρ))
      (λ r → At p C (sum a b) (act (onSum d₁ d₂) v γ .fst) ∗ R τ (act (onSum d₁ d₂) v γ .snd) r)
  go (inl x) _ .spec h f s (sep dj (sep dj' z (inl {w = w} r)) hE) =
    triple-lend {G = λ x → At p C (sum a b) (inl x)} (lend-inl C w)
      (fundamentalCmd d₁ x γ ρ p _ (hole-part C ι₁ inl (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)
  go (inr y) _ .spec h f s (sep dj (sep dj' z (inr {w = w} r)) hE) =
    triple-lend {G = λ y → At p C (sum a b) (inr y)} (lend-inr C w)
      (fundamentalCmd d₂ y γ ρ p _ (hole-part C ι₂ inr (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)

-- 適合性。docs/scaffold.md の主定理である。
--
-- 項 `e` に型が付き、環境 `ρ` がヒープの断片 `h` を所有して純粋な値の環境 `γ` を表すとする。
-- このとき、`h` と交わらないどんな断片 `f` に対しても、機械は `(e, ρ, h ∪ f)` から始めて
-- メモリエラーを起こさずに停止する。
-- 停止したときの状態 `(w, h' ∪ f)` は `R τ (⟦e⟧ γ) w h'` を満たす。
-- `⟦e⟧` は、型付けの導出 `d` の純粋な意味 `denote d` である。
-- 確保の回数は `allocs d γ` で、機械の状態にも、割り当て器にもよらない。
--
-- 機械は全域関数 `run` なので、停止は `run` が値を返すことに含まれる。
-- エラーを起こさないことは、その値が `ok` であることで表す。
--
-- `s` は割り当て器の状態である。
-- 主定理の文にない仮定は、`s` が `h ∪ f` に合っていることだけである。
-- `init` から始める実行は、この仮定を満たす。
adequacy : (d : HasType Δ u e τ) {γ : Env Δ} {ρ : List Val} {h : Heap Val} → REnv Δ u γ ρ h →
  (f : Heap Val) → Disjoint h f → (s : State) → Valid (h ∪ f) s →
  Σ[ w ∈ Val ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
    (run e ρ (mem (h ∪ f) s) ≡ ok w (mem (h' ∪ f) s')) × Disjoint h' f × Valid (h' ∪ f) s' ×
      R τ (denote d γ) w h' × (count s' ≡ allocs d γ + count s)
adequacy d {γ} {ρ} {h} hR f hf s hv = fundamental d γ ρ .spec h f s hR hf hv

-- 閉じたプログラムの適合性。
-- 空の環境と空のヒープから始めると、機械はメモリエラーを起こさずに停止する。
-- 残るヒープは、結果が所有する断片だけである。
adequacy-closed : (d : HasType [] [] e τ) →
  Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s ∈ State ]
    (run e [] init ≡ ok w (mem h s)) × R τ (denote d tt) w h
adequacy-closed d =
  let (w , h , s , e , _ , _ , r , _) =
        adequacy d {γ = tt} {ρ = []} ε ∅ (disjoint-empty-left ∅) start start-valid
  in w , h , s , e ∙ cong (λ H → ok w (mem H s)) (union-empty h) , r

-- 結果の型が機械整数である閉じたプログラムの適合性。
-- 結果は純粋な意味の値に等しく、ヒープは空に戻る。
adequacy-closed-u64 : (d : HasType [] [] e u64) →
  Σ[ s ∈ State ] run e [] init ≡ ok (int (denote d tt)) (mem ∅ s)
adequacy-closed-u64 d with adequacy-closed d
... | _ , _ , s , e , u64 ε = s , e
