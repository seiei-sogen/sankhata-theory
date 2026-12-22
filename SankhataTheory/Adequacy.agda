-- 適合性
--
-- 型の付いた項を機械で動かすと、メモリエラーを起こさずに停止し、結果が純粋な意味の値を表す。
module SankhataTheory.Adequacy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using ()
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Machine
open import SankhataTheory.Triple
open import SankhataTheory.Rep

private variable
  A : Type
  a b τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  F : HProp Val
  Q : A → HProp Val

-- 機械整数を表す二つの値に、二項演算を行う。
triple-binop : ∀ {op v₁ v₂} (w₁ w₂ : Val) →
  Triple (R u64 v₁ w₁ ∗ R u64 v₂ w₂)
    (matchInt w₁ λ x → matchInt w₂ λ y → M.pure (int (eval op x y)))
    (R u64 (eval op v₁ v₂))
triple-binop _ _ .spec _ f n (sep _ (u64 ε) (u64 ε)) hd hn = _ , ∅ , n , refl , hd , hn , u64 ε

-- 対を表す値を分解する。
triple-matchPair : ∀ {x y} {k : Val → Val → M A} (w : Val) →
  (∀ w₁ w₂ → Triple (R b y w₂ ∗ R a x w₁ ∗ F) (k w₁ w₂) Q) →
  Triple (R (prod a b) (x , y) w ∗ F) (matchPair w k) Q
triple-matchPair _ H .spec _ f n (sep d (prod r) hF) =
  H _ _ .spec _ f n (sep-assoc (sep-mono sep-comm (λ x → x) (sep d r hF)))

-- 和を表す値で分岐する。
triple-matchSum : {Q : ⟦ a ⟧ ⊎ ⟦ b ⟧ → A → HProp Val} {k₁ k₂ : Val → M A} (v : ⟦ a ⟧ ⊎ ⟦ b ⟧)
  (w : Val) → (∀ x w' → Triple (R a x w' ∗ F) (k₁ w') (Q (inl x))) →
  (∀ y w' → Triple (R b y w' ∗ F) (k₂ w') (Q (inr y))) →
  Triple (R (sum a b) v w ∗ F) (matchSum w k₁ k₂) (Q v)
triple-matchSum _ _ H₁ H₂ .spec _ f n (sep d (inl r) hF) = H₁ _ _ .spec _ f n (sep d r hF)
triple-matchSum _ _ H₁ H₂ .spec _ f n (sep d (inr r) hF) = H₂ _ _ .spec _ f n (sep d r hF)

-- `own` を表す値から、アドレスと領域を取り出す。
triple-matchAddr : ∀ {v} {k : Addr → M A} (w : Val) →
  (∀ p w' → Triple ((p ↦ w' ∗ R a v w') ∗ F) (k p) Q) →
  Triple (R (own a) v w ∗ F) (matchAddr w k) Q
triple-matchAddr _ H .spec _ f n (sep d (own r) hF) = H _ _ .spec _ f n (sep d r hF)

-- `own` を表す値を解放すると、中身を表す値が残る。
triple-free-own : ∀ {v} (w : Val) → Triple (R (own a) v w) (matchAddr w M.free) (R a v)
triple-free-own {a = a} {v = v} _ .spec h f n (own {w = w'} {p = p} r) =
  triple-conseq (λ x → x) (triple-frame (R a v w') (triple-free p w'))
    (λ c q → let (e , hR) = lift-sep q in subst (λ c → R a v c _) (sym e) hR) .spec h f n r

-- 書き換えたあとの断片は、新しい中身を持つ `own` の値と、古い中身との対を表す。
replace-post : ∀ {v₁ v₂ p c old w₂} →
  (⌜ c ≡ old ⌝ ∗ p ↦ w₂) ∗ R τ v₁ old ∗ R τ v₂ w₂ ⊢ R (prod (own τ) τ) (v₂ , v₁) (pair (addr p) c)
replace-post {τ = τ} {v₁ = v₁} q =
  let (e , q') = lift-sep (sep-assoc q) in
  prod (sep-mono (λ r → own r) (λ r → subst (λ c → R τ v₁ c _) (sym e) r)
    (sep-assoc⁻ (sep-mono (λ x → x) sep-comm q')))

-- 論理関係の基本補題。適合性を三つ組で述べたものである。
-- 型の付いた項の実行は、環境の断片を消費して、純粋な意味の値を表す結果を作る。
fundamental : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  Triple (REnv Δ u γ ρ) (run e ρ) (R τ (denote d γ))
fundamental (var {i = i} x) γ ρ .spec h f n hP hd hn =
  let (w , e , r) = REnv-var x hP in
  w , h , n , cong (λ o → Maybe.rec (M.fail stuck) M.pure o (mem (h ∪ f) n)) e , hd , hn , r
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
fundamental (inl d) γ ρ = triple-bind (fundamental d γ ρ) λ _ → triple-pure λ r → inl r
fundamental (inr d) γ ρ = triple-bind (fundamental d γ ρ) λ _ → triple-pure λ r → inr r
fundamental {τ = τ} (case s d d₁ d₂) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d γ ρ) λ w →
    triple-matchSum
      {Q = λ v → R τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v)}
      (denote d γ) w
      (λ x w' → fundamental d₁ (x , γ) (w' ∷ ρ)) (λ y w' → fundamental d₂ (y , γ) (w' ∷ ρ))
fundamental (letIn s d₁ d₂) γ ρ =
  triple-bind-frame (REnv-split s) (fundamental d₁ γ ρ) λ w →
    fundamental d₂ (denote d₁ γ , γ) (w ∷ ρ)
fundamental (alloc d) γ ρ =
  triple-bind (fundamental d γ ρ) λ w →
    triple-bind-frame emp-sep⁻ (triple-alloc w) λ _ → triple-pure λ r → own r
fundamental (free d) γ ρ = triple-bind (fundamental d γ ρ) triple-free-own
fundamental (replace s d₁ d₂) γ ρ =
  triple-bind₂ (REnv-split s) (fundamental d₁ γ ρ) (fundamental d₂ γ ρ) λ w₁ w₂ →
    triple-matchAddr w₁ λ p old →
      triple-bind-frame sep-assoc (triple-swap p old w₂) λ _ → triple-pure replace-post

-- 適合性。README の主定理である。
--
-- 項 `e` に型が付き、環境 `ρ` がヒープの断片 `h` を所有して純粋な値の環境 `γ` を表すとする。
-- このとき、`h` と交わらないどんな断片 `f` に対しても、機械は `(e, ρ, h ∪ f)` から始めて
-- メモリエラーを起こさずに停止する。
-- 停止したときの状態 `(w, h' ∪ f)` は `R τ (⟦e⟧ γ) w h'` を満たす。
-- `⟦e⟧` は、型付けの導出 `d` の純粋な意味 `denote d` である。
--
-- 機械は全域関数 `run` なので、停止は `run` が値を返すことに含まれる。
-- エラーを起こさないことは、その値が `ok` であることで表す。
--
-- `n` は機械が次に確保するアドレスである。
-- README の文にない仮定は、`h ∪ f` が `n` 以上のアドレスを使っていないことだけである。
-- `init` から始める実行は、この仮定を満たす。
adequacy : (d : HasType Δ u e τ) {γ : Env Δ} {ρ : List Val} {h : Heap Val} → REnv Δ u γ ρ h →
  (f : Heap Val) → Disjoint h f → (n : Addr) → Fresh (h ∪ f) n →
  Σ[ w ∈ Val ] Σ[ h' ∈ Heap Val ] Σ[ n' ∈ Addr ]
    (run e ρ (mem (h ∪ f) n) ≡ ok w (mem (h' ∪ f) n')) × Disjoint h' f × Fresh (h' ∪ f) n' ×
      R τ (denote d γ) w h'
adequacy d {γ} {ρ} {h} hR f hf n hn = fundamental d γ ρ .spec h f n hR hf hn

-- 閉じたプログラムの適合性。
-- 空の環境と空のヒープから始めると、機械はメモリエラーを起こさずに停止する。
-- 残るヒープは、結果が所有する断片だけである。
adequacy-closed : (d : HasType [] [] e τ) →
  Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ n ∈ Addr ]
    (run e [] init ≡ ok w (mem h n)) × R τ (denote d tt) w h
adequacy-closed d =
  let (w , h , n , e , _ , _ , r) =
        adequacy d {γ = tt} {ρ = []} ε ∅ (disjoint-empty-left ∅) 0 (fresh-empty 0)
  in w , h , n , e ∙ cong (λ H → ok w (mem H n)) (union-empty h) , r

-- 結果の型が機械整数である閉じたプログラムの適合性。
-- 結果は純粋な意味の値に等しく、ヒープは空に戻る。
adequacy-closed-u64 : (d : HasType [] [] e u64) →
  Σ[ n ∈ Addr ] run e [] init ≡ ok (int (denote d tt)) (mem ∅ n)
adequacy-closed-u64 d with adequacy-closed d
... | _ , _ , n , e , u64 ε = n , e
