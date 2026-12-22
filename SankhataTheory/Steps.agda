-- 命令の実行回数
--
-- `Cells` の `cost` は、命令の値段の和を、型付けの導出の上で数える。
-- ここでは、同じ和を、機械の実行に沿って数える (`steps`)。
-- `steps` は、`run` と同じ順に項をたどる関数である。途中の値とメモリは、どれも機械が返したものを使う。
-- 数えるための機械を別に作ることはしない。
--
-- 命令の種類は、項と手続きの構文である (`Instr`)。命令の値段は、機械がその命令を始めるときに払う。
-- 時間は述べない。命令の値段は種類だけで決まり、値の大きさにもメモリの状態にもよらない。
--
-- 項に型が付き、環境がヒープの断片を所有して純粋な値の環境を表し、割り当て器の状態がヒープに
-- 合っているとする。環境が所有しない断片は、何でもよい。このとき、次のことを示す。
-- - 機械の実行に沿って数えた値段の和は、型付けの導出の上で数えた `cost` に等しい (`run-steps`)。
-- - 引数の型が `own` を含む呼び出しをすべて手で展開すると、その和は、動いた呼び出し一つにつき、
--   `letIn` 一つと変数一つの値段だけ減る。ほかの命令の回数は変わらない (`expand-steps`)。
--
-- 値段 `ω` は何でもよい。一種類の命令だけを 1、ほかを 0 とすれば、その種類の命令の実行回数になる。
-- 割り当て器 `L` も何でもよい。
open import SankhataTheory.Allocator

module SankhataTheory.Steps (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import Cubical.Data.Sigma using (_×_; _,_)
open import Cubical.Data.Sum using (inl; inr)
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
open import SankhataTheory.Adequacy L using (fundamental; fundamentalCmd; triple-load-at)
open import SankhataTheory.Inline using (expand; expand-same; calls)

open Allocator L

private variable
  A : Type
  a τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  c : Cmd
  i j k n : ℕ
  o : Offset
  h : Heap Val
  P P₁ E F : HProp Val
  Q : A → HProp Val
  m : M A
  g : Mem → ℕ

-- 計算の結果から先を数える。エラーで止まったあとは、何も動かないので 0 である。
after : Res A → (A → Mem → ℕ) → ℕ
after (ok a μ) k = k a μ
after (error _) _ = 0

-- 値の形で分岐して先を数える。形が合わなければ、機械は `stuck` で止まるので 0 である。
-- 順に、`matchPair`、`matchSum`、`matchAddr` に対応する。
ifPair : (Val → Val → Mem → ℕ) → Val → Mem → ℕ
ifPair k (pair w₁ w₂) = k w₁ w₂
ifPair _ _ _ = 0

ifSum : (Val → Mem → ℕ) → (Val → Mem → ℕ) → Val → Mem → ℕ
ifSum k₁ _ (inl w) = k₁ w
ifSum _ k₂ (inr w) = k₂ w
ifSum _ _ _ _ = 0

ifAddr : (Addr → Mem → ℕ) → Val → Mem → ℕ
ifAddr k (addr a) = k a
ifAddr _ _ _ = 0

-- `steps ω e ρ μ` は、環境 `ρ` とメモリ `μ` から項 `e` を動かす間に機械が始める命令の、値段の和である。
steps : Prices → Tm → List Val → Mem → ℕ

-- 借りた場所を使う手続きを動かす間に機械が始める命令の、値段の和。
stepsCmd : Prices → Cmd → Place → List Val → Mem → ℕ

steps ω (var _) _ _ = ω var
steps ω (lit _) _ _ = ω lit
steps ω (binop _ e₁ e₂) ρ μ =
  ω binop + (steps ω e₁ ρ μ + after (run e₁ ρ μ) λ _ → steps ω e₂ ρ)
steps ω (pair e₁ e₂) ρ μ =
  ω pair + (steps ω e₁ ρ μ + after (run e₁ ρ μ) λ _ → steps ω e₂ ρ)
steps ω (letPair e₁ e₂) ρ μ =
  ω letPair + (steps ω e₁ ρ μ +
    after (run e₁ ρ μ) (ifPair λ w₁ w₂ → steps ω e₂ (w₂ ∷ w₁ ∷ ρ)))
steps ω (inl e) ρ μ = ω inl + steps ω e ρ μ
steps ω (inr e) ρ μ = ω inr + steps ω e ρ μ
steps ω (case e e₁ e₂) ρ μ =
  ω case + (steps ω e ρ μ +
    after (run e ρ μ) (ifSum (λ w → steps ω e₁ (w ∷ ρ)) (λ w → steps ω e₂ (w ∷ ρ))))
steps ω (letIn e₁ e₂) ρ μ =
  ω letIn + (steps ω e₁ ρ μ + after (run e₁ ρ μ) λ w → steps ω e₂ (w ∷ ρ))
steps ω (alloc e) ρ μ = ω alloc + steps ω e ρ μ
steps ω (free e) ρ μ = ω free + steps ω e ρ μ
steps ω (replace e₁ e₂) ρ μ =
  ω replace + (steps ω e₁ ρ μ + after (run e₁ ρ μ) λ _ → steps ω e₂ ρ)
steps ω (borrow e c) ρ μ =
  ω borrow + (steps ω e ρ μ + after (run e ρ μ) (ifAddr λ a → stepsCmd ω c (a , []) ρ))

stepsCmd ω (exchange e) _ ρ μ = ω exchange + steps ω e ρ μ
stepsCmd ω (ret e) _ ρ μ = ω ret + steps ω e ρ μ
stepsCmd ω (seq c₁ c₂) p ρ μ =
  ω seq + (stepsCmd ω c₁ p ρ μ + after (runCmd c₁ p ρ μ) λ w → stepsCmd ω c₂ p (w ∷ ρ))
stepsCmd ω (onFst c) (a , o) ρ μ = ω onFst + stepsCmd ω c (a , π₁ ∷ o) ρ μ
stepsCmd ω (onSnd c) (a , o) ρ μ = ω onSnd + stepsCmd ω c (a , π₂ ∷ o) ρ μ
stepsCmd ω (onOwn c) p ρ μ =
  ω onOwn + after (M.load p μ) (ifAddr λ a → stepsCmd ω c (a , []) ρ)
stepsCmd ω (onSum c₁ c₂) (a , o) ρ μ =
  ω onSum + after (M.load (a , o) μ)
    (ifSum (λ _ → stepsCmd ω c₁ (a , ι₁ ∷ o) ρ) (λ _ → stepsCmd ω c₂ (a , ι₂ ∷ o) ρ))

private
  -- 断片 `h` にどんなフレームを足した状態から始めても、`g` はちょうど `k` を数える。
  -- `P ⊢ Costs k g` は、`P` を満たすどの断片から始めてもそうなることを言う。
  -- レコードで包むのは、`k` と `g` を型検査器が推論できるようにするためである。
  record Costs (k : ℕ) (g : Mem → ℕ) (h : Heap Val) : Type where
    field
      from : ∀ f s → Disjoint h f → Valid (h ∪ f) s → g (mem (h ∪ f) s) ≡ k

  open Costs

  -- 命令の値段を足す。
  pay : (n : ℕ) → Costs k g ⊢ Costs (n + k) (λ μ → n + g μ)
  pay n hg .from f s hd hv = cong (n +_) (hg .from f s hd hv)

  -- フレーム規則。使わない断片 `F` があっても、数は変わらない。
  costs-frame : (P ⊢ Costs k g) → F ∗ P ⊢ Costs k g
  costs-frame {g = g} hg r .from f s hd hv with sep-comm r
  ... | sep {h₁ = h₁} {h₂ = h₂} d p _ =
    let e = union-assoc h₁ h₂ f
        (d₁ , _) = disjoint-union-left-inv hd
    in cong (λ H → g (mem H s)) e ∙
         hg p .from (h₂ ∪ f) s (disjoint-union-right d d₁) (subst (λ H → Valid H s) e hv)

  -- 計算 `m` のあとを数える。あとの状態は、`m` の仕様から分かる。
  costs-after : {g : A → Mem → ℕ} → CountedTriple n P m Q → (∀ {x} → Q x ⊢ Costs k (g x)) →
    P ⊢ Costs k (λ μ → after (m μ) g)
  costs-after {g = g} hm hg p .from f s hd hv =
    let (_ , _ , s' , e , hd' , hv' , q , _) = hm .spec _ f s p hd hv
    in cong (λ r → after r g) e ∙ hg q .from f s' hd' hv'

  -- 逐次合成。`m` に `P₁` を渡し、残りの `F` を続きに渡す。
  costs-then : {g' : A → Mem → ℕ} → P ⊢ P₁ ∗ F → (P₁ ⊢ Costs i g) → CountedTriple n P₁ m Q →
    (∀ {x} → Q x ∗ F ⊢ Costs j (g' x)) → P ⊢ Costs (i + j) (λ μ → g μ + after (m μ) g')
  costs-then {F = F} hP hg hm hg' p .from f s hd hv = cong₂ _+_
    (costs-frame hg (sep-comm (hP p)) .from f s hd hv)
    (costs-after (triple-frame F hm) hg' (hP p) .from f s hd hv)

  -- 借用。場所の断片 `P` のうち、焦点の断片 `P₁` だけを使って数える。
  costs-lend : P ⊢ P₁ ∗ F → (P₁ ∗ E ⊢ Costs k g) → P ∗ E ⊢ Costs k g
  costs-lend hP hg r = costs-frame hg (sep-assoc (sep-mono (λ p → sep-comm (hP p)) (λ z → z) r))

  module _ (ω : Prices) where

    -- `fundamental` と同じ場合分けをする。部分項を動かしたあとの状態は、`fundamental` から分かる。
    costs-tm : (d : HasType Δ u e τ) {γ : Env Δ} {ρ : List Val} →
      REnv Δ u γ ρ ⊢ Costs (cost ω d γ) (steps ω e ρ)
    costs-cmd : (d : HasCmd Δ u a c τ) {x : ⟦ a ⟧} {γ : Env Δ} {ρ : List Val} {p : Addr}
      {C : Val → Val} → Hole o C →
      At p C a x ∗ REnv Δ u γ ρ ⊢ Costs (costCmd ω d x γ) (stepsCmd ω c (p , o) ρ)

    costs-tm (var _) _ .from _ _ _ _ = refl
    costs-tm (lit _) _ .from _ _ _ _ = refl
    costs-tm (binop s d₁ d₂) r = pay (ω binop)
      (costs-then (REnv-split s) (costs-tm d₁) (fundamental d₁ _ _) (costs-frame (costs-tm d₂)) r)
    costs-tm (pair s d₁ d₂) r = pay (ω pair)
      (costs-then (REnv-split s) (costs-tm d₁) (fundamental d₁ _ _) (costs-frame (costs-tm d₂)) r)
    costs-tm (letPair s d₁ d₂) r = pay (ω letPair)
      (costs-then (REnv-split s) (costs-tm d₁) (fundamental d₁ _ _)
        (λ { (sep dj (prod q) hE) →
          costs-tm d₂ (sep-assoc (sep-mono sep-comm (λ z → z) (sep dj q hE))) }) r)
    costs-tm (inl d) r = pay (ω inl) (costs-tm d r)
    costs-tm (inr d) r = pay (ω inr) (costs-tm d r)
    costs-tm (case s d d₁ d₂) {γ} {ρ} r with denote d γ | fundamental d γ ρ
    ... | inl _ | hm = pay (ω case) (costs-then (REnv-split s) (costs-tm d) hm
      (λ { (sep dj (inl q) hE) → costs-tm d₁ (sep dj q hE) }) r)
    ... | inr _ | hm = pay (ω case) (costs-then (REnv-split s) (costs-tm d) hm
      (λ { (sep dj (inr q) hE) → costs-tm d₂ (sep dj q hE) }) r)
    costs-tm (letIn s d₁ d₂) r = pay (ω letIn)
      (costs-then (REnv-split s) (costs-tm d₁) (fundamental d₁ _ _) (costs-tm d₂) r)
    costs-tm (alloc d) r = pay (ω alloc) (costs-tm d r)
    costs-tm (free d) r = pay (ω free) (costs-tm d r)
    costs-tm (replace s d₁ d₂) r = pay (ω replace)
      (costs-then (REnv-split s) (costs-tm d₁) (fundamental d₁ _ _) (costs-frame (costs-tm d₂)) r)
    costs-tm (borrow s d c) r = pay (ω borrow)
      (costs-then (REnv-split s) (costs-tm d) (fundamental d _ _)
        (λ { (sep dj (own q) hE) → costs-cmd c hole-root (sep dj (_ , q) hE) }) r)

    costs-cmd (exchange d) _ r = pay (ω exchange) (costs-frame (costs-tm d) r)
    costs-cmd (ret d) _ r = pay (ω ret) (costs-frame (costs-tm d) r)
    costs-cmd (seq s c₁ c₂) hC r = pay (ω seq)
      (costs-then (λ q → sep-assoc⁻ (sep-mono (λ z → z) (REnv-split s) q))
        (costs-cmd c₁ hC) (fundamentalCmd c₁ _ _ _ _ _ hC)
        (λ q → costs-cmd c₂ hC (sep-assoc q)) r)
    costs-cmd (onFst c) {C = C} hC (sep dj (_ , sep dj' z (prod {w₁ = w₁} {w₂ = w₂} q)) hE) =
      pay (ω onFst) (costs-lend (lend-fst C w₁ w₂)
        (costs-cmd c (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC)) (sep dj (sep dj' z q) hE))
    costs-cmd (onSnd c) {C = C} hC (sep dj (_ , sep dj' z (prod {w₁ = w₁} {w₂ = w₂} q)) hE) =
      pay (ω onSnd) (costs-lend (lend-snd C w₁ w₂)
        (costs-cmd c (hole-part C π₂ (pair w₁) (λ _ → refl) hC)) (sep dj (sep dj' z q) hE))
    costs-cmd (onOwn c) {C = C} hC r = pay (ω onOwn)
      (costs-after (triple-frame _ (triple-load-at C hC _))
        (λ { (sep dj (sep dj' z (own {w = w} q)) hE) →
          costs-lend (lend-own C _ w) (costs-cmd c hole-root) (sep dj (sep dj' z q) hE) }) r)
    costs-cmd (onSum c₁ _) {x = inl _} {C = C} hC r = pay (ω onSum)
      (costs-after (triple-frame _ (triple-load-at C hC _))
        (λ { (sep dj (sep dj' z (inl q)) hE) →
          costs-cmd c₁ (hole-part C ι₁ inl (λ _ → refl) hC) (sep dj (_ , sep dj' z q) hE) }) r)
    costs-cmd (onSum _ c₂) {x = inr _} {C = C} hC r = pay (ω onSum)
      (costs-after (triple-frame _ (triple-load-at C hC _))
        (λ { (sep dj (sep dj' z (inr q)) hE) →
          costs-cmd c₂ (hole-part C ι₂ inr (λ _ → refl) hC) (sep dj (_ , sep dj' z q) hE) }) r)

-- 型の付いた項を動かす間に機械が払う値段の和は、型付けの導出の上で数えた `cost ω d γ` に等しい。
-- 仮定は `adequacy` と同じである。
run-steps : (d : HasType Δ u e τ) (ω : Prices) {γ : Env Δ} {ρ : List Val} → REnv Δ u γ ρ h →
  (f : Heap Val) → Disjoint h f → (s : State) → Valid (h ∪ f) s →
  steps ω e ρ (mem (h ∪ f) s) ≡ cost ω d γ
run-steps d ω r f hf s hv = costs-tm ω d r .from f s hf hv

-- 借りた場所を使う手続きについても、同じことが成り立つ。仮定は `fundamentalCmd` と同じである。
runCmd-steps : (d : HasCmd Δ u a c τ) (ω : Prices) {x : ⟦ a ⟧} {γ : Env Δ} {ρ : List Val} {p : Addr}
  {C : Val → Val} → Hole o C → (At p C a x ∗ REnv Δ u γ ρ) h →
  (f : Heap Val) → Disjoint h f → (s : State) → Valid (h ∪ f) s →
  stepsCmd ω c (p , o) ρ (mem (h ∪ f) s) ≡ costCmd ω d x γ
runCmd-steps d ω hC r f hf s hv = costs-cmd ω d hC r .from f s hf hv

-- 引数の型が `own` を含む呼び出しをすべて手で展開すると、機械が払う値段の和は、
-- 動いた呼び出し一つにつき、`letIn` 一つと変数一つの値段だけ減る。ほかの命令の回数は変わらない。
expand-steps : (d : HasType Δ u e τ) (ω : Prices) {γ : Env Δ} {ρ : List Val} → REnv Δ u γ ρ h →
  (f : Heap Val) → Disjoint h f → (s : State) → Valid (h ∪ f) s →
  steps ω (expand d) ρ (mem (h ∪ f) s) + calls d γ · (ω var + ω letIn) ≡
    steps ω e ρ (mem (h ∪ f) s)
expand-steps d ω r f hf s hv =
  let (d' , _ , q) = expand-same d in
  cong (_+ _) (run-steps d' ω r f hf s hv) ∙ q ω _ ∙ sym (run-steps d ω r f hf s hv)

-- 型の付いた閉じたプログラムを `init` から始めるときは、ほかに仮定は要らない。
steps-closed : (d : HasType [] [] e τ) (ω : Prices) →
  (steps ω e [] init ≡ cost ω d tt) ×
    (steps ω (expand d) [] init + calls d tt · (ω var + ω letIn) ≡ steps ω e [] init)
steps-closed d ω =
  run-steps d ω ε ∅ (disjoint-empty-left ∅) start start-valid ,
  expand-steps d ω ε ∅ (disjoint-empty-left ∅) start start-valid
