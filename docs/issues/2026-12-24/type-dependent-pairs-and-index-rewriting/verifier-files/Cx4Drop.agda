-- 反例役 (台帳 4 番) の試し。`RewriteIndex` を具体的な入力で動かし、仮定を外したときを調べる。
--
-- 仮定を満たす入力 (`Padded` の添字を `inr n` から `inl 0` に書き換える) では、結論の導出の機械の上の読みは、
-- `DependentBorrow` の `Padded-rewrite` そのものである (`reset-holds`)。
-- 確保する手続きに添字を貸す入力も、`bump` の機械で動かして、結果と領域の中身と確保の回数を確かめる。
--
-- 残った第二成分についての含意を外すと、結論の読みは、機械の上で偽になる。
-- `MaybeBoxed` の添字を `inr 0` から `inl 0` に書き換えると、残った機械整数は、領域を所有する値を表さない
-- (`not-triple`)。だから `NaiveRewrite bump` は成り立たず (`naive-fails`)、
-- `AdequateCmd bump` が成り立つなら、含意を外した型 `NoKeep` も成り立たない (`adequate→¬NoKeep`)。
module SankhataTheory.Cx4Drop where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; nothing; just)
open import Cubical.Data.Nat using (ℕ; _∸_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; inl; inr; own)
open import SankhataTheory.Allocator using (Allocator; bump)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; Padded; resetTag; Padded-rewrite)
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite
open import SankhataTheory.Cx4Derive

private
  z : Word64
  z = fromℕ 0

  S : Sem
  S = ⌜ sum u64 u64 ⌝

-- タグを `inl 0` に書き換える手続き `resetTag` の導出。借りたときのタグは `inr n` である。
d-reset : (n : Word64) →
  HasCmdD ◇ [] (λ _ → S ∋ inr n) resetTag (λ _ → S ∋ inl z) (λ _ → S ∋ inr n)
d-reset n = exchange (sub (inl {B = λ _ → ⌜ u64 ⌝} (lit nil)) (λ _ → λ { (inl r) → inl r }))

-- 仮定を満たす入力。`Padded` の添字を `inr n` から `inl 0` に書き換える。
-- 残った機械整数は、新しい添字の型 `Padding` の値も表す。結論の導出は、`derive` が作る。
d'-reset : (n y : Word64) →
  HasCmdD ◇ [] (λ _ → (S ▸ Padded) ∋ (inr n , y)) (onFst resetTag)
    (λ _ → (S ▸ Padded) ∋ (inl z , tt)) (λ _ → S ∋ inr n)
d'-reset n y =
  derive {A = λ _ → S} {B = λ _ → Padded} {v = λ _ → inr n , y} {B₁ = λ _ → Padded}
    (d-reset n) (λ _ → tt) (λ _ r → _ , r) .fst

module AnyAllocator (L : Allocator) where

  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L

  -- 結論の導出の、機械の上の読み (`AdequateCmd` の本体) は、この入力では `Padded-rewrite` である。
  reset-holds : (n y : Word64) (p : Addr) →
    CountedTriple (allocsCmdD (d'-reset n y) tt)
      (At p (λ w → w) (S ▸ Padded) (inr n , y) ∗ REnvD ◇ [] tt [])
      (runCmd (onFst resetTag) (p , []) [])
      (λ r → At p (λ w → w) (S ▸ Padded) (inl z , tt) ∗ rep (S ∋ inr n) r)
  reset-holds n y p = Padded-rewrite L p

module OnBump where

  open import SankhataTheory.Machine word64 bump
  open import SankhataTheory.Triple bump
  open import SankhataTheory.Borrow bump using (hole-root)

  -- 確保する手続きに添字を貸す入力

  private
    n5 n7 n9 : Word64
    n5 = fromℕ 5
    n7 = fromℕ 7
    n9 = fromℕ 9

  -- 添字を、新しく確保した領域に取り替える。添字の型は、機械整数から、領域を所有する型に変わる。
  c₃ : Cmd
  c₃ = exchange (alloc (lit n7))

  d₃ : HasCmdD ◇ [] (λ _ → ⌜ u64 ⌝ ∋ n5) c₃ (λ _ → Own ⌜ u64 ⌝ ∋ n7) (λ _ → ⌜ u64 ⌝ ∋ n5)
  d₃ = exchange (alloc (lit nil))

  -- 新しい添字 `n` で決まる型。`n` が `7` なら `Padding` である。
  B₃ : Word64 → Sem
  B₃ n = Vec ⌜ u64 ⌝ (toℕ n ∸ 7)

  d₃' : HasCmdD ◇ [] (λ _ → (⌜ u64 ⌝ ▸ λ _ → ⌜ u64 ⌝) ∋ (n5 , n9)) (onFst c₃)
    (λ _ → (Own ⌜ u64 ⌝ ▸ B₃) ∋ (n7 , tt)) (λ _ → ⌜ u64 ⌝ ∋ n5)
  d₃' =
    derive {A = λ _ → ⌜ u64 ⌝} {B = λ _ _ → ⌜ u64 ⌝} {v = λ _ → n5 , n9} {B₁ = λ _ → B₃}
      d₃ (λ _ → tt) (λ _ r → _ , r) .fst

  -- 結論の導出の確保の回数は `1` である。
  _ : allocsCmdD d₃' tt ≡ 1
  _ = refl

  -- 領域 0 に対 `(5 , 9)` を置いて動かす。結果は `5`、領域 0 は `(addr 1 , 9)`、領域 1 は `7` になり、
  -- 割り当て器の状態は `1` から `2` に進む。確保は一度である。
  _ : Σ[ h ∈ Heap Val ]
    (runCmd (onFst c₃) (0 , []) [] (mem (single 0 (pair (int n5) (int n9))) 1)
      ≡ ok (int n5) (mem h 2)) ×
    (h 0 ≡ just (pair (addr 1) (int n9))) × (h 1 ≡ just (int n7))
  _ = _ , refl , refl , refl

  -- 領域 0 と 1 にその中身を持つ断片は、結論の導出が言う事後条件を満たす。
  g₃ : Heap Val
  g₃ = (single 0 (pair (addr 1) (int n9)) ∪ ((single 1 (int n7) ∪ ∅) ∪ ∅)) ∪ ∅

  post₃ : (At 0 (λ w → w) (Own ⌜ u64 ⌝ ▸ B₃) (n7 , tt) ∗ rep (⌜ u64 ⌝ ∋ n5) (int n5)) g₃
  post₃ = sep (disjoint-empty-right _)
    (pair (addr 1) (int n9) , sep (disjoint-single-left {a = 0} refl) pts
      (pair (sep (disjoint-empty-right _)
        (own (sep (disjoint-empty-right _) pts (u64 ε))) (n9 , u64 ε))))
    (u64 ε)

  _ : (g₃ 0 ≡ just (pair (addr 1) (int n9))) × (g₃ 1 ≡ just (int n7))
  _ = refl , refl

  -- 含意の仮定を外した入力

  -- 領域 0 に、タグ `inr 0` と機械整数 `0` の対がある。
  w₀ : Val
  w₀ = pair (inr (int z)) (int z)

  h₀ : Heap Val
  h₀ = (single 0 w₀ ∪ (∅ ∪ ∅)) ∪ ∅

  -- 借りたときの場所は、`MaybeBoxed` の対 `(inr 0 , 0)` を表す。環境は空である。
  Pre : HProp Val
  Pre = At 0 (λ w → w) (S ▸ MaybeBoxed) (inr z , z) ∗ REnvD ◇ [] tt []

  -- 含意を外した結論が言う事後条件。場所は、新しい添字 `inl 0` と、`own u64` の値 `y'` の対を表す。
  Post : Word64 → Val → HProp Val
  Post y' r = At 0 (λ w → w) (S ▸ MaybeBoxed) (inl z , y') ∗ rep (S ∋ inr z) r

  pre₀ : Pre h₀
  pre₀ = sep (disjoint-empty-right _)
    (w₀ , sep (λ _ → inr refl) pts (pair (sep (disjoint-empty-left ∅) (inr (u64 ε)) (u64 ε)))) ε

  valid₀ : Fresh (h₀ ∪ ∅) 1
  valid₀ = fresh-union (fresh-union (fresh-union (fresh-single ≤-refl)
    (fresh-union (fresh-empty 1) (fresh-empty 1))) (fresh-empty 1)) (fresh-empty 1)

  private
    -- 領域の中身が、第二成分が機械整数である対である。
    isIntSnd : Maybe Val → Type
    isIntSnd (just (pair _ (int _))) = Unit
    isIntSnd _ = ⊥

    -- 事後条件を満たす断片の領域 0 には、第二成分がアドレスである対がある。
    shape : ∀ {y' r h'} → Post y' r h' →
      Σ[ w₁ ∈ Val ] Σ[ q ∈ Addr ] (h' 0 ≡ just (pair w₁ (addr q)))
    shape (sep _ (_ , sep _ pts (pair {w₁ = w₁} (sep _ _ (own {p = q} _)))) _) = w₁ , q , refl

    -- 機械は、領域 0 に、第二成分が機械整数のままの対を残す。
    clash : ∀ {y' r h' s'} → Post y' r h' →
      runCmd (onFst resetTag) (0 , []) [] (mem (h₀ ∪ ∅) 1) ≡ ok r (mem (h' ∪ ∅) s') → ⊥
    clash {h' = h'} q e =
      let (w₁ , a , e') = shape q
          cell : just (pair (inl (int z)) (int z)) ≡ orElse (h' 0) nothing
          cell = cong (λ { (ok _ m) → m .heap 0 ; (error _) → nothing }) e
      in subst isIntSnd (cell ∙ cong (λ x → orElse x nothing) e') tt

  -- 事後条件の第二成分の純粋な値 `y'` と、確保の回数 `n` を何にしても、この三つ組は成り立たない。
  not-triple : ∀ n y' → ¬ CountedTriple n Pre (runCmd (onFst resetTag) (0 , []) []) (Post y')
  not-triple n y' t =
    let (_ , _ , _ , e , _ , _ , q , _) = t .spec h₀ ∅ 1 pre₀ (disjoint-empty-right h₀) valid₀
    in clash q e

  -- 条件を落とした主張 `NaiveRewrite` は、`bump` の機械では成り立たない。
  naive-fails : ¬ NaiveRewrite bump
  naive-fails nr =
    let (y' , t) = nr {A = λ _ → S} {B = λ _ → MaybeBoxed} {v = λ _ → inr z , z}
                     {x₁ = λ _ → inl z} (d-reset z) tt [] 0 (λ w → w) hole-root
    in not-triple _ y' t

  -- `RewriteIndex` から、残った第二成分についての含意を外した型。
  NoKeep : Type₁
  NoKeep = ∀ {Γ u c} {A : ⟪ Γ ⟫ → Sem} {B : (γ : ⟪ Γ ⟫) → A γ .Pure → Sem}
    {v : (γ : ⟪ Γ ⟫) → (A γ ▸ B γ) .Pure} {P₁ Q : ⟪ Γ ⟫ → Typed}
    {B₁ : (γ : ⟪ Γ ⟫) → P₁ γ .ty .Pure → Sem}
    (d : HasCmdD Γ u (λ γ → A γ ∋ v γ .fst) c P₁ Q) (k : (γ : ⟪ Γ ⟫) → B₁ γ (P₁ γ .val) .Pure) →
    Σ[ d' ∈ HasCmdD Γ u (λ γ → (A γ ▸ B γ) ∋ v γ) (onFst c)
        (λ γ → (P₁ γ .ty ▸ B₁ γ) ∋ (P₁ γ .val , k γ)) Q ]
      (∀ γ → allocsCmdD d' γ ≡ allocsCmdD d γ)

  -- 手続きの適合性が `bump` の機械で成り立つなら、含意を外した型は成り立たない。
  adequate→¬NoKeep : AdequateCmd bump → ¬ NoKeep
  adequate→¬NoKeep adq nk =
    let d' = nk {A = λ _ → S} {B = λ _ → MaybeBoxed} {v = λ _ → inr z , z}
               {B₁ = λ _ → MaybeBoxed} (d-reset z) (λ _ → z) .fst
    in not-triple _ z (adq d' tt [] 0 (λ w → w) hole-root)
