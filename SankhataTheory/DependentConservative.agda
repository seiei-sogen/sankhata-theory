-- 依存する型付けは、足場の型付けを含む
--
-- 足場の型付け (`Typing` の `HasType` と `HasCmd`) の導出は、どれも、依存する型付け
-- (`DependentTyping` の `HasTypeD` と `HasCmdD`) の導出に写せる。
-- 写した導出の型は、足場の型の意味で、純粋な値と、確保の回数は、もとの導出と同じである
-- (`conservative`、`conservativeCmd`)。
-- 写す先の文脈は、足場の文脈に対応するもの (`Embeds`) なら、何でもよい。
-- どの足場の文脈にも、対応する文脈がある (`embeds`)。
--
-- 逆向きは成り立たない。依存する型付けで、型 `u64` の意味が付くのに、
-- 足場の型が、どれも付かない閉じた項がある (`deadBranchTyped`、`deadBranch-untypable`)。
module SankhataTheory.DependentConservative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs; allocsCmd)
open import SankhataTheory.HProp using (_⊢_; sep-mono)
open import SankhataTheory.Rep using (R; R-copy; prod)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentTyping

private variable
  Γ : Ctx
  Δ : List Ty
  τ : Ty

-- 足場の文脈 `Δ` と、依存する型付けの文脈 `Γ` の対応。
-- `Γ` のプログラムの変数は、`Δ` の変数と、同じ順に、同じ型で並ぶ。
-- `Γ` には、証明の層だけの変数が、どこに挟まっていてもよい。
-- `ι` は、`Γ` の純粋な値の環境から、`Δ` の純粋な値の環境を取り出す。
data Embeds : (Γ : Ctx) (Δ : List Ty) → (⟪ Γ ⟫ → Env Δ) → Type₁ where
  nil : Embeds ◇ [] (λ _ → tt)
  prog : {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι →
    Embeds (Γ ▹ (λ _ → ⌜ τ ⌝)) (τ ∷ Δ) (λ γ → γ .snd , ι (γ .fst))
  ghost : {G : ⟪ Γ ⟫ → Type} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι →
    Embeds (Γ ▹ᵍ G) Δ (λ γ → ι (γ .fst))

-- 足場の型の付いた項は、同じ使用のもとで、依存する型付けでも型が付く。
-- 型は足場の型の意味 `⌜ τ ⌝` で、純粋な値は `denote d`、確保の回数は `allocs d` である。
Conservative : Type₁
Conservative = ∀ {Γ Δ u e τ} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι → (d : HasType Δ u e τ) →
  Σ[ d' ∈ HasTypeD Γ u e (λ γ → ⌜ τ ⌝ ∋ denote d (ι γ)) ]
    (∀ γ → allocsD d' γ ≡ allocs d (ι γ))

-- 足場の型の付いた手続きは、同じ使用のもとで、依存する型付けでも型が付く。
-- 借りたときの場所の値 `x` は、文脈の純粋な値のどんな関数でもよい。
-- 場所の型は、借りたときも返したときも `⌜ a ⌝` で、純粋な値は `act d`、確保の回数は `allocsCmd d` である。
ConservativeCmd : Type₁
ConservativeCmd = ∀ {Γ Δ u a c τ} {ι : ⟪ Γ ⟫ → Env Δ} → Embeds Γ Δ ι → (d : HasCmd Δ u a c τ)
  (x : ⟪ Γ ⟫ → ⟦ a ⟧) →
  Σ[ d' ∈ HasCmdD Γ u (λ γ → ⌜ a ⌝ ∋ x γ) c (λ γ → ⌜ a ⌝ ∋ act d (x γ) (ι γ) .fst)
      (λ γ → ⌜ τ ⌝ ∋ act d (x γ) (ι γ) .snd) ]
    (∀ γ → allocsCmdD d' γ ≡ allocsCmd d (x γ) (ι γ))

-- 足場の文脈の変数だけを、同じ順に並べた文脈と、その対応。

embed : List Ty → Ctx
embed [] = ◇
embed (τ ∷ Δ) = embed Δ ▹ λ _ → ⌜ τ ⌝

env : (Δ : List Ty) → ⟪ embed Δ ⟫ → Env Δ
env [] _ = tt
env (_ ∷ Δ) (γ , x) = x , env Δ γ

embeds : (Δ : List Ty) → Embeds (embed Δ) Δ (env Δ)
embeds [] = nil
embeds (_ ∷ Δ) = prog (embeds Δ)

-- 使用の分け方、変数の捨て方、変数の使い方を写す。

private variable
  u u₁ u₂ : Usage
  a b : Ty
  i : ℕ
  ι : ⟪ Γ ⟫ → Env Δ

embed-split : Embeds Γ Δ ι → Split Δ u u₁ u₂ → SplitD Γ u u₁ u₂
embed-split nil nil = nil
embed-split (prog E) (left s) = left (embed-split E s)
embed-split (prog E) (right s) = right (embed-split E s)
embed-split (prog E) (both c s) = both (λ _ → R-copy c) (embed-split E s)
embed-split (prog E) (skip s) = skip (embed-split E s)
embed-split (ghost E) s = ghost (embed-split E s)

embed-discard : Embeds Γ Δ ι → Discard Δ u → DiscardD Γ u
embed-discard nil nil = nil
embed-discard (prog E) (skip d) = skip (embed-discard E d)
embed-discard (prog E) (copy c d) = copy (λ _ → R-copy c) (embed-discard E d)
embed-discard (ghost E) d = ghost (embed-discard E d)

embed-var : Embeds Γ Δ ι → (x : Var Δ u i τ) → VarD Γ u i (λ γ → ⌜ τ ⌝ ∋ get x (ι γ))
embed-var (prog E) (here d) = here (embed-discard E d)
embed-var (prog E) (there {o = true} c x) = there (λ _ → R-copy c) (embed-var E x)
embed-var (prog E) (there {o = false} _ x) = there tt (embed-var E x)
embed-var (ghost E) x = ghost (embed-var E x)

private
  -- 対の第一成分が領域なら、足場の対の表現に読み替えられる。
  own-prod : ∀ {x y w} → (Own ⌜ a ⌝ ▸ λ _ → ⌜ b ⌝) .Rep (x , y) w ⊢ R (prod (own a) b) (x , y) w
  own-prod (pair r) = prod (sep-mono Own→own (λ z → z) r)

  -- 和の値で分けて書いた型と値、回数は、`⊎.rec` で書いたものと同じである。

  split-value : ∀ {X Y : Type} (v : X ⊎ Y) {f : X → ⟦ τ ⟧} {g : Y → ⟦ τ ⟧} {w} →
    rep (split v (λ x _ → ⌜ τ ⌝ ∋ f x) (λ y _ → ⌜ τ ⌝ ∋ g y)) w ⊢ R τ (⊎.rec f g v) w
  split-value (inl _) r = r
  split-value (inr _) r = r

  split-count : ∀ {X Y : Type} (v : X ⊎ Y) {k₁ : (x : X) → v ≡ inl x → ℕ}
    {k₂ : (y : Y) → v ≡ inr y → ℕ} {m₁ : X → ℕ} {m₂ : Y → ℕ} →
    (∀ x p → k₁ x p ≡ m₁ x) → (∀ y p → k₂ y p ≡ m₂ y) → split v k₁ k₂ ≡ ⊎.rec m₁ m₂ v
  split-count (inl x) e₁ _ = e₁ x refl
  split-count (inr y) _ e₂ = e₂ y refl

-- `Conservative` と `ConservativeCmd` の証明。足場の導出についての帰納法である。
conservative : Conservative
conservativeCmd : ConservativeCmd

conservative E (var x) = var (embed-var E x) , λ _ → refl
conservative E (lit d) = lit (embed-discard E d) , λ _ → refl
conservative E (binop s d₁ d₂) =
  let (d₁' , n₁) = conservative E d₁
      (d₂' , n₂) = conservative E d₂
  in binop (embed-split E s) d₁' d₂' , λ γ → cong₂ _+_ (n₁ γ) (n₂ γ)
conservative E (pair {b = b} s d₁ d₂) =
  let (d₁' , n₁) = conservative E d₁
      (d₂' , n₂) = conservative E d₂
  in sub (pair {B = λ _ _ → ⌜ b ⌝} (embed-split E s) d₁' d₂') (λ _ → ▸-prod .snd) ,
     λ γ → cong₂ _+_ (n₁ γ) (n₂ γ)
conservative {ι = ι} E (letPair {a = a} {b = b} s d₁ d₂) =
  let (d₁' , n₁) = conservative E d₁
      (d₂' , n₂) = conservative (prog (prog E)) d₂
  in letPair {A = λ _ → ⌜ a ⌝} {B = λ _ _ → ⌜ b ⌝} {f = λ γ → denote d₁ (ι γ)}
       (embed-split E s) (sub d₁' (λ _ → ▸-prod .fst)) d₂' ,
     λ γ → cong₂ _+_ (n₁ γ) (n₂ _)
conservative E (inl {a = a} {b = b} d) =
  let (d' , n) = conservative E d
  in sub (inl {A = λ _ → ⌜ a ⌝} {B = λ _ → ⌜ b ⌝} d') (λ _ → ⊕→sum) , n
conservative E (inr {b = b} {a = a} d) =
  let (d' , n) = conservative E d
  in sub (inr {A = λ _ → ⌜ a ⌝} {B = λ _ → ⌜ b ⌝} d') (λ _ → ⊕→sum) , n
conservative {ι = ι} E (case {a = a} {b = b} s d d₁ d₂) =
  let (d' , n) = conservative E d
      (d₁' , n₁) = conservative (ghost (prog E)) d₁
      (d₂' , n₂) = conservative (ghost (prog E)) d₂
  in sub (case {A = λ _ → ⌜ a ⌝} {B = λ _ → ⌜ b ⌝} {s = λ γ → denote d (ι γ)}
       (embed-split E s) (sub d' (λ _ → sum→⊕)) d₁' d₂') (λ γ → split-value (denote d (ι γ))) ,
     λ γ → cong₂ _+_ (n γ)
       (split-count (denote d (ι γ)) (λ x p → n₁ ((γ , x) , p)) (λ y p → n₂ ((γ , y) , p)))
conservative E (letIn s d₁ d₂) =
  let (d₁' , n₁) = conservative E d₁
      (d₂' , n₂) = conservative (prog E) d₂
  in letIn (embed-split E s) d₁' d₂' , λ γ → cong₂ _+_ (n₁ γ) (n₂ _)
conservative E (alloc d) =
  let (d' , n) = conservative E d
  in sub (alloc d') (λ _ → Own→own) , λ γ → cong suc (n γ)
conservative {ι = ι} E (free {τ = τ} d) =
  let (d' , n) = conservative E d
  in free {A = λ _ → ⌜ τ ⌝} {f = λ γ → denote d (ι γ)} (sub d' (λ _ → own→Own)) , n
conservative {ι = ι} E (replace {σ = σ} s d₁ d₂) =
  let (d₁' , n₁) = conservative E d₁
      (d₂' , n₂) = conservative E d₂
  in sub (replace {A = λ _ → ⌜ σ ⌝} {f = λ γ → denote d₁ (ι γ)} (embed-split E s)
       (sub d₁' (λ _ → own→Own)) d₂') (λ _ → own-prod) ,
     λ γ → cong₂ _+_ (n₁ γ) (n₂ γ)
conservative {ι = ι} E (borrow {a = a} s d c) =
  let (d' , n) = conservative E d
      (c' , m) = conservativeCmd E c (λ γ → denote d (ι γ))
  in sub (borrow {A = λ _ → ⌜ a ⌝} {f = λ γ → denote d (ι γ)} (embed-split E s)
       (sub d' (λ _ → own→Own)) c') (λ _ → own-prod) ,
     λ γ → cong₂ _+_ (n γ) (m γ)

conservativeCmd E (exchange d) x =
  let (d' , n) = conservative E d
  in exchange d' , n
conservativeCmd E (ret d) x =
  let (d' , n) = conservative E d
  in ret d' , n
conservativeCmd {ι = ι} E (seq s c₁ c₂) x =
  let (c₁' , n₁) = conservativeCmd E c₁ x
      (c₂' , n₂) = conservativeCmd (prog E) c₂ (λ γ → act c₁ (x (γ .fst)) (ι (γ .fst)) .fst)
  in seq (embed-split E s) c₁' c₂' , λ γ → cong₂ _+_ (n₁ γ) (n₂ _)
conservativeCmd E (onFst {b = b} c) x =
  let (c' , n) = conservativeCmd E c (λ γ → x γ .fst)
  in pre (λ _ → ▸-prod .fst)
       (post (onFst {B = λ _ _ → ⌜ b ⌝} {v = x} c') (λ _ → ▸-prod .snd) (λ _ r → r)) , n
conservativeCmd E (onSnd {b = b} {a = a} c) x =
  let (c' , n) = conservativeCmd E c (λ γ → x γ .snd)
  in pre (λ _ → ▸-prod .fst)
       (post (onSnd {A = λ _ → ⌜ a ⌝} {B = λ _ _ → ⌜ b ⌝} {v = x} c')
         (λ _ → ▸-prod .snd) (λ _ r → r)) , n
conservativeCmd E (onOwn {a = a} c) x =
  let (c' , n) = conservativeCmd E c x
  in pre (λ _ → own→Own)
       (post (onOwn {A = λ _ → ⌜ a ⌝} {x = x} c') (λ _ → Own→own) (λ _ r → r)) , n
conservativeCmd {ι = ι} E (onSum {a = a} {τ = τ} {b = b} c₁ c₂) x =
  let (d₁ , n₁) = conservativeCmd (ghost E) c₁ (λ γ → γ .snd .fst)
      (d₂ , n₂) = conservativeCmd (ghost E) c₂ (λ γ → γ .snd .fst)
  in pre (λ _ → sum→⊕)
       (post (onSum {A = λ _ → ⌜ a ⌝} {B = λ _ → ⌜ b ⌝} {s = x} d₁ d₂)
         (λ γ → place' (ι γ) (x γ)) (λ γ → result (ι γ) (x γ))) ,
     λ γ → count (ι γ) (x γ) (λ y p → n₁ (γ , y , p)) (λ y p → n₂ (γ , y , p))
  where
  -- 場所、結果、確保の回数を、場所の和の値で場合分けして比べる。
  place' : ∀ δ v {w} →
    rep (split v (λ x _ → (⌜ a ⌝ ⊕ ⌜ b ⌝) ∋ inl (act c₁ x δ .fst))
      (λ y _ → (⌜ a ⌝ ⊕ ⌜ b ⌝) ∋ inr (act c₂ y δ .fst))) w ⊢
    R (sum a b) (act (onSum c₁ c₂) v δ .fst) w
  place' _ (inl _) r = ⊕→sum r
  place' _ (inr _) r = ⊕→sum r
  result : ∀ δ v {w} →
    rep (split v (λ x _ → ⌜ τ ⌝ ∋ act c₁ x δ .snd) (λ y _ → ⌜ τ ⌝ ∋ act c₂ y δ .snd)) w ⊢
    R τ (act (onSum c₁ c₂) v δ .snd) w
  result _ (inl _) r = r
  result _ (inr _) r = r
  count : ∀ δ v {k₁ : (x : ⟦ a ⟧) → v ≡ inl x → ℕ} {k₂ : (y : ⟦ b ⟧) → v ≡ inr y → ℕ} →
    (∀ x p → k₁ x p ≡ allocsCmd c₁ x δ) → (∀ y p → k₂ y p ≡ allocsCmd c₂ y δ) →
    split v k₁ k₂ ≡ allocsCmd (onSum c₁ c₂) v δ
  count _ (inl x) e₁ _ = e₁ x refl
  count _ (inr y) _ e₂ = e₂ y refl

-- 逆向きの反例

-- 分ける値は、いつも `inl 0` である。動かない `inr` の枝で、機械整数を解放しようとする。
deadBranch : Tm
deadBranch = case (inl (lit (fromℕ 0))) (var 0) (free (lit (fromℕ 0)))

-- 動かない枝の文脈には、`inl 0 ≡ inr y` の証明が入る。
-- その証明はないので、枝の中では、何でも読み替えられる。
deadBranchTyped : HasTypeD ◇ [] deadBranch (λ _ → ⌜ u64 ⌝ ∋ fromℕ 0)
deadBranchTyped =
  case {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} {s = λ _ → inl (fromℕ 0)}
    {Q₂ = λ _ → ⌜ u64 ⌝ ∋ fromℕ 0} nil
    (inl {A = λ _ → ⌜ u64 ⌝} {B = λ _ → ⌜ u64 ⌝} (lit nil)) (var (ghost (here nil)))
    (free {A = λ _ → ⌜ u64 ⌝} {f = λ _ → fromℕ 0}
      (sub (lit (ghost (copy (λ _ → R-copy tt) nil))) (λ γ → ⊥.rec (subst isInl (γ .snd) tt))))
  where
  isInl : {X Y : Type} → X ⊎ Y → Type
  isInl (inl _) = Unit
  isInl (inr _) = ⊥

-- `deadBranch` には、足場のどの型も付かない。
deadBranch-untypable : ∀ {Δ u τ} → HasType Δ u deadBranch τ → ⊥
deadBranch-untypable (case _ _ _ (free ()))
