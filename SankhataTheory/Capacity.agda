-- 領域の大きさを覚えておく計算
--
-- 領域の大きさは、確保したときの中身の大きさで決まり、そのあと変わらない。
-- 機械の領域には大きさがないので、大きさは純粋な値の隣に置く (`Room`)。
-- 導出を動かすと領域がどう移るかを `rooms` で表し、
-- そのあいだ、入れ直す中身がどれも領域に入ることを `Stays` で表す。
--
-- 領域に、その大きさで決まる重さを付ける。
-- 確保しない導出は、所有する領域の重さの和を増やさない (`bounded`)。
-- 中身は領域に入る。だから、重さが大きさについて単調なら、出力の中身の重さの和は、
-- 入力の領域の重さの和を超えない (`room-bounded`)。
--
-- 中身の大きさは、値ではなく、中身の型で決まる。
-- 測り方 `size` は、どんな関数でもよい。
-- だから、大きさ以外のもので `replace` を限る導出についても使える (`ClassInPlace`)。
-- 関数についての定理は、どれも確保しない導出についてのものである。
-- 導出が自分で確保した領域の大きさについては、何も述べない。
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-comm; +-assoc; m+n≡0→m≡0×n≡0; snotz)
open import SankhataTheory.Syntax

module SankhataTheory.Capacity (size : Ty → ℕ) where

open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat.Order
  using (_≤_; zero-≤; ≤-refl; ≤-trans; ≤-+k; ≤-k+; ≤-+-≤; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Class using (EveryReplace; EveryReplaceCmd; TypedInPlace)
open import SankhataTheory.Conservation using (swap-left)

private variable
  A A' B : Type
  P : Ty → Ty → Type
  Δ : List Ty
  u u₁ u₂ : Usage
  a b σ τ : Ty
  e e₁ e₂ : Tm
  c : Cmd
  i m m' n n' : ℕ

-- 純粋な値の表現が所有する領域ごとに、領域の大きさと、中身がそこに入ることの証明を持つ。
Room : (τ : Ty) → ⟦ τ ⟧ → Type
Room u64 _ = Unit
Room (prod a b) (x , y) = Room a x × Room b y
Room (sum a b) (inl x) = Room a x
Room (sum a b) (inr y) = Room b y
Room (own a) x = (Σ[ n ∈ ℕ ] size a ≤ n) × Room a x

-- 環境の変数すべての値について並べる。項が所有しない変数の分も持つが、項はそれを使えない。
RoomEnv : (Δ : List Ty) → Env Δ → Type
RoomEnv [] _ = Unit
RoomEnv (τ ∷ Δ) (x , γ) = Room τ x × RoomEnv Δ γ

-- どの領域も、中身とちょうど同じ大きさである。
tight : (τ : Ty) (v : ⟦ τ ⟧) → Room τ v
tight u64 _ = tt
tight (prod a b) (x , y) = tight a x , tight b y
tight (sum a b) (inl x) = tight a x
tight (sum a b) (inr y) = tight b y
tight (own a) x = (size a , ≤-refl) , tight a x

-- 条件 `C` が成り立つときだけ、結果を持つ計算。`do` で順に並べると、条件も順に集まる。
Guarded : Type → Type₁
Guarded A = Σ[ C ∈ Type ] (C → A)

private
  pure : A → Guarded A
  pure x = Unit , λ _ → x

  require : (C : Type) → Guarded C
  require C = C , λ s → s

  _>>=_ : Guarded A → (A → Guarded A') → Guarded A'
  (C , x) >>= f = (Σ[ s ∈ C ] f (x s) .fst) , λ (s , t) → f (x s) .snd t

  getRoom : (x : Var Δ u i τ) (γ : Env Δ) → RoomEnv Δ γ → Room τ (get x γ)
  getRoom (here _) _ (r , _) = r
  getRoom (there _ x) (_ , γ) (_ , ρ) = getRoom x γ ρ

-- 導出を環境 `γ` で動かしたときに、結果の値が所有する領域。`ρ` は、環境の値が所有する領域である。
-- `alloc` は、中身とちょうど同じ大きさの領域を作る。
-- `replace` は、新しい中身が領域に入ることを条件とし、領域の大きさを変えない。
rooms : (d : HasType Δ u e τ) (γ : Env Δ) → RoomEnv Δ γ → Guarded (Room τ (denote d γ))

-- 和の値 `v` で分岐したあとの枝についても、同じものを表す。
roomsCase : (d₁ : HasType (a ∷ Δ) (true ∷ u) e₁ τ) (d₂ : HasType (b ∷ Δ) (true ∷ u) e₂ τ)
  (γ : Env Δ) → RoomEnv Δ γ → (v : ⟦ sum a b ⟧) → Room (sum a b) v →
  Guarded (Room τ (⊎.rec (λ x → denote d₁ (x , γ)) (λ y → denote d₂ (y , γ)) v))

-- 借りた場所を使う手続きを動かしたあとに、場所にある値と、結果の値が所有する領域。
-- 場所の型は変わらないので、書き換えた中身は、いつも領域に入る。
roomsCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) → Room a x → RoomEnv Δ γ →
  Guarded (Room (prod a τ) (act d x γ))

rooms (var x) γ ρ = pure (getRoom x γ ρ)
rooms (lit _) _ _ = pure tt
rooms (binop _ d₁ d₂) γ ρ = do
  _ ← rooms d₁ γ ρ
  _ ← rooms d₂ γ ρ
  pure tt
rooms (pair _ d₁ d₂) γ ρ = do
  r₁ ← rooms d₁ γ ρ
  r₂ ← rooms d₂ γ ρ
  pure (r₁ , r₂)
rooms (letPair _ d₁ d₂) γ ρ = do
  (r₁ , r₂) ← rooms d₁ γ ρ
  rooms d₂ _ (r₂ , r₁ , ρ)
rooms (inl d) = rooms d
rooms (inr d) = rooms d
rooms (case _ d d₁ d₂) γ ρ = do
  r ← rooms d γ ρ
  roomsCase d₁ d₂ γ ρ (denote d γ) r
rooms (letIn _ d₁ d₂) γ ρ = do
  r ← rooms d₁ γ ρ
  rooms d₂ _ (r , ρ)
rooms (alloc {τ = τ} d) γ ρ = do
  r ← rooms d γ ρ
  pure ((size τ , ≤-refl) , r)
rooms (free d) γ ρ = do
  (_ , r) ← rooms d γ ρ
  pure r
rooms (replace {τ = τ} _ d₁ d₂) γ ρ = do
  ((n , _) , r₁) ← rooms d₁ γ ρ
  r₂ ← rooms d₂ γ ρ
  fits ← require (size τ ≤ n)
  pure (((n , fits) , r₂) , r₁)
rooms (borrow _ d c) γ ρ = do
  (n , r) ← rooms d γ ρ
  (r , t) ← roomsCmd c _ γ r ρ
  pure ((n , r) , t)

roomsCase d₁ _ γ ρ (inl x) r = rooms d₁ (x , γ) (r , ρ)
roomsCase _ d₂ γ ρ (inr y) r = rooms d₂ (y , γ) (r , ρ)

roomsCmd (exchange d) _ γ r ρ = do
  t ← rooms d γ ρ
  pure (t , r)
roomsCmd (ret d) _ γ r ρ = do
  t ← rooms d γ ρ
  pure (r , t)
roomsCmd (seq _ c₁ c₂) x γ r ρ = do
  (r , t) ← roomsCmd c₁ x γ r ρ
  roomsCmd c₂ _ _ r (t , ρ)
roomsCmd (onFst c) (x , _) γ (r , s) ρ = do
  (r , t) ← roomsCmd c x γ r ρ
  pure ((r , s) , t)
roomsCmd (onSnd c) (_ , y) γ (r , s) ρ = do
  (s , t) ← roomsCmd c y γ s ρ
  pure ((r , s) , t)
roomsCmd (onOwn c) x γ (n , r) ρ = do
  (r , t) ← roomsCmd c x γ r ρ
  pure ((n , r) , t)
roomsCmd (onSum c₁ _) (inl x) = roomsCmd c₁ x
roomsCmd (onSum _ c₂) (inr y) = roomsCmd c₂ y

-- 導出を動かすあいだ、どの `replace` の新しい中身も、領域に入る。
Stays : (d : HasType Δ u e τ) (γ : Env Δ) → RoomEnv Δ γ → Type
Stays d γ ρ = rooms d γ ρ .fst

-- 借りた場所を使う手続きを動かすあいだも同じである。
StaysCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) → Room a x → RoomEnv Δ γ → Type
StaysCmd d x γ r ρ = roomsCmd d x γ r ρ .fst

-- 入力の領域を `ρ` とする。
-- どの `replace` の新しい中身も領域に入る導出が、純粋な関数 `f` を計算し、どの入力でも確保しない。
RoomInPlace : (σ τ : Ty) → ((v : ⟦ σ ⟧) → Room σ v) → (⟦ σ ⟧ → ⟦ τ ⟧) → Type
RoomInPlace σ τ ρ f =
  Σ[ e ∈ Tm ] Σ[ d ∈ HasType (σ ∷ []) (true ∷ []) e τ ] ((v : ⟦ σ ⟧) →
    (denote d (v , tt) ≡ f v) × (allocs d (v , tt) ≡ 0) × Stays d (v , tt) (ρ v , tt))

-- どの `replace` も中身を大きくしない導出では、新しい中身はいつも領域に入る。
module _ (shrink : ∀ {σ τ} → P σ τ → size τ ≤ size σ) where

  every-stays : (d : HasType Δ u e τ) → EveryReplace B P d → (γ : Env Δ) (ρ : RoomEnv Δ γ) →
    Stays d γ ρ

  every-staysCmd : (d : HasCmd Δ u a c τ) → EveryReplaceCmd B P d → (x : ⟦ a ⟧) (γ : Env Δ)
    (r : Room a x) (ρ : RoomEnv Δ γ) → StaysCmd d x γ r ρ

  every-stays (var _) _ _ _ = tt
  every-stays (lit _) _ _ _ = tt
  every-stays (binop _ d₁ d₂) (k₁ , k₂) γ ρ = every-stays d₁ k₁ γ ρ , every-stays d₂ k₂ γ ρ , tt
  every-stays (pair _ d₁ d₂) (k₁ , k₂) γ ρ = every-stays d₁ k₁ γ ρ , every-stays d₂ k₂ γ ρ , tt
  every-stays (letPair _ d₁ d₂) (k₁ , k₂) γ ρ = every-stays d₁ k₁ γ ρ , every-stays d₂ k₂ _ _
  every-stays (inl d) = every-stays d
  every-stays (inr d) = every-stays d
  every-stays (case {a = a} {b = b} _ d d₁ d₂) (k , k₁ , k₂) γ ρ =
    every-stays d k γ ρ , branch (denote d γ) _
    where
    branch : (v : ⟦ sum a b ⟧) (r : Room (sum a b) v) → roomsCase d₁ d₂ γ ρ v r .fst
    branch (inl x) r = every-stays d₁ k₁ (x , γ) (r , ρ)
    branch (inr y) r = every-stays d₂ k₂ (y , γ) (r , ρ)
  every-stays (letIn _ d₁ d₂) (k₁ , k₂) γ ρ = every-stays d₁ k₁ γ ρ , every-stays d₂ k₂ _ _
  every-stays (alloc d) k γ ρ = every-stays d k γ ρ , tt
  every-stays (free d) k γ ρ = every-stays d k γ ρ , tt
  every-stays (replace _ d₁ d₂) (p , k₁ , k₂) γ ρ =
    let s = every-stays d₁ k₁ γ ρ
    in s , every-stays d₂ k₂ γ ρ , ≤-trans (shrink p) (rooms d₁ γ ρ .snd s .fst .snd) , tt
  every-stays (borrow _ d c) (_ , k , kc) γ ρ =
    every-stays d k γ ρ , every-staysCmd c kc _ γ _ ρ , tt

  every-staysCmd (exchange d) k _ γ _ ρ = every-stays d k γ ρ , tt
  every-staysCmd (ret d) k _ γ _ ρ = every-stays d k γ ρ , tt
  every-staysCmd (seq _ c₁ c₂) (k₁ , k₂) x γ r ρ =
    every-staysCmd c₁ k₁ x γ r ρ , every-staysCmd c₂ k₂ _ _ _ _
  every-staysCmd (onFst c) k (x , _) γ (r , _) ρ = every-staysCmd c k x γ r ρ , tt
  every-staysCmd (onSnd c) k (_ , y) γ (_ , s) ρ = every-staysCmd c k y γ s ρ , tt
  every-staysCmd (onOwn c) k x γ (_ , r) ρ = every-staysCmd c k x γ r ρ , tt
  every-staysCmd (onSum c₁ _) (k , _) (inl x) = every-staysCmd c₁ k x
  every-staysCmd (onSum _ c₂) (_ , k) (inr y) = every-staysCmd c₂ k y

  -- だから、そのような導出が確保せずに計算する関数は、入力の領域が何であっても `RoomInPlace` を満たす。
  typed-room : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {ρ : (v : ⟦ σ ⟧) → Room σ v} → TypedInPlace B P σ τ f →
    RoomInPlace σ τ ρ f
  typed-room (_ , d , kept , spec) =
    _ , d , λ v → spec v .fst , spec v .snd , every-stays d kept _ _

-- 大きさが `n` の領域の重さを `w n` とする。中身の重さも、その大きさから同じように決める。
module _ (w : ℕ → ℕ) where

  -- 領域の重さの和。
  weightRoom : (τ : Ty) (v : ⟦ τ ⟧) → Room τ v → ℕ
  weightRoom u64 _ _ = 0
  weightRoom (prod a b) (x , y) (r , s) = weightRoom a x r + weightRoom b y s
  weightRoom (sum a b) (inl x) r = weightRoom a x r
  weightRoom (sum a b) (inr y) r = weightRoom b y r
  weightRoom (own a) x ((n , _) , r) = w n + weightRoom a x r

  -- 環境のうち、所有する変数の領域の重さの和。
  weightRoomEnv : (Δ : List Ty) → Usage → (γ : Env Δ) → RoomEnv Δ γ → ℕ
  weightRoomEnv (τ ∷ Δ) (true ∷ u) (x , γ) (r , ρ) = weightRoom τ x r + weightRoomEnv Δ u γ ρ
  weightRoomEnv (_ ∷ Δ) (false ∷ u) (_ , γ) (_ , ρ) = weightRoomEnv Δ u γ ρ
  weightRoomEnv _ _ _ _ = 0

  -- 領域が中身とちょうど同じ大きさなら、領域の重さの和は、中身の重さの和に等しい。
  weight-tight : (τ : Ty) (v : ⟦ τ ⟧) → weightRoom τ v (tight τ v) ≡ weight (λ a → w (size a)) τ v
  weight-tight u64 _ = refl
  weight-tight (prod a b) (x , y) = cong₂ _+_ (weight-tight a x) (weight-tight b y)
  weight-tight (sum a b) (inl x) = weight-tight a x
  weight-tight (sum a b) (inr y) = weight-tight b y
  weight-tight (own a) x = cong (w (size a) +_) (weight-tight a x)

  -- 重さ `w` が大きさについて単調なら、中身の重さの和は、領域の重さの和を超えない。
  weight-room : (∀ {m n} → m ≤ n → w m ≤ w n) → (τ : Ty) (v : ⟦ τ ⟧) (r : Room τ v) →
    weight (λ a → w (size a)) τ v ≤ weightRoom τ v r
  weight-room _ u64 _ _ = ≤-refl
  weight-room mono (prod a b) (x , y) (r , s) =
    ≤-+-≤ (weight-room mono a x r) (weight-room mono b y s)
  weight-room mono (sum a b) (inl x) = weight-room mono a x
  weight-room mono (sum a b) (inr y) = weight-room mono b y
  weight-room mono (own a) x ((_ , p) , r) = ≤-+-≤ (mono p) (weight-room mono a x r)

  private
    -- `Copy` の型の値は、領域を所有しない。
    copy-rooms : (τ : Ty) → Copy τ → (v : ⟦ τ ⟧) (r : Room τ v) → weightRoom τ v r ≡ 0
    copy-rooms u64 _ _ _ = refl
    copy-rooms (prod a b) (ca , cb) (x , y) (r , s) =
      cong₂ _+_ (copy-rooms a ca x r) (copy-rooms b cb y s)
    copy-rooms (sum a b) (ca , _) (inl x) = copy-rooms a ca x
    copy-rooms (sum a b) (_ , cb) (inr y) = copy-rooms b cb y

    -- 所有する変数を二つに分けると、領域の重さも二つに分かれる。
    split-rooms : Split Δ u u₁ u₂ → (γ : Env Δ) (ρ : RoomEnv Δ γ) →
      weightRoomEnv Δ u γ ρ ≡ weightRoomEnv Δ u₁ γ ρ + weightRoomEnv Δ u₂ γ ρ
    split-rooms nil _ _ = refl
    split-rooms (left {τ = τ} s) (x , γ) (r , ρ) =
      cong (weightRoom τ x r +_) (split-rooms s γ ρ) ∙ +-assoc (weightRoom τ x r) _ _
    split-rooms (right {u₁ = u₁} {τ = τ} s) (x , γ) (r , ρ) =
      cong (weightRoom τ x r +_) (split-rooms s γ ρ) ∙
      swap-left (weightRoom τ x r) (weightRoomEnv _ u₁ γ ρ) _
    split-rooms (both {τ = τ} c s) (x , γ) (r , ρ) =
      let z = copy-rooms τ c x r
      in cong₂ _+_ z (split-rooms s γ ρ) ∙ sym (cong₂ (λ k₁ k₂ → k₁ + _ + (k₂ + _)) z z)
    split-rooms (skip s) (_ , γ) (_ , ρ) = split-rooms s γ ρ

    var-rooms : (x : Var Δ u i τ) (γ : Env Δ) (ρ : RoomEnv Δ γ) →
      weightRoom τ (get x γ) (getRoom x γ ρ) ≤ weightRoomEnv Δ u γ ρ
    var-rooms (here _) _ _ = ≤SumLeft
    var-rooms (there {o = false} _ x) (_ , γ) (_ , ρ) = var-rooms x γ ρ
    var-rooms (there {o = true} _ x) (_ , γ) (_ , ρ) = ≤-trans (var-rooms x γ ρ) ≤SumRight

    swap-right : (k m n : ℕ) → k + m + n ≡ k + n + m
    swap-right k m n = solveℕ!

    -- 二つの部分項に分けた領域を合わせる。
    combine : Split Δ u u₁ u₂ → (γ : Env Δ) (ρ : RoomEnv Δ γ) → m ≤ weightRoomEnv Δ u₁ γ ρ →
      n ≤ weightRoomEnv Δ u₂ γ ρ → m + n ≤ weightRoomEnv Δ u γ ρ
    combine s γ ρ p q = subst (_ ≤_) (sym (split-rooms s γ ρ)) (≤-+-≤ p q)

    -- 計算が触れない領域の重さ `k` を足す。
    frame : (k : ℕ) → m + n ≤ m' + n' → k + m + n ≤ k + m' + n'
    frame k p = subst2 _≤_ (+-assoc k _ _) (+-assoc k _ _) (≤-k+ {k = k} p)

  -- 確保しない導出は、所有する領域の重さの和を増やさない。
  bounded : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : RoomEnv Δ γ) (s : Stays d γ ρ) →
    allocs d γ ≡ 0 → weightRoom τ (denote d γ) (rooms d γ ρ .snd s) ≤ weightRoomEnv Δ u γ ρ

  -- 借りた場所を使う手続きでも同じである。場所にある値が所有する領域も、前と後の両方で数える。
  boundedCmd : (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) (r : Room a x) (ρ : RoomEnv Δ γ)
    (s : StaysCmd d x γ r ρ) → allocsCmd d x γ ≡ 0 →
    weightRoom (prod a τ) (act d x γ) (roomsCmd d x γ r ρ .snd s) ≤
      weightRoom a x r + weightRoomEnv Δ u γ ρ

  bounded (var x) γ ρ _ _ = var-rooms x γ ρ
  bounded (lit _) _ _ _ _ = zero-≤
  bounded (binop _ _ _) _ _ _ _ = zero-≤
  bounded (pair s d₁ d₂) γ ρ (s₁ , s₂ , _) z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in combine s γ ρ (bounded d₁ γ ρ s₁ z₁) (bounded d₂ γ ρ s₂ z₂)
  bounded (letPair {a = a} {b = b} s d₁ d₂) γ ρ (s₁ , s₂) z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
        (r₁ , r₂) = rooms d₁ γ ρ .snd s₁
    in ≤-trans (bounded d₂ _ _ s₂ z₂) (≤-trans
         (0 , swap-left (weightRoom b _ r₂) (weightRoom a _ r₁) _ ∙
           +-assoc (weightRoom a _ r₁) _ _)
         (combine s γ ρ (bounded d₁ γ ρ s₁ z₁) ≤-refl))
  bounded (inl d) = bounded d
  bounded (inr d) = bounded d
  bounded {τ = τ} (case {u₂ = u₂} {a = a} {b = b} s d d₁ d₂) γ ρ (s₀ , s₁) z =
    let (z₀ , z₁) = m+n≡0→m≡0×n≡0 {allocs d γ} z
    in ≤-trans (branch (denote d γ) _ s₁ z₁) (combine s γ ρ (bounded d γ ρ s₀ z₀) ≤-refl)
    where
    branch : (v : ⟦ sum a b ⟧) (r : Room (sum a b) v) (s : roomsCase d₁ d₂ γ ρ v r .fst) →
      ⊎.rec (λ x → allocs d₁ (x , γ)) (λ y → allocs d₂ (y , γ)) v ≡ 0 →
      weightRoom τ _ (roomsCase d₁ d₂ γ ρ v r .snd s) ≤
        weightRoom (sum a b) v r + weightRoomEnv _ u₂ γ ρ
    branch (inl x) r = bounded d₁ (x , γ) (r , ρ)
    branch (inr y) r = bounded d₂ (y , γ) (r , ρ)
  bounded (letIn s d₁ d₂) γ ρ (s₁ , s₂) z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in ≤-trans (bounded d₂ _ _ s₂ z₂) (combine s γ ρ (bounded d₁ γ ρ s₁ z₁) ≤-refl)
  bounded (alloc _) _ _ _ z = ⊥.rec (snotz z)
  bounded (free d) γ ρ (s , _) z = ≤-trans ≤SumRight (bounded d γ ρ s z)
  bounded (replace s d₁ d₂) γ ρ (s₁ , s₂ , _) z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocs d₁ γ} z
    in ≤-trans (0 , swap-right (w _) _ _)
         (combine s γ ρ (bounded d₁ γ ρ s₁ z₁) (bounded d₂ γ ρ s₂ z₂))
  bounded (borrow s d c) γ ρ (s₀ , s₁ , _) z =
    let (z₀ , z₁) = m+n≡0→m≡0×n≡0 {allocs d γ} z
    in ≤-trans (frame (w _) (boundedCmd c _ γ _ ρ s₁ z₁))
         (combine s γ ρ (bounded d γ ρ s₀ z₀) ≤-refl)

  boundedCmd {a = a} (exchange d) x γ r ρ (s , _) z =
    ≤-trans (0 , +-comm _ (weightRoom a x r)) (≤-k+ (bounded d γ ρ s z))
  boundedCmd (ret d) _ γ _ ρ (s , _) z = ≤-k+ (bounded d γ ρ s z)
  boundedCmd {a = a} (seq s c₁ c₂) x γ r ρ (s₁ , s₂) z =
    let (z₁ , z₂) = m+n≡0→m≡0×n≡0 {allocsCmd c₁ x γ} z
    in ≤-trans (boundedCmd c₂ _ _ _ _ s₂ z₂) (≤-trans (0 , +-assoc (weightRoom a _ _) _ _)
         (≤-trans (≤-+k (boundedCmd c₁ x γ r ρ s₁ z₁))
           (0 , sym (+-assoc (weightRoom a x r) _ _) ∙
             cong (weightRoom a x r +_) (sym (split-rooms s γ ρ)))))
  boundedCmd (onFst {a = a} {b = b} c) (x , y) γ (r , t) ρ (s , _) z =
    subst2 _≤_ (swap-right (weightRoom a _ _) _ _) (swap-right (weightRoom a x r) _ _)
      (≤-+k {k = weightRoom b y t} (boundedCmd c x γ r ρ s z))
  boundedCmd (onSnd {a = a} c) (x , y) γ (r , t) ρ (s , _) z =
    frame (weightRoom a x r) (boundedCmd c y γ t ρ s z)
  boundedCmd (onOwn c) x γ (_ , r) ρ (s , _) z = frame (w _) (boundedCmd c x γ r ρ s z)
  boundedCmd (onSum c₁ _) (inl x) = boundedCmd c₁ x
  boundedCmd (onSum _ c₂) (inr y) = boundedCmd c₂ y

  -- 重さ `w` が大きさについて単調なら、確保しない導出の出力の中身の重さの和は、
  -- 入力の領域の重さの和を超えない。
  room-bounded : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {ρ : (v : ⟦ σ ⟧) → Room σ v} → RoomInPlace σ τ ρ f →
    (∀ {m n} → m ≤ n → w m ≤ w n) → (v : ⟦ σ ⟧) →
    weight (λ a → w (size a)) τ (f v) ≤ weightRoom σ v (ρ v)
  room-bounded {τ = τ} {ρ = ρ} (_ , d , spec) mono v =
    let (e , z , s) = spec v
    in subst2 (λ x n → weight (λ a → w (size a)) τ x ≤ n) e (+-zero _)
         (≤-trans (weight-room mono τ _ _) (bounded d _ (ρ v , tt) s z))

  -- さらに、入力の領域がどれも中身とちょうど同じ大きさなら、中身の重さの和は増えない。
  tight-bounded : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → RoomInPlace σ τ (tight σ) f →
    (∀ {m n} → m ≤ n → w m ≤ w n) → (v : ⟦ σ ⟧) →
    weight (λ a → w (size a)) τ (f v) ≤ weight (λ a → w (size a)) σ v
  tight-bounded {σ = σ} p mono v = subst (_ ≤_) (weight-tight σ v) (room-bounded p mono v)
