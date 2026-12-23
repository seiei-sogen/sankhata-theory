-- 純粋な関数を計算しない計算
--
-- 三つ組 `Triple` はフレームが変わらないことを言う。
-- しかし、モナド `M` の計算がフレームを読むことは妨げない。
-- 次の三つの計算は、`σ` の表現を `u64` の表現に移すが、純粋な関数を計算しない。
-- どれも、対象言語の項ではなく、モナド `M` の任意の計算、つまり Agda の関数 `Val → M Val` である。
-- 機械は、解放したアドレスを再利用しないもの (`bump`) である。
--
-- - `addrOf` は、結果が入力の置き場所による。どの項の実行とも一致しない (`not-run-addrOf`)。
-- - `freshAddr` は、結果が次に確保するアドレスによる。
-- - `anyLive` は、結果がフレームによる。
--
-- だから、降下 (`Descent.descent`) の仮定から、付け替えについての不変性を外せない。
-- `anyLive` はメモリ全体の付け替えについて不変なので、その不変性 `GlobalAddrInvariant` では、
-- 降下は成り立たない (`not-descent-globalAddrInvariant`)。
module SankhataTheory.NotInvariant where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_; false≢true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; zero; suc; znots)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; ¬-<-zero; <-split)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using ()
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Renaming
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Triple bump
open import SankhataTheory.Coherence bump using (R-agree)
open import SankhataTheory.Invariance bump bump-renamable
open import SankhataTheory.Descent bump using (descent-value)

open M using (_>>=_)
open MemRel

private
  word0≢1 : ¬ fromℕ 0 ≡ fromℕ 1
  word0≢1 p = znots (cong toℕ p)

  lift-emp : {p : Type} → ⌜ p ⌝ ⊢ emp {A = Val}
  lift-emp (lift _) = ε

-- 結果が置き場所による計算

-- アドレス `p` の領域を解放し、`p` を機械整数として返す。アドレスでない入力ではエラーで止まる。
addrOf : Val → M Val
addrOf (addr p) = M.free p >>= λ _ → M.pure (int (fromℕ p))
addrOf _ = M.fail stuck

-- `addrOf` は、アドレス `p` にある値から、その値によらず `p` を表す結果を返す。
addrOf-triple : (v : ⟦ own u64 ⟧) (p : Addr) →
  Triple (R (own u64) v (addr p)) (addrOf (addr p)) (R u64 (fromℕ p))
addrOf-triple v p =
  forget (triple-then (triple-conseq cell (triple-free p (int v)) (λ _ q → q)) λ _ →
    triple-pure λ q → u64 (lift-emp q))
  where
  cell : R (own u64) v (addr p) ⊢ p ↦ int v
  cell (own (sep d pts (u64 ε))) = sep-emp {P = p ↦ int v} (sep d pts ε)

-- `addrOf` は振る舞いが良い。エラーなく停止し、所有する領域を解放し、結果は機械整数を表す。
addrOf-spec : (v : ⟦ own u64 ⟧) (w : Val) →
  Triple (R (own u64) v w) (addrOf w) (λ w' → ex λ n → R u64 n w')
addrOf-spec v _ .spec h f n hR@(own {p = p} _) hd hn =
  let (a , h' , n' , e , hd' , hn' , q) = addrOf-triple v p .spec h f n hR hd hn
  in a , h' , n' , e , hd' , hn' , fromℕ p , q

-- 入力が `0` を表すときでも、`addrOf` の結果が表す純粋な値は一つに決まらない。
addrOf-not-const :
  ¬ (Σ[ y ∈ ⟦ u64 ⟧ ] ∀ w → Triple (R (own u64) (fromℕ 0) w) (addrOf w) (R u64 y))
addrOf-not-const (y , H) = word0≢1 (sym (r 0) ∙ r 1)
  where
  r : (p : Addr) → y ≡ fromℕ p
  r p =
    let h = single p (int (fromℕ 0)) ∪ ∅
        hR : R (own u64) (fromℕ 0) (addr p) h
        hR = own (sep (disjoint-empty-right _) pts (u64 ε))
        hd = disjoint-empty-right h
        hn = fresh-union (fresh-union (fresh-single ≤-refl) (fresh-empty (suc p)))
               (fresh-empty (suc p))
        (_ , _ , _ , e₁ , _ , _ , r₁) = H (addr p) .spec h ∅ (suc p) hR hd hn
        (_ , _ , _ , e₂ , _ , _ , r₂) = addrOf-triple (fromℕ 0) p .spec h ∅ (suc p) hR hd hn
    in R-agree e₁ e₂ r₁ r₂

-- `addrOf` は純粋な関数を計算しない。
addrOf-not-pure :
  ¬ (Σ[ g ∈ (⟦ own u64 ⟧ → ⟦ u64 ⟧) ] ∀ v w → Triple (R (own u64) v w) (addrOf w) (R u64 (g v)))
addrOf-not-pure (g , H) = addrOf-not-const (g (fromℕ 0) , H (fromℕ 0))

-- `addrOf` は、アドレスの付け替えについて不変でない。
addrOf-not-addrInvariant : ¬ AddrInvariant addrOf
addrOf-not-addrInvariant h =
  addrOf-not-const (descent-value bump-renamable h _ (addrOf-spec (fromℕ 0)))

-- どの項の実行も `addrOf` と一致しない。項に型が付くかどうかによらない。
not-run-addrOf : (e : Tm) → ¬ (∀ w → run e (w ∷ []) ≡ addrOf w)
not-run-addrOf e he = addrOf-not-addrInvariant (subst AddrInvariant (funExt he) (run-invariant e))

-- 結果が次に確保するアドレスによる計算

-- 領域を確保してすぐ解放し、そのアドレスを機械整数として返す。入力は使わない。
freshAddr : Val → M Val
freshAddr _ = M.alloc (int (fromℕ 0)) >>= λ a → M.free a >>= λ _ → M.pure (int (fromℕ a))

-- 次に確保するアドレス `n` に領域がなければ、`freshAddr` は `n` を機械整数として返し、
-- ヒープを変えずに `next` を一つ進める。
freshAddr-apply : (w : Val) {h : Heap Val} {n : Addr} → h n ≡ nothing →
  freshAddr w (mem h n) ≡ ok (int (fromℕ n)) (mem h (suc n))
freshAddr-apply _ {h} {n} hn =
  cong (λ o → M.bindRes
      (Maybe.rec (error (invalidFree n)) (λ w → ok w (mem (erase h' n) (suc n))) o)
      (λ _ → M.pure (int (fromℕ n)))) (insert-same h n c) ∙
  cong (λ H → ok (int (fromℕ n)) (mem H (suc n)))
    (cong (λ H → erase H n) (insert≡single-union h n c) ∙
      erase-single-union {a = n} {w = c} (disjoint-single-left hn))
  where
  c = int (fromℕ 0)
  h' = insert h n c

-- `freshAddr` も振る舞いが良い。確保した領域を解放し、結果は機械整数を表す。
freshAddr-spec : (v : ⟦ u64 ⟧) (w : Val) →
  Triple (R u64 v w) (freshAddr w) (λ w' → ex λ n → R u64 n w')
freshAddr-spec v w =
  forget (triple-then (triple-conseq (R-copy tt) (triple-alloc (int (fromℕ 0))) (λ _ q → q)) λ a →
    triple-then (triple-free a (int (fromℕ 0))) λ _ →
      triple-pure λ q → fromℕ a , u64 (lift-emp q))

-- 入力が `0` を表すときでも、`freshAddr` の結果が表す純粋な値は一つに決まらない。
freshAddr-not-const :
  ¬ (Σ[ y ∈ ⟦ u64 ⟧ ] ∀ w → Triple (R u64 (fromℕ 0) w) (freshAddr w) (R u64 y))
freshAddr-not-const (y , H) = word0≢1 (sym (r 0) ∙ r 1)
  where
  r : (n : Addr) → y ≡ fromℕ n
  r n =
    let w = int (fromℕ 0)
        (_ , _ , _ , e , _ , _ , hR) =
          H w .spec ∅ ∅ n (u64 ε) (disjoint-empty-left ∅) (fresh-empty n)
    in R-agree {f = ∅} {h₂ = ∅} e (freshAddr-apply w {h = ∅} {n = n} refl) hR (u64 ε)

-- `freshAddr` は純粋な関数を計算しない。
freshAddr-not-pure :
  ¬ (Σ[ g ∈ (⟦ u64 ⟧ → ⟦ u64 ⟧) ] ∀ v w → Triple (R u64 v w) (freshAddr w) (R u64 (g v)))
freshAddr-not-pure (g , H) = freshAddr-not-const (g (fromℕ 0) , H (fromℕ 0))

-- `freshAddr` は、アドレスの付け替えについて不変でない。
freshAddr-not-addrInvariant : ¬ AddrInvariant freshAddr
freshAddr-not-addrInvariant h =
  freshAddr-not-const (descent-value bump-renamable h _ (freshAddr-spec (fromℕ 0)))

-- 結果がフレームによる計算

-- 二つのメモリは、`β` で全体が付け替わる。
-- `MemRel` に加えて、どちらの側の領域も、どれも `β` に結ばれている。
MemIso : Ren → Mem → Mem → Type
MemIso β σ₁ σ₂ =
  MemRel β σ₁ σ₂ × (∀ a c → σ₁ .heap a ≡ just c → Σ[ b ∈ Addr ] β a b) ×
    (∀ b c → σ₂ .heap b ≡ just c → Σ[ a ∈ Addr ] β a b)

-- メモリ全体の付け替えについての不変性。
-- `AddrInvariant` と違い、付け替えは両側のすべての領域を結ぶ。フレームも付け替えの対象になる。
GlobalAddrInvariant : (Val → M Val) → Type₁
GlobalAddrInvariant m =
  ∀ β w₁ w₂ σ₁ σ₂ → ValRel β w₁ w₂ → MemIso β σ₁ σ₂ →
    ResRel MemIso ValRel β (m w₁ σ₁) (m w₂ σ₂)

-- `n` より前のアドレスに、領域が一つでもあるか。
anyBelow : Heap Val → ℕ → Bool
anyBelow h zero = false
anyBelow h (suc n) = Maybe.rec (anyBelow h n) (λ _ → true) (h n)

private
  anyBelow-intro : ∀ {h a c} n → a < n → h a ≡ just c → anyBelow h n ≡ true
  anyBelow-intro zero lt _ = ⊥.rec (¬-<-zero lt)
  anyBelow-intro {h} {a} {c} (suc n) lt ea =
    ⊎.rec (λ lt' → keep (h n) (anyBelow-intro n lt' ea))
      (λ en → cong (Maybe.rec (anyBelow h n) (λ _ → true)) (subst (λ k → h k ≡ just c) en ea))
      (<-split lt)
    where
    keep : (o : Maybe Val) → anyBelow h n ≡ true → Maybe.rec (anyBelow h n) (λ _ → true) o ≡ true
    keep nothing x = x
    keep (just _) _ = refl

  anyBelow-elim : ∀ {h} n → anyBelow h n ≡ true →
    Σ[ a ∈ Addr ] Σ[ c ∈ Val ] (a < n) × (h a ≡ just c)
  anyBelow-elim zero x = ⊥.rec (false≢true x)
  anyBelow-elim {h} (suc n) = go (h n) refl
    where
    go : (o : Maybe Val) → h n ≡ o → Maybe.rec (anyBelow h n) (λ _ → true) o ≡ true →
      Σ[ a ∈ Addr ] Σ[ c ∈ Val ] (a < suc n) × (h a ≡ just c)
    go (just c) eo _ = n , c , ≤-refl , eo
    go nothing _ x = let (a , c , lt , ea) = anyBelow-elim n x in a , c , ≤-suc lt , ea

  bool-iff : (x y : Bool) → (x ≡ true → y ≡ true) → (y ≡ true → x ≡ true) → x ≡ y
  bool-iff true true _ _ = refl
  bool-iff false false _ _ = refl
  bool-iff true false f _ = sym (f refl)
  bool-iff false true _ g = g refl

  -- 右にある値には、左にも対応する値がある。
  MaybeRel-just⁻ : {A B : Type} {r : A → B → Type} (o₁ : Maybe A) (o₂ : Maybe B) {b : B} →
    o₂ ≡ just b → MaybeRel r o₁ o₂ → Σ[ a ∈ A ] o₁ ≡ just a
  MaybeRel-just⁻ (just a) (just _) _ _ = a , refl
  MaybeRel-just⁻ nothing nothing p _ = ⊥.rec (¬nothing≡just p)
  MaybeRel-just⁻ (just _) nothing _ ()
  MaybeRel-just⁻ nothing (just _) _ ()

-- 次に確保するアドレスより前に領域が一つでもあれば `1` を、なければ `0` を返す。
-- メモリには触れない。
anyLive : Val → M Val
anyLive _ σ = ok (int (if anyBelow (σ .heap) (σ .next) then fromℕ 1 else fromℕ 0)) σ

-- `anyLive` は、全体の付け替えについて不変である。
anyLive-globalAddrInvariant : GlobalAddrInvariant anyLive
anyLive-globalAddrInvariant β _ _ σ₁ σ₂ _ hσ@(hr , tot₁ , tot₂) =
  β , le-refl β ,
  subst (λ x → ValRel β (int (if b₁ then fromℕ 1 else fromℕ 0))
      (int (if x then fromℕ 1 else fromℕ 0)))
    (bool-iff b₁ b₂ to from) int ,
  hσ
  where
  b₁ = anyBelow (σ₁ .heap) (σ₁ .next)
  b₂ = anyBelow (σ₂ .heap) (σ₂ .next)
  to : b₁ ≡ true → b₂ ≡ true
  to x =
    let (a , c , _ , ea) = anyBelow-elim (σ₁ .next) x
        (b , hab) = tot₁ a c ea
        (_ , eb , _) = MaybeRel-just (σ₁ .heap a) (σ₂ .heap b) ea (hr .cells hab)
    in anyBelow-intro (σ₂ .next) (hr .state hab .snd) eb
  from : b₂ ≡ true → b₁ ≡ true
  from x =
    let (b , c , _ , eb) = anyBelow-elim (σ₂ .next) x
        (a , hab) = tot₂ b c eb
        (_ , ea) = MaybeRel-just⁻ (σ₁ .heap a) (σ₂ .heap b) eb (hr .cells hab)
    in anyBelow-intro (σ₁ .next) (hr .state hab .fst) ea

-- `anyLive` は振る舞いが良い。エラーなく停止し、メモリに触れず、結果は機械整数を表す。
anyLive-spec : (v : ⟦ u64 ⟧) (w : Val) →
  Triple (R u64 v w) (anyLive w) (λ r → ex λ y → R u64 y r)
anyLive-spec v w .spec h f n hR hd hn = _ , h , n , refl , hd , hn , _ , u64 (R-copy tt hR)

-- 入力が `0` を表すときでも、`anyLive` の結果が表す純粋な値は一つに決まらない。
anyLive-not-const :
  ¬ (Σ[ y ∈ ⟦ u64 ⟧ ] ∀ w → Triple (R u64 (fromℕ 0) w) (anyLive w) (R u64 y))
anyLive-not-const (y , H) =
  let w = int (fromℕ 0)
      F = single 0 w
      (_ , _ , _ , e₀ , _ , _ , r₀) =
        H w .spec ∅ ∅ 0 (u64 ε) (disjoint-empty-left ∅) (fresh-empty 0)
      (_ , _ , _ , e₁ , _ , _ , r₁) =
        H w .spec ∅ F 1 (u64 ε) (disjoint-empty-left F) (fresh-single ≤-refl)
      y≡0 : y ≡ fromℕ 0
      y≡0 = R-agree {f = ∅} {h₂ = ∅} e₀ refl r₀ (u64 ε)
      y≡1 : y ≡ fromℕ 1
      y≡1 = R-agree {f = F} {h₂ = ∅} e₁ refl r₁ (u64 ε)
  in word0≢1 (sym y≡0 ∙ y≡1)

-- `anyLive` は純粋な関数を計算しない。
anyLive-not-pure :
  ¬ (Σ[ g ∈ (⟦ u64 ⟧ → ⟦ u64 ⟧) ] ∀ v w → Triple (R u64 v w) (anyLive w) (R u64 (g v)))
anyLive-not-pure (g , H) = anyLive-not-const (g (fromℕ 0) , H (fromℕ 0))

-- `anyLive` は、アドレスの付け替えについて不変でない。
anyLive-not-addrInvariant : ¬ AddrInvariant anyLive
anyLive-not-addrInvariant h =
  anyLive-not-const (descent-value bump-renamable h _ (anyLive-spec (fromℕ 0)))

-- メモリ全体の付け替えについて不変な計算が、`u64` の表現を `u64` の表現に移すとする。
-- それでも、純粋な関数を計算するとは限らない。
not-descent-globalAddrInvariant :
  ¬ ((m : Val → M Val) → GlobalAddrInvariant m →
    (∀ v w → Triple (R u64 v w) (m w) (λ r → ex λ y → R u64 y r)) →
    Σ[ f ∈ (⟦ u64 ⟧ → ⟦ u64 ⟧) ] ∀ v w → Triple (R u64 v w) (m w) (R u64 (f v)))
not-descent-globalAddrInvariant H =
  anyLive-not-pure (H anyLive anyLive-globalAddrInvariant anyLive-spec)
