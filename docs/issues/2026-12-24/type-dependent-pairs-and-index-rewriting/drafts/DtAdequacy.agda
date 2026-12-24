-- 下書き。台帳 1 番 (適合性) の証明である。
-- `DependentTyping` の予想の型 `Adequate` と `AdequateCmd` に、項を付ける (`adequate`、`adequateCmd`)。
-- 段 4 で、`SankhataTheory/DependentTyping.agda` に移す。
-- このフォルダに置いたままでは、検査に掛からない。
-- 検査のしかたと、移す先は、一つ上のフォルダの `handover.adoc` に書いてある。
module SankhataTheory.DtAdequacy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (just)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-comm)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64)
open import SankhataTheory.Allocator
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At; swap-at)
open import SankhataTheory.DependentTyping

private variable
  X Y : Type
  h : Heap Val
  Γ : Ctx
  u u₁ u₂ : Usage
  i : ℕ
  e : Tm
  c : Cmd
  p : Addr
  A A' B : Sem

-- `split` についての場合分け。`split v` を使って書いた主張は、二つの枝で示せばよい。
-- `n` は自然数を、`t` は型と値の組を作る `split v` の代わりである。
split-elim : ∀ {ℓ} (v : X ⊎ Y)
  (Goal : (((x : X) → v ≡ inl x → ℕ) → ((y : Y) → v ≡ inr y → ℕ) → ℕ) →
    (((x : X) → v ≡ inl x → Typed) → ((y : Y) → v ≡ inr y → Typed) → Typed) → Type ℓ) →
  ((x : X) (q : v ≡ inl x) → Goal (λ F _ → F x q) (λ F _ → F x q)) →
  ((y : Y) (q : v ≡ inr y) → Goal (λ _ G → G y q) (λ _ G → G y q)) →
  Goal (split v) (split v)
split-elim (inl x) Goal g₁ _ = g₁ x refl
split-elim (inr y) Goal _ g₂ = g₂ y refl

-- 環境の表現についての補題

REnvD-split : SplitD Γ u u₁ u₂ → ∀ {γ ρ} → REnvD Γ u γ ρ ⊢ REnvD Γ u₁ γ ρ ∗ REnvD Γ u₂ γ ρ
REnvD-split nil {ρ = []} ε = sep (disjoint-empty-left ∅) ε ε
REnvD-split nil {ρ = _ ∷ _} ()
REnvD-split (left s) {ρ = []} ()
REnvD-split (left s) {ρ = _ ∷ _} r = sep-assoc⁻ (sep-mono (λ x → x) (REnvD-split s) r)
REnvD-split (right s) {ρ = []} ()
REnvD-split (right s) {ρ = _ ∷ _} r = sep-left-comm (sep-mono (λ x → x) (REnvD-split s) r)
REnvD-split (both c s) {ρ = []} ()
REnvD-split (both c s) {ρ = _ ∷ _} r =
  sep-interchange (sep-mono (λ q → emp-dup (c _ q) q) (REnvD-split s) r)
REnvD-split (skip s) {ρ = []} ()
REnvD-split (skip s) {ρ = _ ∷ _} r = REnvD-split s r
REnvD-split (ghost s) r = REnvD-split s r

REnvD-discard : DiscardD Γ u → ∀ {γ ρ} → REnvD Γ u γ ρ ⊢ emp
REnvD-discard nil {ρ = []} r = r
REnvD-discard nil {ρ = _ ∷ _} ()
REnvD-discard (skip d) {ρ = []} ()
REnvD-discard (skip d) {ρ = _ ∷ _} r = REnvD-discard d r
REnvD-discard (copy c d) {ρ = []} ()
REnvD-discard (copy c d) {ρ = _ ∷ _} (sep _ r₁ r₂) = emp-union (c _ r₁) (REnvD-discard d r₂)
REnvD-discard (ghost d) r = REnvD-discard d r

REnvD-var : {P : ⟪ Γ ⟫ → Typed} → VarD Γ u i P → ∀ {γ ρ h} → REnvD Γ u γ ρ h →
  Σ[ w ∈ Val ] (lookup ρ i ≡ just w) × rep (P γ) w h
REnvD-var (here d) {ρ = []} ()
REnvD-var (here {S = S} d) {γ = γ} {ρ = w ∷ _} (sep dj r₁ r₂) =
  w , refl , sep-emp {P = S (γ .fst) .Rep (γ .snd) w} (sep dj r₁ (REnvD-discard d r₂))
REnvD-var (there {o = true} c x) {ρ = []} ()
REnvD-var (there {o = true} {P = P} c x) {γ = γ} {ρ = _ ∷ _} (sep dj r₁ r₂) =
  let (w , q , r) = REnvD-var x r₂ in
  w , q , emp-sep {P = rep (P (γ .fst)) w} (sep dj (c _ r₁) r)
REnvD-var (there {o = false} _ x) {ρ = []} ()
REnvD-var (there {o = false} _ x) {ρ = _ ∷ _} r = REnvD-var x r
REnvD-var (ghost x) r = REnvD-var x r

-- 場所の表現についての補題

-- 場所にある値の読み替え。
At-mono : ∀ {C : Val → Val} {x : A .Pure} {x' : A' .Pure} →
  (∀ {w} → A .Rep x w ⊢ A' .Rep x' w) → At p C A x ⊢ At p C A' x'
At-mono k (w , s) = w , sep-mono (λ z → z) k s

-- 領域全体を占める場所の表現は、領域を所有する値の表現である。
own-at : ∀ {x : A .Pure} → At p (λ w → w) A x ⊢ Own A .Rep x (addr p)
own-at (_ , r) = own r

-- 場所の表現を、焦点の表現と、焦点を書き換えたあとに場所の表現へ戻す分離含意とに分ける。
-- 焦点の型は、借りる前の `A` と、返すときの `A'` とで、違ってよい。

lend-fst : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x : A .Pure} {y : B .Pure} {x' : A' .Pure} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B .Rep y w₂) ⊢
    At p (λ w → C (pair w w₂)) A x ∗
      (At p (λ w → C (pair w w₂)) A' x' −∗ At p C (A' ▸ λ _ → B) (x' , y))
lend-fst C w₁ w₂ r = sep-mono (λ s → w₁ , s)
  (λ r₂ d (w , s) → pair w w₂ ,
    sep-mono (λ z → z) (λ z → pair (sep-comm z)) (sep-left-comm (sep d r₂ s)))
  (sep-assoc⁻ r)

lend-snd : (C : Val → Val) (w₁ w₂ : Val) → ∀ {x : A .Pure} {y : B .Pure} {y' : A' .Pure} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B .Rep y w₂) ⊢
    At p (λ w → C (pair w₁ w)) B y ∗
      (At p (λ w → C (pair w₁ w)) A' y' −∗ At p C (A ▸ λ _ → A') (x , y'))
lend-snd C w₁ w₂ r = sep-mono (λ s → w₂ , s)
  (λ r₁ d (w , s) → pair w₁ w , sep-mono (λ z → z) pair (sep-left-comm (sep d r₁ s)))
  (sep-assoc⁻ (sep-mono (λ z → z) sep-comm r))

lend-inl : (C : Val → Val) (w : Val) → ∀ {x : A .Pure} {x' : A' .Pure} →
  p ↦ C (inl w) ∗ A .Rep x w ⊢
    At p (λ w → C (inl w)) A x ∗ (At p (λ w → C (inl w)) A' x' −∗ At p C (A' ⊕ B) (inl x'))
lend-inl C w r = sep-comm
  (sep (disjoint-empty-left _) (λ d (w , s) → inl w , sep-mono (λ z → z) inl s) (w , r))

lend-inr : (C : Val → Val) (w : Val) → ∀ {y : B .Pure} {y' : A' .Pure} →
  p ↦ C (inr w) ∗ B .Rep y w ⊢
    At p (λ w → C (inr w)) B y ∗ (At p (λ w → C (inr w)) A' y' −∗ At p C (A ⊕ A') (inr y'))
lend-inr C w r = sep-comm
  (sep (disjoint-empty-left _) (λ d (w , s) → inr w , sep-mono (λ z → z) inr s) (w , r))

lend-own : (C : Val → Val) (q : Addr) (w : Val) → ∀ {x : A .Pure} {x' : A' .Pure} →
  p ↦ C (addr q) ∗ (q ↦ w ∗ A .Rep x w) ⊢
    At q (λ w → w) A x ∗ (At q (λ w → w) A' x' −∗ At p C (Own A') x')
lend-own C q w r = sep-comm (sep-mono (λ z d (_ , s) → addr q , sep d z (own s)) (λ s → w , s) r)

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open Allocator L
  open import SankhataTheory.Machine word64 L
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (hole-root; hole-part)
  open import SankhataTheory.Adequacy L using (triple-binop)
  open M using (_>>=_)

  private variable
    Z : Type
    k : ℕ
    o : Offset
    C : Val → Val
    E F F' G' : HProp Val
    Q : Z → HProp Val
    m : M Z

  -- 借用の規則。`P` を焦点 `F` と分離含意に分け、`m` に焦点だけを貸す。
  -- `m` が焦点を `F'` にして終わると、その断片は `G'` を満たす。
  triple-lend : ∀ {P : HProp Val} → P ⊢ F ∗ (F' −∗ G') →
    CountedTriple k (F ∗ E) m (λ r → F' ∗ Q r) → CountedTriple k (P ∗ E) m (λ r → G' ∗ Q r)
  triple-lend {F' = F'} {G' = G'} hP hm =
    triple-conseq
      (λ r → sep-assoc⁻ (sep-mono (λ z → z) sep-comm (sep-assoc (sep-mono hP (λ z → z) r))))
      (triple-frame (F' −∗ G') hm)
      (λ _ r → sep-mono {P' = G'} (wand-elim {P = F'} {Q = G'}) (λ z → z) (sep-assoc⁻ (sep-comm r)))

  -- 領域を所有する値から、アドレスと領域を取り出す。
  triple-matchOwn : ∀ {x : A .Pure} {g : Addr → M Z} (w : Val) →
    (∀ q → CountedTriple k (At q (λ w → w) A x ∗ E) (g q) Q) →
    CountedTriple k (Own A .Rep x w ∗ E) (matchAddr w g) Q
  triple-matchOwn _ H .spec _ f s (sep d (own r) hE) = H _ .spec _ f s (sep d (_ , r) hE)

  -- 領域を所有する値を解放すると、中身を表す値が残る。
  triple-free-own : ∀ {x : A .Pure} (w : Val) →
    CountedTriple 0 (Own A .Rep x w) (matchAddr w M.free) (A .Rep x)
  triple-free-own {A = A} {x = x} _ .spec h f s (own {p = q} {w = w'} r) =
    triple-conseq (λ z → z) (triple-frame (A .Rep x w') (triple-free q w'))
      (λ a t → let (e , hR) = lift-sep t in subst (λ a → A .Rep x a _) (sym e) hR) .spec h f s r

  -- 場所にある値を読む。読んだ値は、場所にある値そのものである。
  triple-load-at : (C : Val → Val) → Hole o C → (p : Addr) → ∀ {x : A .Pure} →
    CountedTriple 0 (At p C A x) (M.load (p , o)) (λ r → p ↦ C r ∗ A .Rep x r)
  triple-load-at {A = A} C hC p {x} .spec h f s (w , t) =
    triple-conseq (λ z → z) (triple-frame (A .Rep x w) (triple-load C hC p w))
      (λ r t' → let (e , t'') = lift-sep (sep-assoc t') in
        subst (λ a → (p ↦ C a ∗ A .Rep x a) _) (sym e) t'') .spec h f s t

  -- 和を表す値で分岐する。和の純粋な値が `inl x` に等しいと分かっているときは、左の枝だけが動く。
  triple-matchInl : ∀ {v : (A ⊕ B) .Pure} {x : A .Pure} → v ≡ inl x →
    {g₁ g₂ : Val → M Z} (w : Val) →
    (∀ w' → CountedTriple k (A .Rep x w' ∗ E) (g₁ w') Q) →
    CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q
  triple-matchInl {A = A} {B = B} {k = k} {E = E} {Q = Q} {x = x} q {g₁} {g₂} w H =
    subst (λ v → CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((A ⊕ B) .Rep (inl x) w ∗ E) (matchSum w g₁ g₂) Q
    base _ .spec _ f s (sep d (inl r) hE) = H _ .spec _ f s (sep d r hE)

  triple-matchInr : ∀ {v : (A ⊕ B) .Pure} {y : B .Pure} → v ≡ inr y →
    {g₁ g₂ : Val → M Z} (w : Val) →
    (∀ w' → CountedTriple k (B .Rep y w' ∗ E) (g₂ w') Q) →
    CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q
  triple-matchInr {A = A} {B = B} {k = k} {E = E} {Q = Q} {y = y} q {g₁} {g₂} w H =
    subst (λ v → CountedTriple k ((A ⊕ B) .Rep v w ∗ E) (matchSum w g₁ g₂) Q) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((A ⊕ B) .Rep (inr y) w ∗ E) (matchSum w g₁ g₂) Q
    base _ .spec _ f s (sep d (inr r) hE) = H _ .spec _ f s (sep d r hE)

  -- 場所にある和の中身を貸す。和の純粋な値が `inl x` に等しいと分かっているときである。
  triple-lend-inl : ∀ {v : (A ⊕ B) .Pure} {x : A .Pure} {x' : A' .Pure} → v ≡ inl x →
    {m₂ : M Z} (w : Val) →
    CountedTriple k (At p (λ w → C (inl w)) A x ∗ E) m
      (λ r → At p (λ w → C (inl w)) A' x' ∗ Q r) →
    CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E) (matchSum w (λ _ → m) (λ _ → m₂))
      (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)
  triple-lend-inl {A = A} {B = B} {A' = A'} {k = k} {p = p} {C = C} {E = E} {m = m} {Q = Q}
      {x = x} {x' = x'} q {m₂} w H =
    subst (λ v → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E)
      (matchSum w (λ _ → m) (λ _ → m₂)) (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep (inl x) w) ∗ E)
      (matchSum w (λ _ → m) (λ _ → m₂)) (λ r → At p C (A' ⊕ B) (inl x') ∗ Q r)
    base _ .spec h f s (sep dj (sep dj' z (inl {w = w'} r)) hE) =
      triple-lend (lend-inl {A = A} {A' = A'} {B = B} C w') H .spec h f s (sep dj (sep dj' z r) hE)

  triple-lend-inr : ∀ {v : (A ⊕ B) .Pure} {y : B .Pure} {y' : A' .Pure} → v ≡ inr y →
    {m₁ : M Z} (w : Val) →
    CountedTriple k (At p (λ w → C (inr w)) B y ∗ E) m
      (λ r → At p (λ w → C (inr w)) A' y' ∗ Q r) →
    CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E) (matchSum w (λ _ → m₁) (λ _ → m))
      (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)
  triple-lend-inr {A = A} {B = B} {A' = A'} {k = k} {p = p} {C = C} {E = E} {m = m} {Q = Q}
      {y = y} {y' = y'} q {m₁} w H =
    subst (λ v → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep v w) ∗ E)
      (matchSum w (λ _ → m₁) (λ _ → m)) (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)) (sym q) (base w)
    where
    base : ∀ w → CountedTriple k ((p ↦ C w ∗ (A ⊕ B) .Rep (inr y) w) ∗ E)
      (matchSum w (λ _ → m₁) (λ _ → m)) (λ r → At p C (A ⊕ A') (inr y') ∗ Q r)
    base _ .spec h f s (sep dj (sep dj' z (inr {w = w'} r)) hE) =
      triple-lend (lend-inr {B = B} {A' = A'} {A = A} C w') H .spec h f s (sep dj (sep dj' z r) hE)

  -- 適合性。`Adequate` と `AdequateCmd` の証明である。
  adequate : Adequate L
  adequateCmd : AdequateCmd L

  adequate (var {i = i} x) γ ρ .spec h f s hP hd hv =
    let (w , q , r) = REnvD-var x hP in
    w , h , s , cong (λ t → Maybe.rec (M.fail stuck) M.pure t (mem (h ∪ f) s)) q ,
      hd , hv , r , refl
  adequate (lit d) γ ρ = triple-pure λ hP → u64 (REnvD-discard d hP)
  adequate (binop {op = op} sp d₁ d₂) γ ρ =
    triple-bind₂ (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ) (triple-binop {op = op})
  adequate (pair {A = A} {B = B} sp d₁ d₂) γ ρ =
    triple-pair L {A = A γ} {B = B γ} (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ)
  adequate (letPair {A = A} {B = B} {f = f} sp d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d₁ γ ρ) λ w →
      triple-unpair L {A = A γ} {B = B γ} {x = f γ .fst} {y = f γ .snd} w λ w₁ w₂ →
        adequate d₂ ((γ , f γ .fst) , f γ .snd) (w₂ ∷ w₁ ∷ ρ)
  adequate (inl d) γ ρ = triple-then (adequate d γ ρ) λ _ → triple-pure λ r → inl r
  adequate (inr d) γ ρ = triple-then (adequate d γ ρ) λ _ → triple-pure λ r → inr r
  adequate {Γ = Γ} (case {u₂ = u₂} {e₁ = e₁} {e₂ = e₂} {A = A} {B = B} {s = s} {Q₁ = Q₁} {Q₂ = Q₂}
      sp d d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d γ ρ) λ w →
      split-elim (s γ)
        (λ n t → CountedTriple
          (n (λ x q → allocsD d₁ ((γ , x) , q)) (λ y q → allocsD d₂ ((γ , y) , q)))
          ((A γ ⊕ B γ) .Rep (s γ) w ∗ REnvD Γ u₂ γ ρ)
          (matchSum w (λ w' → run e₁ (w' ∷ ρ)) (λ w' → run e₂ (w' ∷ ρ)))
          (rep (t (λ x q → Q₁ ((γ , x) , q)) (λ y q → Q₂ ((γ , y) , q)))))
        (λ x q → triple-matchInl {A = A γ} {B = B γ} q w λ w' →
          adequate d₁ ((γ , x) , q) (w' ∷ ρ))
        (λ y q → triple-matchInr {A = A γ} {B = B γ} q w λ w' →
          adequate d₂ ((γ , y) , q) (w' ∷ ρ))
  adequate (letIn {P = P} sp d₁ d₂) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d₁ γ ρ) λ w →
      adequate d₂ (γ , P γ .val) (w ∷ ρ)
  adequate (alloc d) γ ρ =
    triple-count (+-comm (allocsD d γ) 1)
      (triple-bind (adequate d γ ρ) λ w →
        triple-bind-frame emp-sep⁻ (triple-alloc w) λ _ → triple-pure λ r → own r)
  adequate (free {A = A} d) γ ρ = triple-then (adequate d γ ρ) (triple-free-own {A = A γ})
  adequate (replace {A = A} {Q = Q} sp d₁ d₂) γ ρ =
    triple-bind₂ (REnvD-split sp) (adequate d₁ γ ρ) (adequate d₂ γ ρ) λ w₁ w₂ →
      triple-matchOwn {A = A γ} w₁ λ q →
        triple-then (swap-at L (A γ) (Q γ .ty) (λ w → w) hole-root q w₂) λ _ →
          triple-pure λ r → pair (sep-mono (own-at {A = Q γ .ty}) (λ z → z) r)
  adequate (borrow {A = A} {P' = P'} sp d c) γ ρ =
    triple-bind-frame (REnvD-split sp) (adequate d γ ρ) λ w →
      triple-matchOwn {A = A γ} w λ q →
        triple-then (adequateCmd c γ ρ q (λ w → w) hole-root) λ _ →
          triple-pure λ r → pair (sep-mono (own-at {A = P' γ .ty}) (λ z → z) r)
  adequate (sub d k) γ ρ = triple-conseq (λ z → z) (adequate d γ ρ) (λ _ → k γ)

  adequateCmd (exchange {P = P} {Q = Q} d) γ ρ p C hC =
    triple-count (+-zero _)
      (triple-bind-frame sep-comm (adequate d γ ρ) λ w →
        triple-conseq sep-comm (swap-at L (P γ .ty) (Q γ .ty) C hC p w) (λ _ r → r))
  adequateCmd (ret d) γ ρ p C hC =
    triple-conseq sep-comm (triple-frame _ (adequate d γ ρ)) (λ _ → sep-comm)
  adequateCmd (seq {S = S} sp c₁ c₂) γ ρ p C hC =
    triple-bind-frame (λ r → sep-assoc⁻ (sep-mono (λ z → z) (REnvD-split sp) r))
      (adequateCmd c₁ γ ρ p C hC) λ w →
        triple-conseq sep-assoc (adequateCmd c₂ (γ , S γ .val) (w ∷ ρ) p C hC) (λ _ r → r)
  adequateCmd (onFst {A = A} {B = B} {v = v} {P' = P'} d) γ ρ p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-lend (lend-fst {A = A γ} {B = B γ (v γ .fst)} {A' = P' γ .ty} C w₁ w₂)
      (adequateCmd d γ ρ p _ (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd (onSnd {A = A} {B = B} {v = v} {P' = P'} d) γ ρ p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-lend (lend-snd {A = A γ} {B = B γ (v γ .fst)} {A' = P' γ .ty} C w₁ w₂)
      (adequateCmd d γ ρ p _ (hole-part C π₂ (pair w₁) (λ _ → refl) hC))
      .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd {Γ = Γ} {u = u} (onOwn {c = c} {A = A} {x = x} {P' = P'} {Q = Q} d) γ ρ p C hC =
    triple-bind (triple-frame _ (triple-load-at {A = Own (A γ)} C hC p)) go
    where
    go : (w : Val) →
      CountedTriple (allocsCmdD d γ) ((p ↦ C w ∗ Own (A γ) .Rep (x γ) w) ∗ REnvD Γ u γ ρ)
        (matchAddr w λ q → runCmd c (q , []) ρ)
        (λ r → At p C (Own (P' γ .ty)) (P' γ .val) ∗ rep (Q γ) r)
    go _ .spec h f s (sep dj (sep dj' z (own {p = q} {w = w} r)) hE) =
      triple-lend (lend-own {A = A γ} {A' = P' γ .ty} C q w)
        (adequateCmd d γ ρ q (λ w → w) hole-root) .spec h f s (sep dj (sep dj' z r) hE)
  adequateCmd {Γ = Γ} {u = u} {o = o}
      (onSum {c₁ = c₁} {c₂ = c₂} {A = A} {B = B} {s = s} {P₁ = P₁} {Q₁ = Q₁} {P₂ = P₂} {Q₂ = Q₂}
        d₁ d₂) γ ρ p C hC =
    triple-bind (triple-frame _ (triple-load-at {A = A γ ⊕ B γ} C hC p)) λ w →
      split-elim (s γ)
        (λ n t → CountedTriple
          (n (λ x q → allocsCmdD d₁ (γ , x , q)) (λ y q → allocsCmdD d₂ (γ , y , q)))
          ((p ↦ C w ∗ (A γ ⊕ B γ) .Rep (s γ) w) ∗ REnvD Γ u γ ρ)
          (matchSum w (λ _ → runCmd c₁ (p , ι₁ ∷ o) ρ) (λ _ → runCmd c₂ (p , ι₂ ∷ o) ρ))
          (λ r →
            At p C
              (t (λ x q → (P₁ (γ , x , q) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , q) .val))
                (λ y q → (A γ ⊕ P₂ (γ , y , q) .ty) ∋ inr (P₂ (γ , y , q) .val)) .ty)
              (t (λ x q → (P₁ (γ , x , q) .ty ⊕ B γ) ∋ inl (P₁ (γ , x , q) .val))
                (λ y q → (A γ ⊕ P₂ (γ , y , q) .ty) ∋ inr (P₂ (γ , y , q) .val)) .val) ∗
            rep (t (λ x q → Q₁ (γ , x , q)) (λ y q → Q₂ (γ , y , q))) r))
        (λ x q → triple-lend-inl {A = A γ} {B = B γ} {A' = P₁ (γ , x , q) .ty} q w
          (adequateCmd d₁ (γ , x , q) ρ p _ (hole-part C ι₁ inl (λ _ → refl) hC)))
        (λ y q → triple-lend-inr {A = A γ} {B = B γ} {A' = P₂ (γ , y , q) .ty} q w
          (adequateCmd d₂ (γ , y , q) ρ p _ (hole-part C ι₂ inr (λ _ → refl) hC)))
  adequateCmd (post {P' = P'} {P″ = P″} d k₁ k₂) γ ρ p C hC =
    triple-conseq (λ z → z) (adequateCmd d γ ρ p C hC)
      (λ _ → sep-mono (At-mono {A = P' γ .ty} {A' = P″ γ .ty} (k₁ γ)) (k₂ γ))
  adequateCmd (pre {P₀ = P₀} {P = P} k d) γ ρ p C hC =
    triple-conseq (sep-mono (At-mono {A = P₀ γ .ty} {A' = P γ .ty} (k γ)) (λ z → z))
      (adequateCmd d γ ρ p C hC) (λ _ r → r)
