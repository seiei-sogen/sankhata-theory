-- 解放の回数
--
-- `Adequacy` は、機械が確保する回数を述べるが、解放する回数は述べない。
-- ここでは、解放の回数も数える割り当て器 `tallied` を定義し、その機械で項を動かす。
-- 数えた回数を捨てれば、どの項の実行も、`L` の機械での実行に等しい (`run-untally`)。
--
-- 割り当て器の状態が始めのヒープに合っているとして、次のことを示す。
-- - エラーを起こさずに終わる実行では、領域の数が、確保の回数だけ増え、解放の回数だけ減る
--   (`run-balance`)。項に型が付く必要はない。
-- - 型の付いた項は、ちょうど `frees d γ` 回解放する (`run-frees`、`closed-frees`)。
-- - 項がちょうど `k v` 回確保して純粋な関数を計算するなら、解放の回数は、
--   純粋な値と `k v` で決まる (`computes-frees`)。項に型が付く必要はない。
-- - 型の付いた項の中の、引数の型が `own` を含む呼び出しをすべて手で展開しても、
--   解放の回数は変わらない (`expand-frees`)。
--
-- 述べるのは合計の回数だけである。いつ解放するかは述べない。
-- 割り当て器 `L` は何でもよい。項についての帰納法は `Simulation` にある。
open import SankhataTheory.Allocator

module SankhataTheory.Freed (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (nothing; just)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _∸_; +-zero; +-suc; +-comm; inj-m+; discreteℕ)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; ≤-suc; ≤-trans; ≤SumLeft; ≤SumRight; ¬-<-zero; <→≢; <-split; ≤-∸-+-cancel)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; snd)
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Conservation using (conservation)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Renaming using (Ren; ValRel; ValRels; int; pair; inl; inr; addr)
open import SankhataTheory.Triple L
open import SankhataTheory.Adequacy L using (fundamental)
open import SankhataTheory.LowerBound L
open import SankhataTheory.Inline using (expand; expand-same)
import SankhataTheory.Machine word64 L as Plain

open Allocator L

-- 解放の回数も数える割り当て器。
-- 状態は、`L` の状態と、これまでに解放した回数の組である。ほかは、どれも `L` と同じである。
tallied : Allocator
tallied = record
  { State = State × ℕ
  ; start = start , 0
  ; pick = λ (s , _) → pick s
  ; taken = λ (s , i) → taken s , i
  ; released = λ a (s , i) → released a s , suc i
  ; count = λ (s , _) → count s
  ; Valid = λ h (s , _) → Valid h s
  ; start-valid = start-valid
  ; pick-free = pick-free
  ; taken-valid = taken-valid
  ; released-valid = released-valid
  ; write-valid = write-valid
  ; count-taken = λ (s , _) → count-taken s
  ; count-released = λ a (s , _) → count-released a s
  }

-- ここから先の `run`、`mem`、`ok`、`M` は、`tallied` の機械のものである。
-- `L` の機械のものには `Plain` を付ける。`CountedTriple` は、`L` の機械についての三つ組である。
open import SankhataTheory.Machine word64 tallied
open import SankhataTheory.Simulation tallied L
open Closed

private variable
  A : Type
  σ τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  w w' : Val
  h h' : Heap Val
  a : Addr
  s s' : State
  i i' j k m n N : ℕ
  P : HProp Val
  Q : A → HProp Val

-- `N` より小さいアドレスの並び。
upTo : ℕ → List Addr
upTo zero = []
upTo (suc N) = N ∷ upTo N

-- 十分大きいどの `N` でも、`P N` が成り立つ。
Eventually : (ℕ → Type) → Type
Eventually P = Σ[ M ∈ ℕ ] ∀ N → M ≤ N → P N

-- 解放の回数を捨てる。
untally : Mem → Plain.Mem
untally (mem h (s , _)) = Plain.mem h s

untallyRes : Res A → Plain.Res A
untallyRes (ok x μ) = Plain.ok x (untally μ)
untallyRes (error err) = Plain.error err

private
  -- アドレスを変えない付け替えで移り合う値は、等しい。
  ValRel-≡ : ValRel _≡_ w w' → w ≡ w'
  ValRel-≡ int = refl
  ValRel-≡ (pair p q) = cong₂ pair (ValRel-≡ p) (ValRel-≡ q)
  ValRel-≡ (inl p) = cong inl (ValRel-≡ p)
  ValRel-≡ (inr p) = cong inr (ValRel-≡ p)
  ValRel-≡ (addr p) = cong addr p

  ValRel-refl : (w : Val) → ValRel _≡_ w w
  ValRel-refl (int _) = int
  ValRel-refl (pair w₁ w₂) = pair (ValRel-refl w₁) (ValRel-refl w₂)
  ValRel-refl (inl w) = inl (ValRel-refl w)
  ValRel-refl (inr w) = inr (ValRel-refl w)
  ValRel-refl (addr _) = addr refl

  ValRels-refl : (ρ : List Val) → ValRels _≡_ ρ ρ
  ValRels-refl [] = tt
  ValRels-refl (w ∷ ρ) = ValRel-refl w , ValRels-refl ρ

  -- アドレス `a` に領域がある断片は、その領域と残りとの合併である。
  cut : (h : Heap Val) → h a ≡ just w → h ≡ single a w ∪ erase h a
  cut h e = take-cell e λ _ → erase-diff h

  apart : (a : Addr) (w : Val) (h : Heap Val) → Disjoint (single a w) (erase h a)
  apart a _ h = disjoint-single-left (erase-same h a)

  and₂ : {P Q S : ℕ → Type} → (∀ {N} → P N → Q N → S N) →
    Eventually P → Eventually Q → Eventually S
  and₂ f (M , p) (M' , q) =
    M + M' , λ N l → f (p N (≤-trans ≤SumLeft l)) (q N (≤-trans ≤SumRight l))

  beyond : (a : Addr) → Eventually (a <_)
  beyond a = suc a , λ _ lt → lt

  -- `N` より小さいアドレスに領域がなければ、領域の数は `0` である。
  live-none : (N : ℕ) → (∀ b → b < N → h b ≡ nothing) → live h (upTo N) ≡ 0
  live-none zero _ = refl
  live-none {h = h} (suc N) e =
    cong (Maybe.rec _ _) (e N ≤-refl) ∙ live-none {h = h} N λ b lt → e b (≤-suc lt)

  live-single : (w : Val) (N : ℕ) → a < N → live (single a w) (upTo N) ≡ 1
  live-single _ zero lt = ⊥.rec (¬-<-zero lt)
  live-single {a = a} w (suc N) lt with discreteℕ a N
  ... | yes e = cong suc (live-none N λ b lt' → single-diff w λ ab → <→≢ lt' (sym ab ∙ e))
  ... | no ne = live-single w N (⊎.rec (λ lt' → lt') (λ e → ⊥.rec (ne e)) (<-split lt))

  -- 領域を一つ足すと、領域の数が一つ増える。
  live-add : (w : Val) → h a ≡ nothing → a < N →
    live (single a w ∪ h) (upTo N) ≡ suc (live h (upTo N))
  live-add {h = h} {N = N} w e lt = live-union (disjoint-single-left {h = h} e) (upTo N) ∙
    cong (_+ live h (upTo N)) (live-single w N lt)

  -- 断片 `h` の領域は、ちょうど `n` 個である。
  Count : ℕ → Heap Val → Type
  Count n h = Eventually λ N → live h (upTo N) ≡ n

  count-empty : Count 0 ∅
  count-empty = 0 , λ N _ → live-none N λ _ _ → refl

  count-union : Disjoint h h' → Count m h → Count n h' → Count (m + n) (h ∪ h')
  count-union d = and₂ λ {N} p q → live-union d (upTo N) ∙ cong₂ _+_ p q

  R-count : ∀ {v} → R τ v w h → Count (cells τ v) h
  R-count (u64 ε) = count-empty
  R-count (prod (sep d r₁ r₂)) = count-union d (R-count r₁) (R-count r₂)
  R-count (inl r) = R-count r
  R-count (inr r) = R-count r
  R-count (own {w = w} {p = p} (sep d pts r)) =
    count-union d (suc p , live-single w) (R-count r)

  -- ヒープ `h₀` と、状態 `s₀` と、解放の回数 `i₀` から始める。
  module _ (h₀ : Heap Val) (s₀ : State) (i₀ : ℕ) where

    -- 割り当て器の状態はヒープに合っている。
    -- 領域の数は、始めてから、確保の回数だけ増え、解放の回数だけ減っている。
    Balanced : Mem → Type
    Balanced (mem h (s , i)) = Valid h s × Eventually λ N →
      live h (upTo N) + i + count s₀ ≡ live h₀ (upTo N) + i₀ + count s

    -- 二つの機械の結果の対応。解放の回数を捨てれば等しく、`Balanced` を保つ。
    Agree : (A → A → Type) → Mem → Res A → Plain.Res A → Type
    Agree T μ (ok x ν) (Plain.ok y ν') = T x y × (untally ν ≡ ν') × (Balanced μ → Balanced ν)
    Agree _ _ (error err) (Plain.error err') = err ≡ err'
    Agree _ _ _ _ = ⊥

    Follows : (Ren → A → A → Type) → Unit → M A → Plain.M A → Type
    Follows T _ c c' = ∀ μ → Agree (T _≡_) μ (c μ) (c' (untally μ))

    -- 機械の計算の作り方は、この対応を保つ。
    closed : Closed (λ (_ : Unit) → _≡_) Follows
    closed .pure-rel t _ = t , refl , λ b → b
    closed .fail-rel _ = refl
    closed .bind-rel {U = U} {m = c} {m' = c'} {k = g} {k' = g'} hc hg μ
      with c μ | c' (untally μ) | hc μ
    ... | error _ | Plain.error _ | p = p
    ... | ok x ν | Plain.ok y ν' | t , p , f with g x ν | g' y ν'
      | subst (λ ν' → Agree (U _≡_) ν (g x ν) (g' y ν')) p (hg (λ _ _ p → p) t ν)
    ... | error _ | Plain.error _ | p' = p'
    ... | ok _ _ | Plain.ok _ _ | t' , p' , f' = t' , p' , λ b → f' (f b)
    closed .alloc-rel {w = w} hw (mem h (s , i)) =
      refl , cong (λ w → Plain.mem (insert h (pick s) w) (taken s)) (ValRel-≡ hw) ,
      λ (v , q) →
        subst (λ h → Balanced (mem h (taken s , i))) (sym (insert≡single-union h (pick s) w))
          (taken-valid w v , and₂ (λ {N} lt q →
            cong (λ n → n + i + count s₀) (live-add w (pick-free v) lt) ∙ cong suc q ∙
            sym (+-suc _ _) ∙ cong (live h₀ (upTo N) + i₀ +_) (sym (count-taken s)))
            (beyond (pick s)) q)
    closed .free-rel {a = a} p =
      subst (λ b → Follows ValRel tt (M.free a) (Plain.M.free b)) p go
      where
      go : Follows ValRel tt (M.free a) (Plain.M.free a)
      go (mem h (s , i)) with h a | inspect h a
      ... | nothing | _ = refl
      ... | just w | [ e ]ᵢ = ValRel-refl w , refl , λ b →
        let (v , q) = subst (λ h → Balanced (mem h (s , i))) (cut h e) b in
        released-valid a w (apart a w h) v , and₂ (λ {N} lt q →
          cong (_+ count s₀) (+-suc _ i) ∙
          cong (λ n → n + i + count s₀) (sym (live-add w (erase-same h a) lt)) ∙ q ∙
          cong (live h₀ (upTo N) + i₀ +_) (sym (count-released a s))) (beyond a) q
    closed .load-rel {a = a} o p =
      subst (λ b → Follows ValRel tt (M.load (a , o)) (Plain.M.load (b , o))) p go
      where
      go : Follows ValRel tt (M.load (a , o)) (Plain.M.load (a , o))
      go (mem h _) with h a
      ... | nothing = refl
      ... | just c with focusAt o c
      ... | nothing = refl
      ... | just (w , _) = ValRel-refl w , refl , λ b → b
    closed .swap-rel {a = a} {w = w} o p hw = subst2
      (λ b w' → Follows ValRel tt (M.swap (a , o) w) (Plain.M.swap (b , o) w')) p (ValRel-≡ hw) go
      where
      go : Follows ValRel tt (M.swap (a , o) w) (Plain.M.swap (a , o) w)
      go (mem h (s , i)) with h a | inspect h a
      ... | nothing | _ = refl
      ... | just c | [ e ]ᵢ with focusAt o c
      ... | nothing = refl
      ... | just (old , g) = ValRel-refl old , refl , λ b →
        let (v , q) = subst (λ h → Balanced (mem h (s , i))) (cut h e) b in
        subst (λ h → Balanced (mem h (s , i)))
          (sym (cong (λ h → insert h a (g w)) (cut h e) ∙ insert-single-union a c (g w) _))
          (write-valid a c (g w) v , and₂ (λ lt q → cong (λ n → n + i + count s₀)
            (live-add (g w) (erase-same h a) lt ∙ sym (live-add c (erase-same h a) lt)) ∙ q)
            (beyond a) q)

    follows : (e : Tm) (ρ : List Val) → Follows ValRel tt (run e ρ) (Plain.run e ρ)
    follows e ρ = run-rel closed e (ValRels-refl ρ)

-- 解放の回数を数えても、機械の動きは変わらない。エラーで止まる実行も同じである。
-- 項に型が付く必要も、割り当て器の状態がヒープに合っている必要もない。
run-untally : (e : Tm) (ρ : List Val) (μ : Mem) →
  untallyRes (run e ρ μ) ≡ Plain.run e ρ (untally μ)
run-untally e ρ μ with run e ρ μ | Plain.run e ρ (untally μ) | follows ∅ start 0 e ρ μ
... | ok _ _ | Plain.ok _ _ | p , q , _ = cong₂ Plain.ok (ValRel-≡ p) q
... | error _ | Plain.error _ | p = cong Plain.error p

-- 領域の数の収支。割り当て器の状態が始めのヒープに合っていて、実行がエラーを起こさずに終わるとする。
-- このとき、領域の数は、確保の回数だけ増え、解放の回数だけ減る。
-- 始めの領域は無限個でもよい。だから、`N` より小さいアドレスにある領域だけを数える。
-- 等式は、十分大きいどの `N` でも成り立つ。
run-balance : (e : Tm) (ρ : List Val) → Valid h s →
  run e ρ (mem h (s , i)) ≡ ok w (mem h' (s' , i')) →
  Eventually λ N → live h' (upTo N) + i' + count s ≡ live h (upTo N) + i + count s'
run-balance {h = h} {s = s} {i = i} e ρ v eq
  with Plain.run e ρ (Plain.mem h s) | subst (λ r → Agree h s i (ValRel _≡_) (mem h (s , i)) r
    (Plain.run e ρ (Plain.mem h s))) eq (follows h s i e ρ (mem h (s , i)))
... | Plain.ok _ _ | _ , _ , f = f (v , 0 , λ _ _ → refl) .snd

-- 解放の回数も述べる三つ組。`tallied` の機械の計算 `c` について、`CountedTriple` と同じことを言い、
-- さらに、`c` がちょうど `j` 回解放することを言う。
-- 解放した回数は、始めの状態では `i` で、終わりの状態では `j + i` である。
TalliedTriple : (k j : ℕ) → HProp Val → M A → (A → HProp Val) → Type
TalliedTriple {A = A} k j P c Q = ∀ h f s i → P h → Disjoint h f → Valid (h ∪ f) s →
  Σ[ a ∈ A ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
    (c (mem (h ∪ f) (s , i)) ≡ ok a (mem (h' ∪ f) (s' , j + i))) × (count s' ≡ k + count s) ×
      Disjoint h' f × Valid (h' ∪ f) s' × Q a h'

private
  -- 解放の回数を捨てた結果から、もとの結果が、回数を除いて決まる。
  retally : (r : Res A) {x : A} → untallyRes r ≡ Plain.ok x (Plain.mem h s) →
    Σ[ i ∈ ℕ ] r ≡ ok x (mem h (s , i))
  retally (ok _ (mem _ (_ , i))) p =
    i , λ t → let μ = Plain.ok-inj-mem p t in
      ok (Plain.ok-inj-val p t) (mem (μ .Plain.heap) (μ .Plain.next , i))
  retally (error _) p = ⊥.rec (Plain.ok≢error (sym p))

  -- 解放の回数を、二つの等式から求める。`l` はフレームの領域の数に、`c` は始めの状態の `count` に使う。
  cancel : (l c : ℕ) → n + j ≡ m + k → n + l + i' + c ≡ m + l + i + (k + c) → i' ≡ j + i
  cancel {n = n} {j = j} {m = m} {k = k} {i' = i'} {i = i} l c balance r =
    inj-m+ {m = n + l + c} (
      n + l + c + i' ≡⟨ solveℕ! ⟩
      n + l + i' + c ≡⟨ r ⟩
      m + l + i + (k + c) ≡⟨ solveℕ! ⟩
      m + k + (l + i + c) ≡⟨ cong (_+ (l + i + c)) (sym balance) ⟩
      n + j + (l + i + c) ≡⟨ solveℕ! ⟩
      n + l + c + (j + i) ∎)

  -- 事前条件と事後条件が領域の数を決めるなら、確保の回数が、解放の回数を決める。
  counted-frees : (e : Tm) {ρ : List Val} → (∀ {h} → P h → Count m h) →
    (∀ {x h} → Q x h → Count n h) → n + j ≡ m + k →
    CountedTriple k P (Plain.run e ρ) Q → TalliedTriple k j P (run e ρ) Q
  counted-frees {m = m} {n = n} {j = j} {k = k} e {ρ} hP hQ balance H h f s i p d v =
    let (x , h' , s' , eq , d' , v' , q , ec) = H .spec h f s p d v
        (i' , eq') = retally _ (run-untally e ρ (mem (h ∪ f) (s , i)) ∙ eq)
        whole : ∀ {h k} N → Disjoint h f → live h (upTo N) ≡ k →
          live (h ∪ f) (upTo N) ≡ k + live f (upTo N)
        whole N d z = live-union d (upTo N) ∙ cong (_+ live f (upTo N)) z
        (M , same-frees) = and₂ (λ {N} r (z , z') →
            cancel {n = n} {m = m} (live f (upTo N)) (count s) balance
              (cong (λ n → n + i' + count s) (sym (whole N d' z')) ∙ r ∙
                cong₂ (λ m c → m + i + c) (whole N d z) ec))
          (run-balance e ρ v eq') (and₂ _,_ (hP p) (hQ q))
    in x , h' , s' , eq' ∙ cong (λ i → ok x (mem (h' ∪ f) (s' , i))) (same-frees M ≤-refl) ,
       ec , d' , v' , q

  -- 環境の断片の領域は、ちょうど `cellsEnv Δ u γ` 個である。
  REnv-count : (Δ : List Ty) (u : Usage) (γ : Env Δ) (ρ : List Val) →
    REnv Δ u γ ρ h → Count (cellsEnv Δ u γ) h
  REnv-count [] [] _ [] ε = count-empty
  REnv-count (_ ∷ Δ) (true ∷ u) (_ , γ) (_ ∷ ρ) (sep d r rs) =
    count-union d (R-count r) (REnv-count Δ u γ ρ rs)
  REnv-count (_ ∷ Δ) (false ∷ u) (_ , γ) (_ ∷ ρ) r = REnv-count Δ u γ ρ r

-- 型の付いた項の実行は、ちょうど `allocs d γ` 回確保し、`frees d γ` 回解放する。
run-frees : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  TalliedTriple (allocs d γ) (frees d γ) (REnv Δ u γ ρ) (run e ρ) (R τ (denote d γ))
run-frees {Δ = Δ} {u = u} {e = e} d γ ρ =
  counted-frees e (REnv-count Δ u γ ρ) R-count (conservation d γ) (fundamental d γ ρ)

-- 閉じたプログラムを、空のヒープから動かす。
-- 終わりの状態が数えている解放の回数は、`frees d tt` である。
closed-frees : (d : HasType [] [] e τ) → Σ[ w ∈ Val ] Σ[ h ∈ Heap Val ] Σ[ s ∈ State ]
  (run e [] init ≡ ok w (mem h (s , frees d tt))) × (count s ≡ allocs d tt + count start) ×
    R τ (denote d tt) w h
closed-frees d =
  let (w , h , s , eq , c , _ , _ , r) =
        run-frees d tt [] ∅ ∅ start 0 ε (disjoint-empty-left ∅) start-valid
  in w , h , s , eq ∙ cong₂ (λ h i → ok w (mem h (s , i))) (union-empty h) (+-zero _) , c , r

-- `L` の機械で、項 `e` が、ちょうど `k v` 回確保して純粋な関数 `g` を計算するとする。
-- このとき、解放の回数 `j` は、純粋な値と `k v` だけで決まる。項に型が付く必要はない。
computes-frees : (e : Tm) {g : ⟦ σ ⟧ → ⟦ τ ⟧} {k : ⟦ σ ⟧ → ℕ} →
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple (k v) (R σ v w) (Plain.run e (w ∷ [])) (R τ (g v))) →
  (v : ⟦ σ ⟧) → let j = (cells σ v + k v) ∸ cells τ (g v) in
  (j + cells τ (g v) ≡ cells σ v + k v) ×
    ((w : Val) → TalliedTriple (k v) j (R σ v w) (run e (w ∷ [])) (R τ (g v)))
computes-frees {τ = τ} e {g} H v =
  let p = ≤-∸-+-cancel (counted-lower-bound e H v)
  in p , λ w → counted-frees e R-count R-count (+-comm (cells τ (g v)) _ ∙ p) (H v w)

-- 引数の型が `own` を含む呼び出しをすべて手で展開した項も、同じ回数だけ確保し、同じ回数だけ解放する。
expand-frees : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  let Spec : Tm → Type
      Spec e = TalliedTriple (allocs d γ) (frees d γ) (REnv Δ u γ ρ) (run e ρ)
        (R τ (denote d γ))
  in Spec e × Spec (expand d)
expand-frees {Δ = Δ} {u = u} {τ = τ} d γ ρ =
  let (d' , p , q) = expand-same d in
  run-frees d γ ρ ,
  transport (λ t → TalliedTriple (q onAlloc γ t) (q onFree γ t) (REnv Δ u γ ρ) (run (expand d) ρ)
    (R τ (p γ t))) (run-frees d' γ ρ)
