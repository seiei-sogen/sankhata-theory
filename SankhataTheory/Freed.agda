-- 解放の回数
--
-- `Adequacy` は、機械が確保する回数を述べるが、解放する回数は述べない。
-- ここでは、解放の回数も数える割り当て器 `tallied` を定義し、その機械で項を動かす。
-- 数えた回数を捨てれば、どの項の実行も、`L` の機械での実行に等しい (`run-untally`)。
--
-- 始めのヒープの領域が有限個で、割り当て器の状態がヒープに合っているとして、次のことを示す。
-- - エラーを起こさずに終わる実行では、残る領域の数と解放の回数の和が、
--   始めの領域の数と確保の回数の和に等しい (`run-balance`)。項に型が付く必要はない。
-- - 型の付いた項は、ちょうど `frees d γ` 回解放する (`run-frees`)。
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
open import Cubical.Data.Maybe using (nothing; just)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; +-suc; +-comm; inj-m+; inj-+m; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-antisym; ≤-∸-+-cancel)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; snd)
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

-- ここから先の `run` などは、`tallied` の機械のものである。`L` の機械の名前には `Plain` を付ける。
open import SankhataTheory.Machine word64 tallied
open import SankhataTheory.Simulation tallied L
open Closed

private variable
  A B : Type
  σ τ : Ty
  Δ : List Ty
  u : Usage
  e : Tm
  w w' : Val
  h h' : Heap Val
  a b : Addr
  s s' : State
  i i' j k l m n : ℕ
  P : HProp Val
  Q : A → HProp Val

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

  -- 断片の領域の数は、一つに決まる。
  size-unique : Size m h → Size n h → m ≡ n
  size-unique z z' = ≤-antisym (below z z') (below z' z)
    where
    below : Size m h → Size n h → m ≤ n
    below z z' = let (_ , l , c) = z' .cover in subst (_ ≤_) l (size-≤-length z c)

  -- アドレス `a` に領域がある断片は、その領域と残りとの合併である。
  cut : (h : Heap Val) → h a ≡ just w → h ≡ single a w ∪ erase h a
  cut h e = take-cell e λ _ → erase-diff h

  apart : (a : Addr) (w : Val) (h : Heap Val) → Disjoint (single a w) (erase h a)
  apart a _ h = disjoint-single-left (erase-same h a)

  -- 有限の並びで覆える断片には、領域の数がある。
  covered-size : (xs : List Addr) → Covers xs h → Σ[ n ∈ ℕ ] Size n h
  covered-size [] c = 0 , subst (Size 0) (funExt λ a → sym (c a tt)) size-empty
  covered-size {h = h} (x ∷ xs) c with h x | inspect h x
  ... | nothing | [ e ]ᵢ = covered-size xs go
    where
    go : Covers xs h
    go a out with discreteℕ x a
    ... | yes p = cong h (sym p) ∙ e
    ... | no ne = c a (ne , out)
  ... | just w | [ e ]ᵢ =
    let (n , z) = covered-size xs go
    in suc n , subst (Size (suc n)) (sym (cut h e)) (size-union (apart x w h) (size-single x w) z)
    where
    go : Covers xs (erase h x)
    go a out with discreteℕ x a
    ... | yes _ = refl
    ... | no ne = c a (ne , out)

  -- 領域を一つ取り除くと、領域の数が一つ減る。
  size-erase : h a ≡ just w → Size n h → Σ[ m ∈ ℕ ] Size m (erase h a) × (n ≡ suc m)
  size-erase {h = h} {a = a} {w = w} e z =
    let (xs , _ , c) = z .cover
        (m , z') = covered-size {h = erase h a} xs λ b out →
          orElse≡nothing (single a w b) (erase h a b) (sym (funExt⁻ (cut h e) b) ∙ c b out) .snd
    in m , z' ,
       size-unique (subst (Size _) (cut h e) z) (size-union (apart a w h) (size-single a w) z')

  -- `m` 個の領域と、状態 `s₀` と、解放の回数 `i₀` から始める。
  module _ (m : ℕ) (s₀ : State) (i₀ : ℕ) where

    -- 割り当て器の状態はヒープに合っていて、領域は `n` 個ある。
    -- 始めてから、`j` 回解放し、`k` 回確保した。
    Balanced : Mem → Type
    Balanced (mem h (s , i)) = Valid h s × (Σ[ n ∈ ℕ ] Σ[ j ∈ ℕ ] Σ[ k ∈ ℕ ]
      Size n h × (i ≡ j + i₀) × (count s ≡ k + count s₀) × (n + j ≡ m + k))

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
      λ (v , n , j , k , z , p , q , r) →
        subst (λ h → Balanced (mem h (taken s , i))) (sym (insert≡single-union h (pick s) w))
          (taken-valid w v , suc n , j , suc k ,
           size-union (disjoint-single-left (pick-free v)) (size-single (pick s) w) z ,
           p , count-taken s ∙ cong suc q , cong suc r ∙ sym (+-suc m k))
    closed .free-rel {a = a} p =
      subst (λ b → Follows ValRel tt (M.free a) (Plain.M.free b)) p go
      where
      go : Follows ValRel tt (M.free a) (Plain.M.free a)
      go (mem h (s , i)) with h a | inspect h a
      ... | nothing | _ = refl
      ... | just w | [ e ]ᵢ = ValRel-refl w , refl , λ (v , n , j , k , z , p , q , r) →
        let (n' , z' , c) = size-erase e z in
        released-valid a w (apart a w h) (subst (λ h → Valid h s) (cut h e) v) ,
        n' , suc j , k , z' , cong suc p , count-released a s ∙ q ,
        +-suc n' j ∙ cong (_+ j) (sym c) ∙ r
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
      ... | just (old , g) = ValRel-refl old , refl , λ (v , n , j , k , z , p , q , r) →
        let (n' , z' , c') = size-erase e z in
        subst (λ h → Balanced (mem h (s , i)))
          (sym (cong (λ h → insert h a (g w)) (cut h e) ∙ insert-single-union a c (g w) _))
          (write-valid a c (g w) (subst (λ h → Valid h s) (cut h e) v) ,
           suc n' , j , k , size-union (apart a (g w) h) (size-single a (g w)) z' ,
           p , q , cong (_+ j) (sym c') ∙ r)

    follows : (e : Tm) (ρ : List Val) → Follows ValRel tt (run e ρ) (Plain.run e ρ)
    follows e ρ = run-rel closed e (ValRels-refl ρ)

-- 解放の回数を数えても、機械の動きは変わらない。エラーで止まる実行も同じである。
-- 項に型が付く必要も、割り当て器の状態がヒープに合っている必要もない。
run-untally : (e : Tm) (ρ : List Val) (μ : Mem) →
  untallyRes (run e ρ μ) ≡ Plain.run e ρ (untally μ)
run-untally e ρ μ with run e ρ μ | Plain.run e ρ (untally μ) | follows 0 start 0 e ρ μ
... | ok _ _ | Plain.ok _ _ | p , q , _ = cong₂ Plain.ok (ValRel-≡ p) q
... | error _ | Plain.error _ | p = cong Plain.error p

-- 領域の数の収支。
-- `m` 個の領域から始めた実行が、`j` 回解放し、`k` 回確保して、`n` 個の領域を残す。
run-balance : (e : Tm) (ρ : List Val) → Size m h → Valid h s →
  run e ρ (mem h (s , i)) ≡ ok w (mem h' (s' , i')) →
  Σ[ n ∈ ℕ ] Σ[ j ∈ ℕ ] Σ[ k ∈ ℕ ]
    Size n h' × (i' ≡ j + i) × (count s' ≡ k + count s) × (n + j ≡ m + k)
run-balance {m = m} {h = h} {s = s} {i = i} e ρ z v eq
  with Plain.run e ρ (Plain.mem h s) | subst (λ r → Agree m s i (ValRel _≡_) (mem h (s , i)) r
    (Plain.run e ρ (Plain.mem h s))) eq (follows m s i e ρ (mem h (s , i)))
... | Plain.ok _ _ | _ , _ , f = f (v , m , 0 , 0 , z , refl , refl , refl) .snd

-- 解放の回数も述べる三つ組。
-- `CountedTriple` の言うことに加えて、計算 `c` がちょうど `j` 回解放することを言う。
-- 解放した回数は、始めの状態では `i` で、終わりの状態では `j + i` である。
-- ただし、フレーム `f` の領域は有限個だと仮定する。
TalliedTriple : (k j : ℕ) → HProp Val → M A → (A → HProp Val) → Type
TalliedTriple {A = A} k j P c Q = ∀ h f l s i → P h → Size l f → Disjoint h f → Valid (h ∪ f) s →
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

  -- 事前条件と事後条件が領域の数を決めるなら、確保の回数が、解放の回数を決める。
  counted-frees : (e : Tm) {ρ : List Val} → (∀ {h} → P h → Size m h) →
    (∀ {x h} → Q x h → Size n h) → n + j ≡ m + k →
    CountedTriple k P (Plain.run e ρ) Q → TalliedTriple k j P (run e ρ) Q
  counted-frees {m = m} {n = n} {j = j} {k = k} e {ρ} hP hQ balance H h f l s i p z d v =
    let (x , h' , s' , eq , d' , v' , q , ec) = H .spec h f s p d v
        (_ , eq') = retally _ (run-untally e ρ (mem (h ∪ f) (s , i)) ∙ eq)
        (n₁ , j₁ , k₁ , z₁ , ej , ek , r) = run-balance e ρ (size-union d (hP p) z) v eq'
        same-frees : j₁ ≡ j
        same-frees = inj-m+ {m = n + l} (
          n + l + j₁ ≡⟨ cong (_+ j₁) (size-unique (size-union d' (hQ q) z) z₁) ∙ r ⟩
          m + l + k₁ ≡⟨ cong (m + l +_) (inj-+m (sym ek ∙ ec)) ⟩
          m + l + k ≡⟨ solveℕ! ⟩
          m + k + l ≡⟨ cong (_+ l) (sym balance) ⟩
          n + j + l ≡⟨ solveℕ! ⟩
          n + l + j ∎)
    in x , h' , s' ,
       eq' ∙ cong (λ i → ok x (mem (h' ∪ f) (s' , i))) (ej ∙ cong (_+ i) same-frees) ,
       ec , d' , v' , q

  -- 環境の断片の領域は、ちょうど `cellsEnv Δ u γ` 個である。
  REnv-size : (Δ : List Ty) (u : Usage) (γ : Env Δ) (ρ : List Val) →
    REnv Δ u γ ρ h → Size (cellsEnv Δ u γ) h
  REnv-size [] [] _ [] ε = size-empty
  REnv-size (_ ∷ Δ) (true ∷ u) (_ , γ) (_ ∷ ρ) (sep d r rs) =
    size-union d (R-size r) (REnv-size Δ u γ ρ rs)
  REnv-size (_ ∷ Δ) (false ∷ u) (_ , γ) (_ ∷ ρ) r = REnv-size Δ u γ ρ r

-- 型の付いた項の実行は、ちょうど `allocs d γ` 回確保し、`frees d γ` 回解放する。
run-frees : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  TalliedTriple (allocs d γ) (frees d γ) (REnv Δ u γ ρ) (run e ρ) (R τ (denote d γ))
run-frees {Δ = Δ} {u = u} {e = e} d γ ρ =
  counted-frees e (REnv-size Δ u γ ρ) R-size (conservation d γ) (fundamental d γ ρ)

-- `L` の機械で、項 `e` が、ちょうど `k v` 回確保して純粋な関数 `g` を計算するとする。
-- このとき、解放の回数 `j` は、純粋な値と `k v` だけで決まる。項に型が付く必要はない。
computes-frees : (e : Tm) {g : ⟦ σ ⟧ → ⟦ τ ⟧} {k : ⟦ σ ⟧ → ℕ} →
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple (k v) (R σ v w) (Plain.run e (w ∷ [])) (R τ (g v))) →
  (v : ⟦ σ ⟧) → let j = (cells σ v + k v) ∸ cells τ (g v) in
  (j + cells τ (g v) ≡ cells σ v + k v) ×
    ((w : Val) → TalliedTriple (k v) j (R σ v w) (run e (w ∷ [])) (R τ (g v)))
computes-frees {τ = τ} e {g} H v =
  let p = ≤-∸-+-cancel (counted-lower-bound e H v)
  in p , λ w → counted-frees e R-size R-size (+-comm (cells τ (g v)) _ ∙ p) (H v w)

-- 引数の型が `own` を含む呼び出しをすべて手で展開した項も、同じ回数だけ確保し、同じ回数だけ解放する。
expand-frees : (d : HasType Δ u e τ) (γ : Env Δ) (ρ : List Val) →
  let Spec : Tm → Type
      Spec e = TalliedTriple (allocs d γ) (frees d γ) (REnv Δ u γ ρ) (run e ρ)
        (R τ (denote d γ))
  in Spec e × Spec (expand d)
expand-frees {Δ = Δ} {u = u} {τ = τ} d γ ρ =
  let (d' , p , q) = expand-same d in
  run-frees d γ ρ ,
  counted-frees (expand d) (REnv-size Δ u γ ρ) R-size (conservation d γ)
    (subst2 (λ k v → CountedTriple k (REnv Δ u γ ρ) (Plain.run (expand d) ρ) (R τ v))
      (q onAlloc γ) (p γ) (fundamental d' γ ρ))
