-- 確保の回数の下界
--
-- 項の実行が増やす領域の数は、確保の回数を超えない (`run-size`)。
-- だから、純粋な値 `v` の表現から始めて `v'` の表現を残す実行は、
-- 少なくとも `cells τ v' ∸ cells σ v` 回確保する (`lower-bound`、`computes-lower-bound`)。
-- 確保しない項が計算する純粋な関数は、領域の数を増やさない (`in-place-cells`)。
--
-- 項に型が付くことは仮定しない。割り当て器 `L` は何でもよい。
--
-- 証明では、実行が確保したアドレスを並びに集める。並びの長さは、確保の回数に等しい。
-- 実行のあとに領域があるアドレスには、始めから領域があったか、そのアドレスがこの並びに現れる。
open import SankhataTheory.Allocator

module SankhataTheory.LowerBound (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; []; _∷_; _++_; length; length++)
open import Cubical.Data.Maybe as Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat
  using (ℕ; suc; _+_; _∸_; +-zero; +-suc; +-comm; +-assoc; inj-+m; ∸+; discreteℕ)
open import Cubical.Data.Nat.Order
  using (_≤_; zero-≤; suc-≤-suc; ≤-refl; ≤-suc; ≤-trans; ≤-+k; ≤-+-≤; ≤-∸-≤)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Symbolic L using (Computes; layout-triple)

open Allocator L
open M using (_>>=_)

private variable
  A B : Type
  σ τ : Ty
  a p : Addr
  w w' : Val
  h h' h₁ h₂ f : Heap Val
  s s' : State
  xs ys : List Addr
  m n : ℕ

infix 4 _∉_

-- アドレス `a` は、並び `xs` に現れない。
_∉_ : Addr → List Addr → Type
a ∉ [] = Unit
a ∉ x ∷ xs = (¬ x ≡ a) × (a ∉ xs)

∉-++ : (xs : List Addr) → a ∉ xs ++ ys → (a ∉ xs) × (a ∉ ys)
∉-++ [] out = tt , out
∉-++ (_ ∷ xs) (ne , out) = let (out₁ , out₂) = ∉-++ xs out in (ne , out₁) , out₂

-- 計算が、ヒープ `H` と状態 `s` から始めて結果を返したとする。
-- このとき、確保の回数と同じ長さの並び `xs` がある。
-- 計算のあとに領域があるアドレスには、始めから領域があったか、そのアドレスが `xs` に現れる。
-- エラーで止まる計算には、何も課さない。
Grows : Heap Val → State → Res A → Type
Grows H s (ok _ (mem H' s')) = Σ[ xs ∈ List Addr ]
  (count s' ≡ length xs + count s) × (∀ a → a ∉ xs → H a ≡ nothing → H' a ≡ nothing)
Grows _ _ (error _) = Unit

-- 計算 `m` が増やす領域の数は、どのメモリから始めても、確保の回数を超えない。
-- レコードで包むのは、計算を型検査器が推論できるようにするためである。
record Bounded (m : M A) : Type where
  field
    grows : ∀ H s → Grows H s (m (mem H s))

open Bounded public

bounded-pure : {x : A} → Bounded (M.pure x)
bounded-pure .grows _ _ = [] , refl , λ _ _ e → e

bounded-fail : {e : Err} → Bounded {A = A} (M.fail e)
bounded-fail .grows _ _ = tt

-- 逐次合成では、確保したアドレスの並びをつなぐ。
bounded-bind : {m : M A} {k : A → M B} → Bounded m → (∀ x → Bounded (k x)) → Bounded (m >>= k)
bounded-bind {m = m} {k} hm hk .grows H s with m (mem H s) | hm .grows H s
... | error _ | _ = tt
... | ok x (mem H₁ s₁) | xs , c , g with k x (mem H₁ s₁) | hk x .grows H₁ s₁
... | error _ | _ = tt
... | ok _ _ | ys , c' , g' =
  ys ++ xs ,
  c' ∙ cong (length ys +_) c ∙ +-assoc (length ys) (length xs) (count s) ∙
    cong (_+ count s) (sym (length++ ys xs)) ,
  λ a out e → let (out₁ , out₂) = ∉-++ ys out in g' a out₁ (g a out₂ e)

bounded-alloc : Bounded (M.alloc w)
bounded-alloc {w = w} .grows H s =
  pick s ∷ [] , count-taken s , λ _ (ne , _) e → insert-diff H w ne ∙ e

bounded-free : Bounded (M.free p)
bounded-free {p = p} .grows H s with H p
... | nothing = tt
... | just _ = [] , count-released p s , go
  where
  go : ∀ a → a ∉ [] → H a ≡ nothing → erase H p a ≡ nothing
  go a _ e with discreteℕ p a
  ... | yes _ = refl
  ... | no _ = e

bounded-load : (q : Place) → Bounded (M.load q)
bounded-load (p , o) .grows H s with H p
... | nothing = tt
... | just r with focusAt o r
... | nothing = tt
... | just _ = [] , refl , λ _ _ e → e

-- 書き換えるアドレスには、始めから領域がある。
bounded-swap : (q : Place) → Bounded (M.swap q w)
bounded-swap {w = w} (p , o) .grows H s with H p | inspect H p
... | nothing | _ = tt
... | just r | [ live ]ᵢ with focusAt o r
... | nothing = tt
... | just (_ , k) = [] , refl , λ a _ e →
  insert-diff H (k w) (λ pa → ¬just≡nothing (sym live ∙ cong H pa ∙ e)) ∙ e

bounded-matchInt : (w : Val) {k : Word64 → M A} → (∀ n → Bounded (k n)) → Bounded (matchInt w k)
bounded-matchInt (int n) hk = hk n
bounded-matchInt (pair _ _) _ = bounded-fail
bounded-matchInt (inl _) _ = bounded-fail
bounded-matchInt (inr _) _ = bounded-fail
bounded-matchInt (addr _) _ = bounded-fail

bounded-matchPair : (w : Val) {k : Val → Val → M A} → (∀ w₁ w₂ → Bounded (k w₁ w₂)) →
  Bounded (matchPair w k)
bounded-matchPair (pair w₁ w₂) hk = hk w₁ w₂
bounded-matchPair (int _) _ = bounded-fail
bounded-matchPair (inl _) _ = bounded-fail
bounded-matchPair (inr _) _ = bounded-fail
bounded-matchPair (addr _) _ = bounded-fail

bounded-matchSum : (w : Val) {k₁ k₂ : Val → M A} → (∀ w → Bounded (k₁ w)) → (∀ w → Bounded (k₂ w)) →
  Bounded (matchSum w k₁ k₂)
bounded-matchSum (inl w) hk₁ _ = hk₁ w
bounded-matchSum (inr w) _ hk₂ = hk₂ w
bounded-matchSum (int _) _ _ = bounded-fail
bounded-matchSum (pair _ _) _ _ = bounded-fail
bounded-matchSum (addr _) _ _ = bounded-fail

bounded-matchAddr : (w : Val) {k : Addr → M A} → (∀ p → Bounded (k p)) → Bounded (matchAddr w k)
bounded-matchAddr (addr p) hk = hk p
bounded-matchAddr (int _) _ = bounded-fail
bounded-matchAddr (pair _ _) _ = bounded-fail
bounded-matchAddr (inl _) _ = bounded-fail
bounded-matchAddr (inr _) _ = bounded-fail

-- どの項の実行でも、増える領域の数は確保の回数を超えない。項に型が付く必要はない。
run-bounded : (e : Tm) (ρ : List Val) → Bounded (run e ρ)

-- 借りた場所を使う手続きの実行も同じである。
runCmd-bounded : (c : Cmd) (q : Place) (ρ : List Val) → Bounded (runCmd c q ρ)

run-bounded (var i) ρ with lookup ρ i
... | nothing = bounded-fail
... | just _ = bounded-pure
run-bounded (lit _) _ = bounded-pure
run-bounded (binop _ e₁ e₂) ρ =
  bounded-bind (run-bounded e₁ ρ) λ w₁ → bounded-bind (run-bounded e₂ ρ) λ w₂ →
    bounded-matchInt w₁ λ _ → bounded-matchInt w₂ λ _ → bounded-pure
run-bounded (pair e₁ e₂) ρ =
  bounded-bind (run-bounded e₁ ρ) λ _ → bounded-bind (run-bounded e₂ ρ) λ _ → bounded-pure
run-bounded (letPair e₁ e₂) ρ =
  bounded-bind (run-bounded e₁ ρ) λ w → bounded-matchPair w λ w₁ w₂ → run-bounded e₂ (w₂ ∷ w₁ ∷ ρ)
run-bounded (inl e) ρ = bounded-bind (run-bounded e ρ) λ _ → bounded-pure
run-bounded (inr e) ρ = bounded-bind (run-bounded e ρ) λ _ → bounded-pure
run-bounded (case e e₁ e₂) ρ =
  bounded-bind (run-bounded e ρ) λ w →
    bounded-matchSum w (λ w' → run-bounded e₁ (w' ∷ ρ)) (λ w' → run-bounded e₂ (w' ∷ ρ))
run-bounded (letIn e₁ e₂) ρ = bounded-bind (run-bounded e₁ ρ) λ w → run-bounded e₂ (w ∷ ρ)
run-bounded (alloc e) ρ =
  bounded-bind (run-bounded e ρ) λ _ → bounded-bind bounded-alloc λ p → bounded-pure {x = addr p}
run-bounded (free e) ρ =
  bounded-bind (run-bounded e ρ) λ w → bounded-matchAddr w λ _ → bounded-free
run-bounded (replace e₁ e₂) ρ =
  bounded-bind (run-bounded e₁ ρ) λ w₁ → bounded-bind (run-bounded e₂ ρ) λ _ →
    bounded-matchAddr w₁ λ p → bounded-bind (bounded-swap (p , [])) λ _ → bounded-pure
run-bounded (borrow e c) ρ =
  bounded-bind (run-bounded e ρ) λ w →
    bounded-matchAddr w λ p → bounded-bind (runCmd-bounded c (p , []) ρ) λ _ → bounded-pure

runCmd-bounded (exchange e) q ρ = bounded-bind (run-bounded e ρ) λ _ → bounded-swap q
runCmd-bounded (ret e) _ ρ = run-bounded e ρ
runCmd-bounded (seq c₁ c₂) q ρ =
  bounded-bind (runCmd-bounded c₁ q ρ) λ w → runCmd-bounded c₂ q (w ∷ ρ)
runCmd-bounded (onFst c) (p , o) ρ = runCmd-bounded c (p , π₁ ∷ o) ρ
runCmd-bounded (onSnd c) (p , o) ρ = runCmd-bounded c (p , π₂ ∷ o) ρ
runCmd-bounded (onOwn c) q ρ =
  bounded-bind (bounded-load q) λ w → bounded-matchAddr w λ p → runCmd-bounded c (p , []) ρ
runCmd-bounded (onSum c₁ c₂) (p , o) ρ =
  bounded-bind (bounded-load (p , o)) λ w →
    bounded-matchSum w (λ _ → runCmd-bounded c₁ (p , ι₁ ∷ o) ρ)
      (λ _ → runCmd-bounded c₂ (p , ι₂ ∷ o) ρ)

-- 並び `xs` は断片 `h` を覆う。`h` に領域があるアドレスは、どれも `xs` に現れる。
Covers : List Addr → Heap Val → Type
Covers xs h = ∀ a → a ∉ xs → h a ≡ nothing

-- 並び `xs` の要素のうち、`h` に領域があるアドレスの数。二度現れるアドレスは、二つと数える。
live : Heap Val → List Addr → ℕ
live h [] = 0
live h (x ∷ xs) = Maybe.rec (live h xs) (λ _ → suc (live h xs)) (h x)

live-≤-length : (h : Heap Val) (xs : List Addr) → live h xs ≤ length xs
live-≤-length h [] = ≤-refl
live-≤-length h (x ∷ xs) with h x
... | nothing = ≤-suc (live-≤-length h xs)
... | just _ = suc-≤-suc (live-≤-length h xs)

-- 交わらない断片を合わせると、数は足し算になる。
live-union : Disjoint h₁ h₂ → (xs : List Addr) → live (h₁ ∪ h₂) xs ≡ live h₁ xs + live h₂ xs
live-union d [] = refl
live-union {h₁ = h₁} {h₂} d (x ∷ xs) with h₁ x | h₂ x | d x
... | nothing | nothing | _ = live-union d xs
... | nothing | just _ | _ = cong suc (live-union d xs) ∙ sym (+-suc _ _)
... | just _ | nothing | _ = cong suc (live-union d xs)
... | just _ | just _ | inl e = ⊥.rec (¬just≡nothing e)
... | just _ | just _ | inr e = ⊥.rec (¬just≡nothing e)

-- 断片 `h` の領域は、ちょうど `n` 個である。
-- 長さ `n` の並びで覆うことができ、`h` を覆うどの並びも、`h` に領域があるアドレスを `n` 個以上含む。
record Size (n : ℕ) (h : Heap Val) : Type where
  field
    cover : Σ[ xs ∈ List Addr ] (length xs ≡ n) × Covers xs h
    least : ∀ xs → Covers xs h → n ≤ live h xs

open Size public

size-≤-length : Size n h → Covers xs h → n ≤ length xs
size-≤-length {h = h} {xs = xs} z c = ≤-trans (z .least xs c) (live-≤-length h xs)

size-empty : Size 0 ∅
size-empty .cover = [] , refl , λ _ _ → refl
size-empty .least _ _ = zero-≤

size-single : (p : Addr) (w : Val) → Size 1 (single p w)
size-single p w .cover = p ∷ [] , refl , λ _ (ne , _) → single-diff w ne
size-single p w .least xs c = go xs λ out → ¬just≡nothing (sym (single-same p w) ∙ c p out)
  where
  go : (xs : List Addr) → ¬ (p ∉ xs) → 1 ≤ live (single p w) xs
  go [] c = ⊥.rec (c tt)
  go (x ∷ xs) c with discreteℕ p x
  ... | yes _ = suc-≤-suc zero-≤
  ... | no ne = go xs λ out → c ((λ e → ne (sym e)) , out)

size-union : Disjoint h₁ h₂ → Size m h₁ → Size n h₂ → Size (m + n) (h₁ ∪ h₂)
size-union _ z₁ z₂ .cover =
  let (xs , l₁ , c₁) = z₁ .cover
      (ys , l₂ , c₂) = z₂ .cover
  in xs ++ ys , length++ xs ys ∙ cong₂ _+_ l₁ l₂ ,
     λ a out → let (out₁ , out₂) = ∉-++ xs out in cong₂ orElse (c₁ a out₁) (c₂ a out₂)
size-union {h₁ = h₁} {h₂ = h₂} d z₁ z₂ .least xs c =
  subst (_ ≤_) (sym (live-union d xs))
    (≤-+-≤ (z₁ .least xs λ a out → orElse≡nothing (h₁ a) (h₂ a) (c a out) .fst)
      (z₂ .least xs λ a out → orElse≡nothing (h₁ a) (h₂ a) (c a out) .snd))

-- 純粋な値 `v` の表現が所有する領域は、ちょうど `cells τ v` 個である。
R-size : ∀ {v} → R τ v w h → Size (cells τ v) h
R-size (u64 ε) = size-empty
R-size (prod (sep d r₁ r₂)) = size-union d (R-size r₁) (R-size r₂)
R-size (inl r) = R-size r
R-size (inr r) = R-size r
R-size (own {w = w} {p = p} (sep d pts r)) = size-union d (size-single p w) (R-size r)

-- 領域が `m` 個の断片 `h` から始めて `n` 個の断片 `h'` を残す実行は、少なくとも `n ∸ m` 回確保する。
-- `k` は確保の回数である。フレーム `f` は、`h'` と交わらなければ何でもよい。
run-size : (e : Tm) (ρ : List Val) → Size m h → Size n h' → Disjoint h' f →
  run e ρ (mem (h ∪ f) s) ≡ ok w' (mem (h' ∪ f) s') →
  Σ[ k ∈ ℕ ] (count s' ≡ k + count s) × (n ≤ m + k)
run-size {h = h} {h' = h'} {f = f} {s = s} e ρ z z' d eq =
  let (xs , c , g) = subst (Grows (h ∪ f) s) eq (run-bounded e ρ .grows (h ∪ f) s)
      (ys , l , cov) = z .cover
      cov' : Covers (ys ++ xs) h'
      cov' a out = let (out₁ , out₂) = ∉-++ ys out in ⊎.rec (λ q → q)
        (λ q → orElse≡nothing (h' a) (f a) (g a out₂ (cong₂ orElse (cov a out₁) q)) .fst) (d a)
  in length xs , c ,
     subst (_ ≤_) (length++ ys xs ∙ cong (_+ length xs) l) (size-≤-length z' cov')

-- 確保の回数の下界。`e` の実行は、`v` の表現 `h` から始めて、`v'` の表現 `h'` だけを残すとする。
-- 状態 `s` が `h` に合っていることは仮定しない。
lower-bound : ∀ {v v'} (e : Tm) → R σ v w h → run e (w ∷ []) (mem h s) ≡ ok w' (mem h' s') →
  R τ v' w' h' → cells τ v' + count s ≤ cells σ v + count s'
lower-bound {σ = σ} {w = w} {h = h} {s = s} {w' = w'} {h' = h'} {s' = s'} {τ = τ} {v} {v'}
    e r eq r' =
  let (k , c , l) = run-size {f = ∅} e (w ∷ []) (R-size r) (R-size r') (disjoint-empty-right h')
        (cong (λ H → run e (w ∷ []) (mem H s)) (union-empty h) ∙ eq ∙
          cong (λ H → ok w' (mem H s')) (sym (union-empty h')))
  in subst (cells τ v' + count s ≤_)
       (sym (+-assoc (cells σ v) k (count s)) ∙ cong (cells σ v +_) (sym c)) (≤-+k l)

-- 項 `e` が純粋な関数 `g` を計算するなら、`v` の表現から始める実行は、どのフレームのもとでも、
-- 少なくとも `cells τ (g v) ∸ cells σ v` 回確保する。仕様が確保の回数を述べる必要はない。
computes-lower-bound : (e : Tm) {g : ⟦ σ ⟧ → ⟦ τ ⟧} →
  Computes σ τ e g → ∀ {v H'} → R σ v w h → Disjoint h f → Valid (h ∪ f) s →
  run e (w ∷ []) (mem (h ∪ f) s) ≡ ok w' (mem H' s') →
  (cells τ (g v) ∸ cells σ v) + count s ≤ count s'
computes-lower-bound {σ = σ} {τ = τ} {w = w} {h = h} {f = f} {s = s} e {g} H {v} r d hv eq =
  let (_ , _ , _ , eq' , d' , _ , r') = H v w .spec h f s r d hv
      (k , c , l) = run-size e (w ∷ []) (R-size r) (R-size r') d' eq'
      l' = subst (cells τ (g v) ∸ cells σ v ≤_) (∸+ k (cells σ v)) (≤-∸-≤ _ _ (cells σ v) l)
  in subst ((cells τ (g v) ∸ cells σ v) + count s ≤_)
       (sym c ∙ cong count (cong next (ok-inj-mem (sym eq' ∙ eq)))) (≤-+k l')

-- 項 `e` が、ちょうど `k v` 回確保して純粋な関数 `g` を計算するなら、`k v` は下界を満たす。
-- どの `v` にも、`init` から `layout` を動かして作る表現がある。証明は、そこから `e` を動かす。
counted-lower-bound : (e : Tm) {g : ⟦ σ ⟧ → ⟦ τ ⟧} {k : ⟦ σ ⟧ → ℕ} →
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple (k v) (R σ v w) (run e (w ∷ [])) (R τ (g v))) →
  (v : ⟦ σ ⟧) → cells τ (g v) ≤ cells σ v + k v
counted-lower-bound {σ = σ} {τ = τ} e {g} H v =
  let (w , h , s , _ , d , hv , r , _) =
        layout-triple σ v .spec ∅ ∅ start ε (disjoint-empty-left ∅) start-valid
      (_ , _ , _ , eq , d' , _ , r' , c) = H v w .spec h ∅ s r d hv
      (_ , c' , l) = run-size e (w ∷ []) (R-size r) (R-size r') d' eq
  in subst (λ k → cells τ (g v) ≤ cells σ v + k) (inj-+m (sym c' ∙ c)) l

-- 確保しない項が計算する純粋な関数は、領域の数を増やさない。
in-place-cells : (e : Tm) {g : ⟦ σ ⟧ → ⟦ τ ⟧} →
  ((v : ⟦ σ ⟧) (w : Val) → CountedTriple 0 (R σ v w) (run e (w ∷ [])) (R τ (g v))) →
  (v : ⟦ σ ⟧) → cells τ (g v) ≤ cells σ v
in-place-cells e H v = subst (_ ≤_) (+-zero _) (counted-lower-bound e H v)
