-- 確保しない計算が計算する関数の特徴づけ
--
-- 足場の項に限らず、モナド `M` の計算なら何でもよいとする。
-- 純粋な関数 `f` を計算し、一度も確保しない計算があるのは、
-- `f` がどの入力でも領域の数を増やさないとき、そのときに限る (`any-in-place`、`any-in-place⁻`)。
-- 計算は、アドレスの付け替えについて不変なものに取れる。
--
-- 足場の項については、これに、形ごとに一様であるという条件が加わる (`InPlace`)。
-- その差は、項が機械整数の値で分岐できないことから来る。
--
-- 割り当て器は、解放したアドレスを再利用しない `bump` とする。`bump` では、回数が次のアドレスを兼ねる。
-- 回数を別に覚える割り当て器には、成り立たないものがある (`NotInPlace.box-uncounted`)。
module SankhataTheory.AnyInPlace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; splitℕ-<; ¬m<m; <≤-trans)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Cells
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Optimal
open import SankhataTheory.Allocator
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Triple bump
open import SankhataTheory.Renaming
open import SankhataTheory.Invariance bump bump-renamable
open import SankhataTheory.InPlace bump
open import SankhataTheory.Coherence bump using (R-exists)
open import SankhataTheory.LowerBound bump using (Covers; R-size; size-≤-length; Size)

open M using (_>>=_)
open Size

private variable
  σ τ : Ty
  β : Ren
  h H : Heap Val
  w w' : Val
  s : ℕ

-- 計算 `m` は、純粋な関数 `f` を計算し、割り当て器が数える確保の回数を、どの入力でも変えない。
Computes₀ : (σ τ : Ty) → (⟦ σ ⟧ → ⟦ τ ⟧) → (Val → M Val) → Type
Computes₀ σ τ f m = (v : ⟦ σ ⟧) (w : Val) → CountedTriple 0 (R σ v w) (m w) (R τ (f v))

-- 断片 `h` が使っていない `n` より前のアドレスを、すべて埋めるフレーム。
full : Heap Val → ℕ → Heap Val
full h n a =
  Maybe.rec (⊎.rec (λ _ → just (int (fromℕ 0))) (λ _ → nothing) (splitℕ-< a n)) (λ _ → nothing)
    (h a)

full-disjoint : (h : Heap Val) (n : ℕ) → Disjoint h (full h n)
full-disjoint h n a with h a
... | nothing = inl refl
... | just _ = inr refl

full-fresh : (h : Heap Val) (n : ℕ) → Fresh (full h n) n
full-fresh h n a le with h a | splitℕ-< a n
... | just _ | _ = refl
... | nothing | inr _ = refl
... | nothing | inl lt = ⊥.rec (¬m<m (<≤-trans lt le))

full-hole : (h : Heap Val) (n a : ℕ) → a < n → h a ≡ nothing → full h n a ≡ nothing → ⊥
full-hole h n a lt e e' with h a | splitℕ-< a n
... | just _ | _ = ¬just≡nothing e
... | nothing | inl _ = ¬just≡nothing e'
... | nothing | inr le = ¬m<m (<≤-trans lt le)

-- 入力の外にある空いたアドレスをフレームで埋めておくと、出力は、入力の領域にしか置けない。
any-in-place : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {m : Val → M Val} → Computes₀ σ τ f m →
  (v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v
any-in-place {σ} {τ} {f} H v =
  let (w , h , n , r , d , hn) = R-exists σ v (fresh-empty 0)
      hn₁ = fresh-union-inv {h₁ = h} hn .fst
      F = full h n
      (_ , h' , _ , _ , d' , hn' , r' , c) =
        H v w .spec h F n r (full-disjoint h n) (fresh-union hn₁ (full-fresh h n))
      (xs , l , cov) = R-size r .cover
      cov' : Covers xs h'
      cov' a out = ⊎.rec
        (λ lt → ⊎.rec (λ e → e) (λ e → ⊥.rec (full-hole h n a lt (cov a out) e)) (d' a))
        (λ le → fresh-union-inv {h₁ = h'} (subst (Fresh (h' ∪ F)) c hn') .fst a le)
        (splitℕ-< a n)
  in subst (cells τ (f v) ≤_) l (size-≤-length (R-size r') cov')

-- 機械の値が表す純粋な値を、ヒープを変えずに読み取る。
peek : (σ : Ty) → Val → M ⟦ σ ⟧
peek u64 w = matchInt w M.pure
peek (prod a b) w = matchPair w λ w₁ w₂ → do
  x ← peek a w₁
  y ← peek b w₂
  M.pure (x , y)
peek (sum a b) w = matchSum w
  (λ w → do
    x ← peek a w
    M.pure (inl x))
  (λ w → do
    y ← peek b w
    M.pure (inr y))
peek (own a) w = matchAddr w λ p → do
  w ← M.load (p , [])
  peek a w

private
  load-reads : ∀ {p} → H p ≡ just w → M.load (p , []) (mem H s) ≡ ok w (mem H s)
  load-reads e = cong (Maybe.rec _ _) e

peek-reads : (σ : Ty) {v : ⟦ σ ⟧} → R σ v w h → h ⊆ H → peek σ w (mem H s) ≡ ok v (mem H s)
peek-reads _ (u64 _) _ = refl
peek-reads (prod a b) (prod (sep {h₁ = h₁} {h₂ = h₂} d r₁ r₂)) le =
  cong (λ r → M.bindRes r _)
    (peek-reads a r₁ λ p w e → le p w (subset-union-left h₁ h₂ p w e)) ∙
  cong (λ r → M.bindRes r _)
    (peek-reads b r₂ λ p w e → le p w (subset-union-right d p w e))
peek-reads (sum a b) (inl r) le = cong (λ r → M.bindRes r _) (peek-reads a r le)
peek-reads (sum a b) (inr r) le = cong (λ r → M.bindRes r _) (peek-reads b r le)
peek-reads (own a) (own {w = w} {p = p} (sep {h₂ = h₂} d pts r)) le =
  cong (λ r → M.bindRes r (peek a))
    (load-reads (le p w (subset-union-left (single p w) h₂ p w (single-same p w)))) ∙
  peek-reads a r λ q w e → le q w (subset-union-right d q w e)

peek-rel : (σ : Ty) → ValRel β w w' → MRel (λ _ → _≡_) β (peek σ w) (peek σ w')
peek-rel u64 hw = mrel-matchInt hw λ _ → mrel-pure refl
peek-rel (prod a b) hw = mrel-matchPair hw λ h₁ h₂ →
  mrel-bind (peek-rel a h₁) λ _ l _ _ e₁ →
    mrel-bind (peek-rel b (ValRel-mono h₂ l)) λ _ _ _ _ e₂ → mrel-pure (cong₂ _,_ e₁ e₂)
peek-rel (sum a b) hw = mrel-matchSum hw
  (λ h → mrel-bind (peek-rel a h) λ _ _ _ _ e → mrel-pure (cong inl e))
  (λ h → mrel-bind (peek-rel b h) λ _ _ _ _ e → mrel-pure (cong inr e))
peek-rel (own a) hw = mrel-matchAddr hw λ hp →
  mrel-bind (mrel-load [] hp) λ _ _ _ _ hw → peek-rel a hw

-- 入力を読み取ってから、その入力についての答えを返すだけの項を動かす。
any-in-place⁻ : {f : ⟦ σ ⟧ → ⟦ τ ⟧} → ((v : ⟦ σ ⟧) → cells τ (f v) ≤ cells σ v) →
  Σ[ m ∈ (Val → M Val) ] AddrInvariant m × Computes₀ σ τ f m
any-in-place⁻ {σ} {τ} {f} le = m , invariant , computes
  where
  answer : ⟦ σ ⟧ → Tm
  answer v = uniform-optimal {σ} {τ} (const-uniform {τ} {σ} (f v)) .fst

  m : Val → M Val
  m w = peek σ w >>= λ v → run (answer v) (w ∷ [])

  invariant : AddrInvariant m
  invariant β w₁ w₂ hw = mrel-bind (peek-rel σ hw) λ β' l v₁ v₂ e →
    subst (λ v → MRel ValRel β' (run (answer v₁) (w₁ ∷ [])) (run (answer v) (w₂ ∷ []))) e
      (run-rel (answer v₁) (ValRel-mono hw l , tt))

  computes : Computes₀ σ τ f m
  computes v w .spec h g s r hd hv =
    let (w' , h' , s' , e , rest) =
          optimal-in-place {σ} {τ} (const-uniform {τ} {σ} (f v)) v w (le v) .spec h g s r hd hv
    in w' , h' , s' ,
       cong (λ x → M.bindRes x λ v → run (answer v) (w ∷ []))
         (peek-reads σ r (subset-union-left h g)) ∙ e ,
       rest
