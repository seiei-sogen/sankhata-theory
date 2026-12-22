-- 参照を返す計算
--
-- 場所を借りて、その中の場所を返す計算を、機械の上で扱う。
-- 返された場所を使い終わると、もとの場所の表現が、後方関数の決める値で戻る (`Return`)。
-- `Return` は分離含意なので、機械の値ではなく、ライフタイムを終える命令もない (`triple-through`)。
--
-- 後方関数の組は、`Signature.reference-lens` と `Signature.optional-lens` の言うレンズである。
-- 計算をつなぐと、後方関数はレンズとして合成される (`reborrow-then`)。
--
-- 予言による仕様は二つある。もとの場所の最後の値についての条件が、`Prophesies` では計算が返した時点で分かり、
-- `Foresees` では、返された場所を使い終わってから分かる。
-- どの呼び出し側とも矛盾しない条件については、この二つと、後方関数の組による仕様とは、
-- 機械の計算に同じことを求める
-- (`reborrows-prophesies`、`prophesies-foresees`、`foresees-reborrows`)。
--
-- 対の成分と `own` の指す先への参照を返す計算と、和の中身への参照を返すことのある計算を、例に挙げる。
open import SankhataTheory.Allocator

module SankhataTheory.Reference (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun; invEq)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Equality.Conversion using (eqToPath; pathToEq)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe using (Maybe; nothing; just)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; discreteΣ)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr; discrete⊎)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap using (disjoint-sym)
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Signature
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L
open import SankhataTheory.Adequacy L using (triple-load-at; triple-swap-at)

open M using (_>>=_)

private variable
  a b d : Ty
  B : Type
  n : ℕ
  E : HProp Val
  Q : B → HProp Val

-- 後方関数の組。先に返す値と、参照の最後の中身から、もとの場所の最後の中身を決める関数である。
Lens : Type → Type → Type
Lens A B = A → B × (B → A)

-- 場所 `l` を取り囲む部分。`l` にある値から、領域全体の値を作る。
-- 証明にだけ現れ、機械の値ではない。
Around : Place → Type
Around (_ , o) = Σ[ C ∈ (Val → Val) ] Hole o C

-- 場所 `l` にある値が、純粋な値 `x` を表す。
Points : (l : Place) → Around l → (a : Ty) → ⟦ a ⟧ → HProp Val
Points (p , _) (C , _) = At p C

-- 場所 `l'` の表現を渡すと、場所 `l` の表現が、後方関数 `k` の決める値で戻る。
Return : (l : Place) → Around l → (a : Ty) (l' : Place) → Around l' → (b : Ty) →
  (⟦ b ⟧ → ⟦ a ⟧) → HProp Val
Return l C a l' C' b k = all λ y → Points l' C' b y −∗ Points l C a (k y)

-- 計算 `m` は、型 `a` の場所を借りて、型 `b` の場所を返し、後方関数の組 `c` のとおりに動く。
-- 割り当て器が数える確保の回数は、計算の前後で変わらない。
Reborrows : (a b : Ty) → (Place → M Place) → Lens ⟦ a ⟧ ⟦ b ⟧ → Type
Reborrows a b m c = ∀ l C x → CountedTriple 0 (Points l C a x) (m l) λ l' →
  ex λ C' → Points l' C' b (c x .fst) ∗ Return l C a l' C' b (c x .snd)

-- 返された参照を使う規則。
-- 返された場所を使う計算 `use` が、そこの値を `y` に変えるなら、もとの場所の値は `c x .snd y` になる。
-- `use` のあとに、機械の命令はない。
triple-through : ∀ {m c l C x y} {use : Place → M B} → Reborrows a b m c →
  (∀ l' C' → CountedTriple n (Points l' C' b (c x .fst) ∗ E) (use l')
    (λ r → Points l' C' b y ∗ Q r)) →
  CountedTriple n (Points l C a x ∗ E) (m l >>= use) (λ r → Points l C a (c x .snd y) ∗ Q r)
triple-through {a = a} {b = b} {c = c} {l = l} {C = C} {x = x} h hu =
  triple-bind (triple-frame _ (h l C x)) λ l' → counted λ where
    h f s (sep dj (C' , r) e) →
      triple-lend {F = Points l' C' b} {G = λ y → Points l C a (c x .snd y)} (λ r → r) (hu l' C')
        .spec h f s (sep dj r e)

-- 返された参照を通した書き換え。もとの場所の値は、後方関数のとおりに変わる。
write-through : ∀ {m c l C x y w} → Reborrows a b m c →
  CountedTriple 0 (Points l C a x ∗ R b y w) (m l >>= λ l' → M.swap l' w)
    (λ r → Points l C a (c x .snd y) ∗ R b (c x .fst) r)
write-through {a = a} {b = b} {c = c} {l = l} {C = C} {x = x} {y = y} h =
  triple-through {a = a} {b = b} {c = c} {l = l} {C = C} {x = x} {y = y} h
    λ where (p , _) (C , hC) → triple-swap-at C hC p _

-- 対の成分への参照を返す。位置を変えるだけで、メモリに触れない。
at-fst : Reborrows (prod a b) a (λ (p , o) → M.pure (p , π₁ ∷ o)) λ (x , y) → x , (_, y)
at-fst _ (C , hC) _ = triple-pure λ where
  (_ , sep dj z (prod r)) → (_ , hole-part C π₁ _ (λ _ → refl) hC) , lend-fst C _ _ (sep dj z r)

at-snd : Reborrows (prod a b) b (λ (p , o) → M.pure (p , π₂ ∷ o)) λ (x , y) → y , (x ,_)
at-snd _ (C , hC) _ = triple-pure λ where
  (_ , sep dj z (prod r)) → (_ , hole-part C π₂ _ (λ _ → refl) hC) , lend-snd C _ _ (sep dj z r)

-- `own` の指す先への参照を返す。場所を一度読む。
at-own : Reborrows (own a) a (λ l → M.load l >>= λ w → matchAddr w λ q → M.pure (q , []))
  λ x → x , λ x' → x'
at-own (p , _) (C , hC) _ = triple-bind (triple-load-at C hC p) λ _ → counted λ where
  h f s (sep dj z (own {w = w} {p = q} r)) →
    triple-pure (λ g → (_ , hole-root) , lend-own C q w g) .spec h f s (sep dj z r)

-- 後方関数の組の合成。レンズの合成である。
_⨾_ : {A B D : Type} → Lens A B → Lens B D → Lens A D
(c ⨾ c') x = let (y , k) = c x ; (z , k') = c' y in z , λ z' → k (k' z')

-- 返された参照を、続けて借り直す。
reborrow-then : ∀ {m m' c c'} → Reborrows a b m c → Reborrows b d m' c' →
  Reborrows a d (λ l → m l >>= m') (c ⨾ c')
reborrow-then {a = a} {b = b} {d = d} {c = c} {c' = c'} h h' l C x =
  triple-bind (h l C x) λ l' → triple-exists λ C' →
    triple-conseq (λ r → r) (triple-frame (Return l C a l' C' b (c x .snd)) (h' l' C' (c x .fst)))
      λ l'' → λ where
        (sep dj (C'' , r) t) → C'' , sep-mono (λ r → r) (joined C' C'') (sep-assoc (sep dj r t))
  where
  joined : ∀ {l' l''} (C' : Around l') (C'' : Around l'') →
    Return l' C' b l'' C'' d (c' (c x .fst) .snd) ∗ Return l C a l' C' b (c x .snd) ⊢
      Return l C a l'' C'' d ((c ⨾ c') x .snd)
  joined {l'} {l''} C' C'' t z = wand-trans {P = P₂} {Q = P₁} {S = P₀}
    (sep-mono {P' = P₂ −∗ P₁} {Q' = P₁ −∗ P₀} (λ f → f z) (λ g → g y) t)
    where
    y = c' (c x .fst) .snd z
    P₂ = Points l'' C'' d z
    P₁ = Points l' C' b y
    P₀ = Points l C a (c x .snd y)

-- 予言による仕様。
-- 借りた時点の値 `x`、返された場所の値 `y`、そこの最後の値 `y'`、もとの場所の最後の値 `x'` が、条件 `R` を満たす。
-- `Prophesies` では、計算が返した時点で、どの `y'` についても、`x'` が決まっていて条件が成り立つ。
-- `Foresees` では、`y'` を入れた場所を返したあとで、`x'` と条件が手に入る。
Prophesies Foresees :
  (a b : Ty) → (Place → M Place) → (Play (reference ⟦ a ⟧ ⟦ b ⟧) → Type) → Type
Prophesies a b m R = ∀ l C x → CountedTriple 0 (Points l C a x) (m l) λ l' →
  ex λ C' → ex λ y → Points l' C' b y ∗
    all λ y' → ex λ x' → ⌜ R (x , y , y' , x' , tt) ⌝ ∗ (Points l' C' b y' −∗ Points l C a x')
Foresees a b m R = ∀ l C x → CountedTriple 0 (Points l C a x) (m l) λ l' →
  ex λ C' → ex λ y → Points l' C' b y ∗
    all λ y' → Points l' C' b y' −∗ ex λ x' → ⌜ R (x , y , y' , x' , tt) ⌝ ∗ Points l C a x'

prophesies-foresees : ∀ {m R} → Prophesies a b m R → Foresees a b m R
prophesies-foresees h l C x = triple-conseq (λ r → r) (h l C x) λ _ → λ where
  (C' , y , sep dj r k) → C' , y , sep dj r λ y' dj' p →
    let (x' , q) = k y' ; (e , z) = lift-sep q in x' , lift-sep⁻ e (z dj' p)

-- 純粋な値の等しさは決定できる。
discrete⟦_⟧ : (τ : Ty) → Discrete ⟦ τ ⟧
discrete⟦ u64 ⟧ n k with discreteℕ (toℕ n) (toℕ k)
... | yes e = yes (eqToPath (primWord64ToNatInjective n k (pathToEq e)))
... | no ne = no λ e → ne (cong toℕ e)
discrete⟦ prod a b ⟧ = discreteΣ discrete⟦ a ⟧ λ _ → discrete⟦ b ⟧
discrete⟦ sum a b ⟧ = discrete⊎ discrete⟦ a ⟧ discrete⟦ b ⟧
discrete⟦ own a ⟧ = discrete⟦ a ⟧

private
  decided : Decided (reference ⟦ a ⟧ ⟦ b ⟧)
  decided {a} {b} _ = discrete⟦ b ⟧ , λ y → (y , λ _ → tt) , λ _ → discrete⟦ a ⟧ , λ _ → tt , tt

  -- 後方関数を、値の変わらない等しさに沿って運んでも変わらない。
  unmoved : {A B : Type} (k : B → A × Unit) (y : B) → transport refl k y .fst ≡ k y .fst
  unmoved k y = cong (λ k → k y .fst) (transportRefl k)

-- 後方関数の組による仕様は、そのグラフを含むどの条件についても、予言による仕様である。
reborrows-prophesies : ∀ {m R} (c : Lens ⟦ a ⟧ ⟦ b ⟧) →
  (∀ p → graph (reference _ _) (invEq (reference-lens _ _) c) p → R p) →
  Reborrows a b m c → Prophesies a b m R
reborrows-prophesies c f h l C x = triple-conseq (λ r → r) (h l C x) λ _ → λ where
  (C' , sep dj r k) → C' , c x .fst , sep dj r λ y' → c x .snd y' ,
    lift-sep⁻ (f _ (refl , unmoved (λ y → c x .snd y , tt) y' , tt)) (k y')

-- 条件 `R` がどの呼び出し側とも矛盾しなければ、逆も成り立つ。
-- `R` についての予言による仕様を満たす計算は、`R` の決める後方関数の組のとおりに動く。
foresees-reborrows : ∀ {m R} (con : Consistent (reference ⟦ a ⟧ ⟦ b ⟧) R) → Foresees a b m R →
  Reborrows a b m (equivFun (reference-lens _ _)
    (consistent-callee (reference _ _) (decided {a} {b}) {R} con .fst))
foresees-reborrows {a = a} {b = b} {R = R} con h l C x =
  triple-conseq (λ r → r) (h l C x) λ l' → λ where
    (C' , y , sep {h₁ = h₁} dj r k) → C' , sep dj
      (subst (λ y → Points l' C' b y h₁)
        (sym (now (lift-sep (k y (disjoint-sym dj) r .snd) .fst))) r)
      λ y' dj' p → let (x' , q) = k y' dj' p ; (r , z) = lift-sep q in
        subst (λ x' → Points l C a x' _) (sym (later r)) z
  where
  c : Σ[ c ∈ Callee (reference ⟦ a ⟧ ⟦ b ⟧) ] (∀ p → R p ≃ graph (reference _ _) c p)
  c = consistent-callee (reference _ _) (decided {a} {b}) {R} con
  now : ∀ {y y' x'} → R (x , y , y' , x' , tt) → c .fst x .fst ≡ y
  now r = c .snd _ .fst r .fst
  later : ∀ {y y' x'} → R (x , y , y' , x' , tt) → c .fst x .snd y' .fst ≡ x'
  later {y' = y'} r = sym (unmoved (c .fst x .snd) y') ∙ c .snd _ .fst r .snd .fst

-- 参照を返すとは限らない計算の、後方関数の組。返さないときは、もとの場所の最後の中身だけを決める。
PartialLens : Type → Type → Type
PartialLens A B = A → (B × (B → A)) ⊎ A

-- 計算の結果と、後方関数の決める値が合っている。
Returned : (l : Place) → Around l → (a b : Ty) →
  Maybe Place → (⟦ b ⟧ × (⟦ b ⟧ → ⟦ a ⟧)) ⊎ ⟦ a ⟧ → HProp Val
Returned l C a b (just l') (inl (y , k)) = ex λ C' → Points l' C' b y ∗ Return l C a l' C' b k
Returned l C a _ nothing (inr x) = Points l C a x
Returned _ _ _ _ _ _ _ = ⊥

PartiallyReborrows : (a b : Ty) → (Place → M (Maybe Place)) → PartialLens ⟦ a ⟧ ⟦ b ⟧ → Type
PartiallyReborrows a b m c = ∀ l C x →
  CountedTriple 0 (Points l C a x) (m l) λ r → Returned l C a b r (c x)

-- 和の中身が左の成分なら、そこへの参照を返す。場所を一度読む。
at-inl : PartiallyReborrows (sum a b) a
  (λ (p , o) → M.load (p , o) >>= λ w →
    matchSum w (λ _ → M.pure (just (p , ι₁ ∷ o))) (λ _ → M.pure nothing))
  (⊎.rec (λ x → inl (x , inl)) (λ y → inr (inr y)))
at-inl (p , _) (C , hC) (inl _) = triple-bind (triple-load-at C hC p) λ _ → counted λ where
  h f s (sep dj z (inl {w = w} r)) →
    triple-pure (λ g → (_ , hole-part C ι₁ inl (λ _ → refl) hC) , lend-inl C w g)
      .spec h f s (sep dj z r)
at-inl (p , _) (C , hC) (inr _) = triple-bind (triple-load-at C hC p) λ _ → counted λ where
  h f s (sep dj z (inr {w = w} r)) →
    triple-pure (λ g → inr w , sep-mono (λ z → z) inr g) .spec h f s (sep dj z r)
