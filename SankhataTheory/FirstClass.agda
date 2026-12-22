-- 値として持てる参照
--
-- 参照を、対や和に入れ、メモリに保存し、関数から返せる小さな言語 `Fn` を定義する。
-- 言語は、部品をつなぐ形で与える。参照を入れる変数はない。足場の項は `tm` で取り込む。
-- `lend` が領域を貸し、その中身の計算が終わると返る。
-- 一つの関数の引数と結果の参照は、どれも同じライフタイムを持つ。参照の指す先に、参照は入らない。
--
-- 型の純粋な意味は、二つの部分からなる。
-- `gives` は、今の値の型である。参照は、指す先の今の中身を与える。
-- `owes` は、ライフタイムの終わりに返す値の型である。参照は、指す先の最後の中身を返す。
--
-- 関数 `f` の純粋な意味 `⟦ f ⟧ᶠ` は、前向きの関数と後方関数の組である。
-- 後方関数は、結果の中の参照が返す値から、引数の中の参照が返す値を決める。
-- どの呼び出し側とも矛盾しない予言の関係も、この組を決める (`consistent-mor`)。
-- 機械での実行 `exec` は、この組のとおりに動く (`runs`)。
-- ライフタイムを終えるときに、機械は何もしない。
open import SankhataTheory.Allocator

module SankhataTheory.FirstClass (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; discreteΣ)
open import Cubical.Data.Sum using (_⊎_; inl; inr; discrete⊎)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (Discrete; yes)
open import SankhataTheory.Syntax using (Ty; u64; prod; sum; own; Tm; Copy; word64; fromℕ)
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (allocs)
open import SankhataTheory.HProp
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Reference L
  using (Around; Points; Reborrows; at-fst; at-snd; at-own; discrete⟦_⟧)
open import SankhataTheory.Signature
  using (Signature; turn; end; Play; Callee; Consistent; Decided; graph; consistent-callee)

open M using (_>>=_)

private variable
  a b c : Ty
  B : Type

infixr 7 _⊗_
infixr 6 _⊕_

-- 参照を含んでよい型。`val a` は、参照を含まない足場の型である。
data RTy : Type where
  val ref : Ty → RTy
  _⊗_ _⊕_ : RTy → RTy → RTy
  box : RTy → RTy

private variable
  σ τ ρ : RTy

gives : RTy → Type
gives (val a) = ⟦ a ⟧
gives (ref a) = ⟦ a ⟧
gives (σ ⊗ τ) = gives σ × gives τ
gives (σ ⊕ τ) = gives σ ⊎ gives τ
gives (box σ) = gives σ

owes : (σ : RTy) → gives σ → Type
owes (val _) _ = Unit
owes (ref a) _ = ⟦ a ⟧
owes (σ ⊗ τ) (x , y) = owes σ x × owes τ y
owes (σ ⊕ τ) (inl x) = owes σ x
owes (σ ⊕ τ) (inr y) = owes τ y
owes (box σ) x = owes σ x

infixl 5 _⨾_

data Fn : RTy → RTy → Type where
  -- 参照を含まない計算。足場の項をそのまま使う。
  tm : (e : Tm) → HasType (a ∷ []) (true ∷ []) e b → Fn (val a) (val b)
  -- 組と和の並べ替え。
  idf : Fn σ σ
  _⨾_ : Fn σ τ → Fn τ ρ → Fn σ ρ
  first : Fn σ τ → Fn (σ ⊗ ρ) (τ ⊗ ρ)
  swap : Fn (σ ⊗ τ) (τ ⊗ σ)
  assoc : Fn ((σ ⊗ τ) ⊗ ρ) (σ ⊗ (τ ⊗ ρ))
  join : Fn (val a ⊗ val b) (val (prod a b))
  split : Fn (val (prod a b)) (val a ⊗ val b)
  left : Fn σ (σ ⊕ τ)
  right : Fn τ (σ ⊕ τ)
  branch : Fn σ ρ → Fn τ ρ → Fn (σ ⊕ τ) ρ
  dist : Fn ((σ ⊕ τ) ⊗ ρ) ((σ ⊗ ρ) ⊕ (τ ⊗ ρ))
  test : Fn (val (sum a b)) (val a ⊕ val b)
  -- 領域を持たない値を捨てる。
  drop : Copy a → Fn (val a ⊗ σ) σ
  -- 領域への保存と、取り出し。中身は参照を含んでよい。
  new : Fn σ (box σ)
  take : Fn (box σ) σ
  -- 参照を通した書き換え。古い中身を返す。
  exchange : Fn (ref a ⊗ val a) (ref a ⊗ val a)
  -- 参照を使い終える。
  end : Fn (ref a ⊗ σ) σ
  -- 参照の指す先の中への参照。
  toFst : Fn (ref (prod a b)) (ref a)
  toSnd : Fn (ref (prod a b)) (ref b)
  toOwn : Fn (ref (own a)) (ref a)
  toSum : Fn (ref (sum a b)) (ref a ⊕ ref b)
  -- 二つの `own` の指す先への、二つの参照。
  both : Fn (ref (prod (own a) (own b))) (ref a ⊗ ref b)
  -- `own` の中身を貸して `f` を動かす。`f` の結果は参照を含まないので、`f` が終わると返る。
  lend : Fn (ref a ⊗ val b) (val c) → Fn (val (own a) ⊗ val b) (val (own a) ⊗ val c)

-- 前向きの関数と後方関数の組。
Mor : RTy → RTy → Type
Mor σ τ = (x : gives σ) → Σ[ y ∈ gives τ ] (owes τ y → owes σ x)

-- 関数のやりとり。`σ` の値を渡して `τ` の値を受け取り、ライフタイムの終わりに、値を返して受け取る。
signature : RTy → RTy → Signature
signature σ τ = turn (gives σ) (λ _ → gives τ) λ x y →
  turn (owes τ y) (λ _ → owes σ x) λ _ _ → end

callee-mor : Callee (signature σ τ) ≃ Mor σ τ
callee-mor = isoToEquiv (iso (λ c x → c x .fst , λ q → c x .snd q .fst)
  (λ m x → m x .fst , λ q → m x .snd q , tt) (λ _ → refl) (λ _ → refl))

private
  gives-discrete : (σ : RTy) → Discrete (gives σ)
  gives-discrete (val a) = discrete⟦ a ⟧
  gives-discrete (ref a) = discrete⟦ a ⟧
  gives-discrete (σ ⊗ τ) = discreteΣ (gives-discrete σ) λ _ → gives-discrete τ
  gives-discrete (σ ⊕ τ) = discrete⊎ (gives-discrete σ) (gives-discrete τ)
  gives-discrete (box σ) = gives-discrete σ

  owes-discrete : (σ : RTy) (x : gives σ) → Discrete (owes σ x)
  owes-discrete (val _) _ _ _ = yes refl
  owes-discrete (ref a) _ = discrete⟦ a ⟧
  owes-discrete (σ ⊗ τ) (x , y) = discreteΣ (owes-discrete σ x) λ _ → owes-discrete τ y
  owes-discrete (σ ⊕ _) (inl x) = owes-discrete σ x
  owes-discrete (_ ⊕ τ) (inr y) = owes-discrete τ y
  owes-discrete (box σ) x = owes-discrete σ x

  -- 中身を変えずに返す。
  unchanged : (σ : RTy) (x : gives σ) → owes σ x
  unchanged (val _) _ = tt
  unchanged (ref _) x = x
  unchanged (σ ⊗ τ) (x , y) = unchanged σ x , unchanged τ y
  unchanged (σ ⊕ _) (inl x) = unchanged σ x
  unchanged (_ ⊕ τ) (inr y) = unchanged τ y
  unchanged (box σ) x = unchanged σ x

-- どの呼び出し側とも矛盾しない予言の関係は、前向きの関数と後方関数の組のグラフである。
consistent-mor : {R : Play (signature σ τ) → Type} → Consistent (signature σ τ) R →
  Σ[ m ∈ Mor σ τ ]
    ((p : Play (signature σ τ)) → R p ≃ graph (signature σ τ) (invEq (callee-mor {σ} {τ}) m) p)
consistent-mor {σ = σ} {τ = τ} c =
  let (f , h) = consistent-callee (signature σ τ) decided c in
  equivFun (callee-mor {σ} {τ}) f , h
  where
  decided : Decided (signature σ τ)
  decided x = gives-discrete τ , λ y →
    (unchanged τ y , λ _ → tt) , λ _ → owes-discrete σ x , λ _ → tt , tt

⟦_⟧ᶠ : Fn σ τ → Mor σ τ
⟦ tm _ d ⟧ᶠ x = denote d (x , tt) , λ _ → tt
⟦ idf ⟧ᶠ x = x , λ q → q
⟦ f ⨾ g ⟧ᶠ x =
  let (y , k) = ⟦ f ⟧ᶠ x
      (z , k') = ⟦ g ⟧ᶠ y
  in z , λ q → k (k' q)
⟦ first f ⟧ᶠ (x , z) = let (y , k) = ⟦ f ⟧ᶠ x in (y , z) , λ (q , r) → k q , r
⟦ swap ⟧ᶠ (x , y) = (y , x) , λ (q , p) → p , q
⟦ assoc ⟧ᶠ ((x , y) , z) = (x , y , z) , λ (p , q , r) → (p , q) , r
⟦ join ⟧ᶠ v = v , λ _ → tt , tt
⟦ split ⟧ᶠ v = v , λ _ → tt
⟦ left ⟧ᶠ x = inl x , λ q → q
⟦ right ⟧ᶠ y = inr y , λ q → q
⟦ branch f _ ⟧ᶠ (inl x) = ⟦ f ⟧ᶠ x
⟦ branch _ g ⟧ᶠ (inr y) = ⟦ g ⟧ᶠ y
⟦ dist ⟧ᶠ (inl x , z) = inl (x , z) , λ q → q
⟦ dist ⟧ᶠ (inr y , z) = inr (y , z) , λ q → q
⟦ test ⟧ᶠ (inl x) = inl x , λ _ → tt
⟦ test ⟧ᶠ (inr y) = inr y , λ _ → tt
⟦ drop _ ⟧ᶠ (_ , z) = z , λ q → tt , q
⟦ new ⟧ᶠ x = x , λ q → q
⟦ take ⟧ᶠ x = x , λ q → q
⟦ exchange ⟧ᶠ (x , v) = (v , x) , λ q → q
⟦ end ⟧ᶠ (x , z) = z , λ q → x , q
⟦ toFst ⟧ᶠ (x , y) = x , λ x' → x' , y
⟦ toSnd ⟧ᶠ (x , y) = y , λ y' → x , y'
⟦ toOwn ⟧ᶠ x = x , λ x' → x'
⟦ toSum ⟧ᶠ (inl x) = inl x , inl
⟦ toSum ⟧ᶠ (inr y) = inr y , inr
⟦ both ⟧ᶠ v = v , λ q → q
⟦ lend f ⟧ᶠ (x , z) = let (r , k) = ⟦ f ⟧ᶠ (x , z) in (k tt .fst , r) , λ _ → tt , tt

-- 確保の回数。
cost : Fn σ τ → gives σ → ℕ
cost (tm _ d) x = allocs d (x , tt)
cost (f ⨾ g) x = cost f x + cost g (⟦ f ⟧ᶠ x .fst)
cost (first f) (x , _) = cost f x
cost (branch f _) (inl x) = cost f x
cost (branch _ g) (inr y) = cost g y
cost new _ = 1
cost (lend f) v = cost f v
cost _ _ = 0

-- 機械の値としての参照。領域のアドレスと、領域の中の位置との組である。
path : Offset → Val
path [] = int (fromℕ 0)
path (π₁ ∷ o) = inl (inl (path o))
path (π₂ ∷ o) = inl (inr (path o))
path (ι₁ ∷ o) = inr (inl (path o))
path (ι₂ ∷ o) = inr (inr (path o))

place : Place → Val
place (p , o) = pair (addr p) (path o)

unpath : Val → Maybe Offset
unpath (int _) = just []
unpath (inl (inl w)) = map-Maybe (π₁ ∷_) (unpath w)
unpath (inl (inr w)) = map-Maybe (π₂ ∷_) (unpath w)
unpath (inr (inl w)) = map-Maybe (ι₁ ∷_) (unpath w)
unpath (inr (inr w)) = map-Maybe (ι₂ ∷_) (unpath w)
unpath _ = nothing

unpath-path : (o : Offset) → unpath (path o) ≡ just o
unpath-path [] = refl
unpath-path (π₁ ∷ o) = cong (map-Maybe (π₁ ∷_)) (unpath-path o)
unpath-path (π₂ ∷ o) = cong (map-Maybe (π₂ ∷_)) (unpath-path o)
unpath-path (ι₁ ∷ o) = cong (map-Maybe (ι₁ ∷_)) (unpath-path o)
unpath-path (ι₂ ∷ o) = cong (map-Maybe (ι₂ ∷_)) (unpath-path o)

matchPlace : Val → (Place → M B) → M B
matchPlace (pair (addr p) w) k = Maybe.rec (M.fail stuck) (λ o → k (p , o)) (unpath w)
matchPlace _ _ = M.fail stuck

-- 場所を受け取って場所を返す計算 `m` を、参照に使う。
through : Val → (Place → M Place) → M Val
through w m = matchPlace w λ l → m l >>= λ l' → M.pure (place l')

-- 場所 `(p , o)` にある和 `v` の中身への参照を作る。
variant : Place → Val → M Val
variant (p , o) v = matchSum v
  (λ _ → M.pure (inl (place (p , ι₁ ∷ o)))) (λ _ → M.pure (inr (place (p , ι₂ ∷ o))))

-- 二つの `own` の対 `v` から、二つの指す先への参照を作る。
pointees : Val → M Val
pointees v = matchPair v λ w₁ w₂ → matchAddr w₁ λ q₁ → matchAddr w₂ λ q₂ →
  M.pure (pair (place (q₁ , [])) (place (q₂ , [])))

-- 機械での実行。
-- `lend` は、`f` が終わったあとに、メモリに触れない。
exec : Fn σ τ → Val → M Val
exec (tm e _) w = run e (w ∷ [])
exec idf w = M.pure w
exec (f ⨾ g) w = exec f w >>= exec g
exec (first f) w = matchPair w λ w₁ w₂ → exec f w₁ >>= λ w₁' → M.pure (pair w₁' w₂)
exec swap w = matchPair w λ w₁ w₂ → M.pure (pair w₂ w₁)
exec assoc w = matchPair w λ w₁₂ w₃ → matchPair w₁₂ λ w₁ w₂ → M.pure (pair w₁ (pair w₂ w₃))
exec join w = M.pure w
exec split w = M.pure w
exec left w = M.pure (inl w)
exec right w = M.pure (inr w)
exec (branch f g) w = matchSum w (exec f) (exec g)
exec dist w = matchPair w λ w₁ w₂ →
  matchSum w₁ (λ w₁ → M.pure (inl (pair w₁ w₂))) (λ w₁ → M.pure (inr (pair w₁ w₂)))
exec test w = M.pure w
exec (drop _) w = matchPair w λ _ w₂ → M.pure w₂
exec new w = M.alloc w >>= λ p → M.pure (addr p)
exec take w = matchAddr w M.free
exec exchange w = matchPair w λ r v → matchPlace r λ l → M.swap l v >>= λ v' → M.pure (pair r v')
exec end w = matchPair w λ _ w₂ → M.pure w₂
exec toFst w = through w λ (p , o) → M.pure (p , π₁ ∷ o)
exec toSnd w = through w λ (p , o) → M.pure (p , π₂ ∷ o)
exec toOwn w = through w λ l → M.load l >>= λ v → matchAddr v λ q → M.pure (q , [])
exec toSum w = matchPlace w λ l → M.load l >>= variant l
exec both w = matchPlace w λ l → M.load l >>= pointees
exec (lend f) w = matchPair w λ w₁ w₂ → matchAddr w₁ λ p →
  exec f (pair (place (p , [])) w₂) >>= λ r → M.pure (pair (addr p) r)

-- 値 `x` の中の参照が、どの場所を指すか。証明にだけ現れる。
Where : (σ : RTy) → gives σ → Type
Where (val _) _ = Unit
Where (ref _) _ = Σ[ l ∈ Place ] Around l
Where (σ ⊗ τ) (x , y) = Where σ x × Where τ y
Where (σ ⊕ τ) (inl x) = Where σ x
Where (σ ⊕ τ) (inr y) = Where τ y
Where (box σ) x = Where σ x

private variable
  h : Heap Val
  w w₁ w₂ : Val

-- 表現関係。参照は、指す先の場所の表現を持つ。
data Rep : (σ : RTy) (x : gives σ) → Where σ x → Val → HProp Val where
  val : ∀ {x} → R a x w h → Rep (val a) x tt w h
  ref : ∀ {x l C} → Points l C a x h → Rep (ref a) x (l , C) (place l) h
  pair : ∀ {x y g g'} → (Rep σ x g w₁ ∗ Rep τ y g' w₂) h →
    Rep (σ ⊗ τ) (x , y) (g , g') (pair w₁ w₂) h
  inl : ∀ {x g} → Rep σ x g w h → Rep (σ ⊕ τ) (inl x) g (inl w) h
  inr : ∀ {y g} → Rep τ y g w h → Rep (σ ⊕ τ) (inr y) g (inr w) h
  box : ∀ {x g p} → (p ↦ w ∗ Rep σ x g w) h → Rep (box σ) x g (addr p) h

-- ライフタイムの終わりに、値 `x` の中の参照が返すもの。
-- 参照は、指す先の場所の表現を、最後の中身 `q` について返す。ほかの値は何も返さない。
Owed : (σ : RTy) (x : gives σ) → Where σ x → owes σ x → HProp Val
Owed (val _) _ _ _ = emp
Owed (ref a) _ (l , C) x' = Points l C a x'
Owed (σ ⊗ τ) (x , y) (g , g') (q , q') = Owed σ x g q ∗ Owed τ y g' q'
Owed (σ ⊕ τ) (inl x) g q = Owed σ x g q
Owed (σ ⊕ τ) (inr y) g q = Owed τ y g q
Owed (box σ) x g q = Owed σ x g q

-- 結果 `w'` は `y` を表す。
-- 結果の中の参照が `q` を返すと、引数の中の参照は `k q` を返したことになる。
data After (σ τ : RTy) (x : gives σ) (g : Where σ x) :
    Σ[ y ∈ gives τ ] (owes τ y → owes σ x) → Val → HProp Val where
  after : ∀ {y k g' w'} → (Rep τ y g' w' ∗ all λ q → Owed τ y g' q −∗ Owed σ x g (k q)) h →
    After σ τ x g (y , k) w' h

private
  match-place : (l : Place) (k : Place → M B) → matchPlace (place l) k ≡ k l
  match-place (p , o) k = cong (Maybe.rec (M.fail stuck) λ o → k (p , o)) (unpath-path o)

  triple-place : ∀ {n P} {Q : B → HProp Val} (l : Place) {k : Place → M B} →
    CountedTriple n P (k l) Q → CountedTriple n P (matchPlace (place l) k) Q
  triple-place {n = n} {P = P} {Q = Q} l {k = k} =
    subst (λ m → CountedTriple n P m Q) (sym (match-place l k))

  -- 引数の中の参照が、そのまま結果の中にあるとき。
  still : ∀ {x g y g' w'} {k : owes τ y → owes σ x} →
    (∀ q → Owed τ y g' q ⊢ Owed σ x g (k q)) → Rep τ y g' w' ⊢ After σ τ x g (y , k) w'
  still f r = after (sep-mono (λ r → r) (λ { ε q _ o → f q o }) (sep-emp⁻ r))

  -- 結果が参照を含まなければ、借りた場所は、何も渡さずに戻る。
  back : {P : HProp Val} → emp −∗ P ∗ emp ⊢ P
  back {P} k = sep-emp (wand-elim {P = emp} {Q = P ∗ emp} (sep-emp⁻ {P = emp −∗ P ∗ emp} k))

  -- 場所を借りて場所を返す計算の仕様から、参照についての仕様を作る。
  runs-through : ∀ {m c x g w} → Reborrows a b m c →
    CountedTriple 0 (Rep (ref a) x g w) (through w m) (After (ref a) (ref b) x g (c x))
  runs-through {m = m} H = counted λ where
    h f s (ref {l = l} {C = C} r) → triple-place l {k = λ l → m l >>= λ l' → M.pure (place l')}
      (triple-bind (H l C _) λ l' → triple-pure λ (C' , r) →
        after (sep-mono (ref {l = l'} {C = C'}) (λ k → k) r))
      .spec h f s r

-- 値として持てる参照の適合性。
-- 関数 `f` の実行は、メモリエラーを起こさずに停止し、`⟦ f ⟧ᶠ` のとおりに動く。
runs : (f : Fn σ τ) (x : gives σ) (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (After σ τ x g (⟦ f ⟧ᶠ x))
runs (tm e d) x _ w = triple-conseq (λ { (val r) → sep-emp⁻ r }) (fundamental d (x , tt) (w ∷ []))
  λ _ r → still (λ _ o → o) (val r)
runs idf _ _ _ = triple-pure (still λ _ o → o)
runs {σ = σ} {τ = ρ} (_⨾_ {τ = τ} f f') x g w = triple-bind (runs f x g w) λ _ → counted λ where
    h fr s (after {g' = g₁} r) →
      triple-conseq (λ r → r) (triple-frame (Back g₁) (runs f' y g₁ _)) (λ _ → λ where
        (sep d (after r) t) → after (sep-mono (λ r → r) (joined g₁) (sep-assoc (sep d r t))))
        .spec h fr s r
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
  z = ⟦ f' ⟧ᶠ y .fst
  k' = ⟦ f' ⟧ᶠ y .snd
  Back : Where τ y → HProp Val
  Back g₁ = all λ q → Owed τ y g₁ q −∗ Owed σ x g (k q)
  joined : ∀ g₁ {g₂} → (all λ q → Owed ρ z g₂ q −∗ Owed τ y g₁ (k' q)) ∗ Back g₁ ⊢
    all λ q → Owed ρ z g₂ q −∗ Owed σ x g (k (k' q))
  joined g₁ {g₂} t q = wand-trans {P = P₂} {Q = P₁} {S = P₀}
    (sep-mono {P' = P₂ −∗ P₁} {Q' = P₁ −∗ P₀} (λ t → t q) (λ t → t (k' q)) t)
    where
    P₂ = Owed ρ z g₂ q
    P₁ = Owed τ y g₁ (k' q)
    P₀ = Owed σ x g (k (k' q))
runs (first {σ = σ} {τ = τ} {ρ = ρ} f) (x , z) (g , g') _ = counted λ where
    h fr s (pair {w₁ = w₁} {w₂ = w₂} r) →
      triple-then (triple-frame (Rep ρ z g' w₂) (runs f x g w₁)) (λ _ → triple-pure λ where
        (sep d (after {g' = g₁} r) r') → after (sep-mono pair (λ t (q , q') → widen g₁ q q' (t q))
          (sep-assoc⁻ (sep-mono (λ r → r) sep-comm (sep-assoc (sep d r r')))))) .spec h fr s r
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
  widen : ∀ g₁ q q' → Owed τ y g₁ q −∗ Owed σ x g (k q) ⊢
    Owed τ y g₁ q ∗ Owed ρ z g' q' −∗ Owed σ x g (k q) ∗ Owed ρ z g' q'
  widen g₁ q q' t d o = sep-mono (wand-elim {P = Owed τ y g₁ q} {Q = Owed σ x g (k q)}) (λ o → o)
    (sep-assoc⁻ (sep d t o))
runs swap _ _ _ = counted λ where
  h f s (pair r) →
    triple-pure (λ r → still (λ _ → sep-comm) (pair (sep-comm r))) .spec h f s r
runs assoc _ _ _ = counted λ where
  h f s (pair (sep d (pair r) r')) →
    triple-pure (λ r → still (λ _ → sep-assoc⁻) (pair (sep-mono (λ r → r) pair (sep-assoc r))))
      .spec h f s (sep d r r')
runs join _ _ _ = counted λ where
  h f s (pair (sep d (val r) (val r'))) →
    triple-pure (λ r → still (λ _ → emp-sep⁻) (val (prod r))) .spec h f s (sep d r r')
runs split _ _ _ = counted λ where
  h f s (val (prod r)) →
    triple-pure (λ r → still (λ _ → emp-sep) (pair (sep-mono val val r))) .spec h f s r
runs left _ _ _ = triple-pure λ r → still (λ _ o → o) (inl r)
runs right _ _ _ = triple-pure λ r → still (λ _ o → o) (inr r)
runs (branch f _) (inl x) g _ = counted λ where
  h fr s (inl r) →
    triple-conseq (λ r → r) (runs f x g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
runs (branch _ f) (inr y) g _ = counted λ where
  h fr s (inr r) →
    triple-conseq (λ r → r) (runs f y g _) (λ _ → λ { (after r) → after r }) .spec h fr s r
runs dist (inl _ , _) _ _ = counted λ where
  h f s (pair (sep d (inl r) r')) →
    triple-pure (λ r → still (λ _ o → o) (inl (pair r))) .spec h f s (sep d r r')
runs dist (inr _ , _) _ _ = counted λ where
  h f s (pair (sep d (inr r) r')) →
    triple-pure (λ r → still (λ _ o → o) (inr (pair r))) .spec h f s (sep d r r')
runs test (inl _) _ _ = triple-pure λ { (val (inl r)) → still (λ _ o → o) (inl (val r)) }
runs test (inr _) _ _ = triple-pure λ { (val (inr r)) → still (λ _ o → o) (inr (val r)) }
runs {τ = σ} (drop c) (_ , z) (_ , g) _ = counted λ where
  h f s (pair {w₂ = w} (sep d (val r) r')) → triple-pure
    (λ r → still (λ _ → emp-sep⁻) (emp-sep {P = Rep σ z g w} r)) .spec h f s (sep d (R-copy c r) r')
runs new _ _ w =
  triple-bind (triple-conseq emp-sep⁻ (triple-frame _ (triple-alloc w)) λ _ r → r) λ _ →
    triple-pure λ r → still (λ _ o → o) (box r)
runs {τ = σ} take x g _ = counted λ where
  h f s (box {w = w} {p = p} r) → triple-conseq (λ r → r) (triple-frame _ (triple-free p w))
    (λ c r → let (e , r) = lift-sep r in
      still (λ _ o → o) (subst (λ c → Rep σ x g c _) (sym e) r)) .spec h f s r
runs exchange _ _ _ = counted λ where
  h f s (pair {w₂ = w} (sep d (ref {l = p , o} {C = C , hC} r) (val r'))) → triple-place (p , o)
    {k = λ l → M.swap l w >>= λ w' → M.pure (pair (place (p , o)) w')}
    (triple-then (triple-swap-at C hC p _) λ _ → triple-pure λ r →
      still (λ _ o → o) (pair (sep-mono (ref {C = C , hC}) val r))) .spec h f s (sep d r r')
runs end _ (_ , g) _ = counted λ where
  h f s (pair (sep d (ref r) r')) →
    triple-pure (λ r → after (sep-mono (λ r → r) (λ r _ d o → sep d r o) (sep-comm r)))
      .spec h f s (sep d r r')
runs toFst _ _ _ = runs-through at-fst
runs toSnd _ _ _ = runs-through at-snd
runs toOwn _ _ _ = runs-through at-own
runs toSum (inl _) _ _ = counted λ where
  h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
    (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
      h f s (sep d z (inl {w = w} r)) →
        triple-pure (λ r → after (sep-mono
          (λ r → inl (ref {C = _ , hole-part C ι₁ inl (λ _ → refl) hC} r)) (λ k → k)
          (lend-inl C w r))) .spec h f s (sep d z r)) .spec h f s r
runs toSum (inr _) _ _ = counted λ where
  h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
    (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
      h f s (sep d z (inr {w = w} r)) →
        triple-pure (λ r → after (sep-mono
          (λ r → inr (ref {C = _ , hole-part C ι₂ inr (λ _ → refl) hC} r)) (λ k → k)
          (lend-inr C w r))) .spec h f s (sep d z r)) .spec h f s r
runs both _ _ _ = counted λ where
  h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= pointees}
    (triple-bind {g = pointees} (triple-load-at C hC p) λ _ → counted λ where
      h f s (sep d z (prod (sep d' (own {w = w₁} {p = q₁} r₁) (own {w = w₂} {p = q₂} r₂)))) →
        triple-pure (λ r → after (sep-mono
          (λ r → pair (sep-mono (λ r → ref {C = _ , hole-root} (w₁ , r))
            (λ r → ref {C = _ , hole-root} (w₂ , r)) r))
          (λ z _ d o → pair (addr q₁) (addr q₂) , sep d z (prod (sep-mono own-at own-at o)))
          (sep-comm r))) .spec h f s (sep d z (sep d' r₁ r₂))) .spec h f s r
runs (lend {a = a} {b = b} {c = c} f) (x , z) g _ = counted λ where
  h fr s (pair (sep d (val (own {w = w} {p = p} r)) (val r'))) →
    triple-then (triple-conseq (λ r → pair (sep-mono (λ r → ref (w , r)) val r))
        (runs f (x , z) (((p , []) , _ , hole-root) , tt) _) λ _ r → r)
      (λ _ → triple-pure λ where
        (after r) → still (λ _ o → o)
          (pair (sep-mono (λ k → val (own-at (back (k tt)))) (λ r → r) (sep-comm r))))
      .spec h fr s (sep d r r')

-- 例。和 `b` の左右で、二つの参照のどちらを返すかを決める。返さないほうは、そこで使い終える。
choose : Fn (val (sum u64 u64) ⊗ (ref a ⊗ ref a)) (ref a)
choose = first test ⨾ dist ⨾ branch (drop tt ⨾ swap ⨾ end) (drop tt ⨾ end)

-- 二つの領域を同時に借り、`choose` の返した参照をいったんメモリに保存し、取り出して、書き換えに使う。
update : Fn (val (own (prod (own u64) (own u64))) ⊗ val (prod (sum u64 u64) u64))
  (val (own (prod (own u64) (own u64))) ⊗ val u64)
update = lend (first both ⨾ swap ⨾ first (split ⨾ swap) ⨾ assoc ⨾ swap ⨾
  first (choose ⨾ new ⨾ take) ⨾ exchange ⨾ end)

_ : ∀ {x y n v} → ⟦ update ⟧ᶠ ((x , y) , (inl n , v)) .fst ≡ ((v , y) , x)
_ = refl

_ : ∀ {x y n v} → ⟦ update ⟧ᶠ ((x , y) , (inr n , v)) .fst ≡ ((x , v) , y)
_ = refl
