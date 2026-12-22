-- 参照を受け取り、参照を返す関数
--
-- 可変借用を、今の中身と最後の中身の対と読む (RustHorn の予言)。
-- 最後の中身は借り手が決める。貸し手にとっては、まだ分からない値である。
-- 貸し手と借り手が矛盾しないことを、二人の条件をともに満たす対がちょうど一つあることと定める。
-- これは、線形論理の全域性空間 (Loader 1994) の直交性と同じ形である。
--
-- この定め方だけから、次の二つが出る。
--
-- - どの借り手とも矛盾しない貸し手は、今の中身を一つに決め、最後の中身には何も条件を付けない
--   (`consistent-lend`)。
-- - 矛盾しない貸し手をいつも矛盾しない貸し手に移す関係は、ちょうどレンズのグラフである
--   (`safe-lens`、`lens-safe`)。レンズの `put` は、Aeneas の後方関数に当たる。
--
-- 関係の合成は、レンズの合成に当たる (`graph-then`)。
--
-- 今の中身の型 `A` と最後の中身の型 `A'` は、別の型として扱う。
-- 可変借用では `A'` は `A` と同じである。ただの値を渡すときは、`A'` を `Unit` にする。
-- 値と借用、または同じときに終わる借用をいくつか渡すときは、`A` と `A'` を対にする。
module SankhataTheory.Reborrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; compEquiv; invEquiv; invEq; equivFun; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; not; not≢const)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd; Σ-contractFst; Σ-swap-≃)
open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no; decRec; Discrete→isSet)

private variable
  A A' B B' C C' : Type

-- 貸し手。今の中身 `x` と最後の中身 `x'` に付ける条件である。
Lender : Type → Type → Type₁
Lender A A' = A → A' → Type

-- 借り手 `g` は、今の中身を読んで、最後の中身を決める。
-- 貸し手 `S` は、どの借り手とも矛盾しない。
Consistent : Lender A A' → Type
Consistent {A} {A'} S = (g : A → A') → isContr (Σ[ x ∈ A ] S x (g x))

-- 中身が `x₀` の場所を貸す。最後の中身には、何も条件を付けない。
lend : A → Lender A A'
lend x₀ x _ = x₀ ≡ x

lend-consistent : (x₀ : A) → Consistent {A' = A'} (lend x₀)
lend-consistent x₀ _ = isContrSingl x₀

-- 今の中身が最後の中身と等しいという条件は、矛盾する。値の流れに閉路ができるからである。
-- 借り手が `not` なら、条件を満たす対はない。
loop-inconsistent : ¬ Consistent {Bool} (λ x x' → x ≡ x')
loop-inconsistent c = let (x , p) = c not .fst in not≢const x (sym p)

private
  -- 集合の上の族の全空間が命題なら、族の値も命題である。
  fibre-prop : isSet A → {P : A → Type} → isProp (Σ A P) → (a : A) → isProp (P a)
  fibre-prop sA {P} h a p q =
    subst (λ r → PathP (λ i → P (r i)) p q) (sA _ _ _ refl) (cong snd (h (a , p) (a , q)))

-- `g₀` は、借り手が少なくとも一人いることを言う。
module _ (dA : Discrete A) (g₀ : A → A') {S : Lender A A'} (c : Consistent S) where
  private
    sA : isSet A
    sA = Discrete→isSet dA

    x₀ : A
    x₀ = c g₀ .fst .fst

    -- 条件を満たす対の、今の中身は `x₀` だけである。
    -- もう一つあれば、どちらとも両立する借り手 `g` を作れて、対が一つであることに反する。
    now : ∀ {x x'} → S x x' → x₀ ≡ x
    now {x} {x'} s = decRec sym (λ n → cong fst (isContr→isProp (c g)
        (x₀ , subst (S x₀) (sym (off n)) (c g₀ .fst .snd)) (x , subst (S x) (sym on) s)))
      (dA x x₀)
      where
      g : A → A'
      g y = decRec (λ _ → x') (λ _ → g₀ y) (dA x y)
      on : g x ≡ x'
      on with dA x x
      ... | yes _ = refl
      ... | no n = ⊥.rec (n refl)
      off : ¬ (x ≡ x₀) → g x₀ ≡ g₀ x₀
      off n with dA x x₀
      ... | yes p = ⊥.rec (n p)
      ... | no _ = refl

    later : ∀ x' → S x₀ x'
    later x' = let (x , s) = c (λ _ → x') .fst in subst (λ x → S x x') (sym (now s)) s

    S-prop : ∀ x x' → isProp (S x x')
    S-prop x x' = fibre-prop sA {λ x → S x x'} (isContr→isProp (c λ _ → x')) x

  consistent-lend : Σ[ x₀ ∈ A ] ((x : A) (x' : A') → S x x' ≃ lend x₀ x x')
  consistent-lend = x₀ , λ x x' →
    propBiimpl→Equiv (S-prop x x') (sA _ _) now (λ p → subst (λ x → S x x') p (later x'))

-- 受け取るものと返すものの、今の中身と最後の中身の間の関係。関数の、予言による読み方である。
Relation : (A A' B B' : Type) → Type₁
Relation A A' B B' = A → A' → B → B' → Type

-- 貸し手 `S` から受け取ったものを、関係 `R` を通して、次の借り手に渡す。
via : Lender A A' → Relation A A' B B' → Lender B B'
via {A} {A'} S R y y' = Σ[ x ∈ A ] Σ[ x' ∈ A' ] S x x' × R x x' y y'

-- 矛盾しない貸し手を、いつも矛盾しない貸し手に移す。
Safe : Relation A A' B B' → Type₁
Safe {A} {A'} R = (S : Lender A A') → Consistent S → Consistent (via S R)

-- 関数の、後方関数による読み方。`get` は、返すものの今の中身を決める。
-- `put` は、返したものの最後の中身を受け取って、受け取ったものの最後の中身を決める。
record Lens (A A' B B' : Type) : Type where
  field
    get : A → B
    put : A → B' → A'

open Lens

graph : Lens A A' B B' → Relation A A' B B'
graph l x x' y y' = (l .get x ≡ y) × (l .put x y' ≡ x')

-- 後方関数は、どの貸し手とも矛盾しない。次の借り手 `g` を後方関数で引き戻すと、もとの借り手になる。
lens-safe : (l : Lens A A' B B') → Safe (graph l)
lens-safe {A} {B = B} l S c g = push (c' .fst) , λ (_ , _ , _ , s , p , q) → hit s p q
  where
  g' = λ x → l .put x (g (l .get x))
  c' = c g'
  push : Σ[ x ∈ A ] S x (g' x) → Σ[ y ∈ B ] via S (graph l) y (g y)
  push (x , s) = l .get x , x , _ , s , refl , refl
  hit : ∀ {x x' y} (s : S x x') (p : l .get x ≡ y) (q : l .put x (g y) ≡ x') →
    push (c' .fst) ≡ (y , x , x' , s , p , q)
  hit {x} s p q =
    J (λ y p → ∀ {x'} (s : S x x') (q : l .put x (g y) ≡ x') →
        push (c' .fst) ≡ (y , x , x' , s , p , q))
      (λ s q → J (λ x' q → (s : S x x') → push (c' .fst) ≡ (_ , x , x' , s , refl , q))
        (λ s → cong push (c' .snd (x , s))) q s)
      p s q

-- 矛盾しない貸し手をいつも矛盾しない貸し手に移す関係は、レンズのグラフである。
safe-lens : isSet A → isSet A' → Discrete B → (B → B') → {R : Relation A A' B B'} → Safe R →
  Σ[ l ∈ Lens A A' B B' ] ((x : A) (x' : A') (y : B) (y' : B') → R x x' y y' ≃ graph l x x' y y')
safe-lens {A} {A'} {B} {B'} sA sA' dB g₀ {R} safe = l , λ x x' y y' →
  propBiimpl→Equiv (R-prop x x' y y') (isProp× (sB _ _) (sA' _ _)) (to x) (from x)
  where
  sB = Discrete→isSet dB

  -- `x` を貸すと、返すものの今の中身が決まる。
  lent : (x : A) → Σ[ y₀ ∈ B ] ((y : B) (y' : B') → via (lend x) R y y' ≃ lend y₀ y y')
  lent x = consistent-lend dB g₀ (safe (lend x) (lend-consistent x))

  back : (x : A) (y' : B') → via (lend x) R (lent x .fst) y'
  back x y' = invEq (lent x .snd _ _) refl

  l : Lens A A' B B'
  l .get x = lent x .fst
  l .put x y' = back x y' .snd .fst

  via-prop : ∀ x y y' → isProp (via (lend x) R y y')
  via-prop x y y' = isOfHLevelRespectEquiv 1 (invEquiv (lent x .snd y y')) (sB _ _)

  R-prop : ∀ x x' y y' → isProp (R x x' y y')
  R-prop x x' y y' r r' = cong snd (h (refl , r) (refl , r'))
    where
    h : isProp ((x ≡ x) × R x x' y y')
    h = fibre-prop sA' {λ x' → (x ≡ x) × R x x' y y'}
      (fibre-prop sA {λ x₁ → Σ[ x' ∈ A' ] (x ≡ x₁) × R x₁ x' y y'} (via-prop x y y') x) x'

  to : ∀ x {x' y y'} → R x x' y y' → graph l x x' y y'
  to x {x'} {y} {y'} r =
    let p = equivFun (lent x .snd y y') (x , x' , refl , r) in
    p , cong (λ v → v .snd .fst)
      (via-prop x _ y' (back x y') (x , x' , refl , subst (λ y → R x x' y y') (sym p) r))

  from : ∀ x {x' y y'} → graph l x x' y y' → R x x' y y'
  from x {x'} {y} {y'} (p , q) =
    let (_ , _ , e , r) = back x y' in
    subst2 (λ x' y → R x x' y y') q p
      (subst (λ x₁ → R x₁ (l .put x y') (l .get x) y') (sym e) r)

-- レンズの合成。後方関数は、逆の順に合成する。
_then_ : Lens A A' B B' → Lens B B' C C' → Lens A A' C C'
(l then m) .get x = m .get (l .get x)
(l then m) .put x z' = l .put x (m .put (l .get x) z')

-- 予言の関係の合成は、後方関数の合成に当たる。
graph-then : (l : Lens A A' B B') (m : Lens B B' C C') → ∀ x x' z z' →
  (Σ[ y ∈ B ] Σ[ y' ∈ B' ] graph l x x' y y' × graph m y y' z z') ≃ graph (l then m) x x' z z'
graph-then {B = B} {B' = B'} l m x x' z z' =
  compEquiv (isoToEquiv (iso
      (λ (y , y' , (p , q) , r , t) → (y , p) , (y' , t) , q , r)
      (λ ((y , p) , (y' , t) , q , r) → y , y' , (p , q) , r , t)
      (λ _ → refl) (λ _ → refl)))
    (compEquiv (Σ-contractFst {B = λ (y , _) → Σ[ (y' , _) ∈ singl (m .put y z') ] Rest y y'}
        (isContrSingl (l .get x)))
      (compEquiv (Σ-contractFst {B = λ (y' , _) → Rest (l .get x) y'} (isContrSingl _)) Σ-swap-≃))
  where
  Rest : B → B' → Type
  Rest y y' = (l .put x y' ≡ x') × (m .get y ≡ z)
