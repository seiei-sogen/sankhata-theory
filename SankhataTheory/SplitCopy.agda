-- 後方関数が分かれる関数の実行が、別々の二つの分離含意を残す場合
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、`LifetimeOrder.SplitEither` を、
-- 参照の指す先の型が領域を持たない (`Copy`) 場合に限って調べる。
-- 使う道具は、言語によらない補題 `OneOrder.one-apart-no-common` である。
--
-- 予想は、型を返す定義として書き、そのあとで証明する。
--
-- `CopyRefs σ` は、型 `σ` の中の参照の指す先の型が、どれも領域を持たないことをいう。
-- 参照でない成分 (`val`) の型は、領域を持ってよい。`box` の領域も、あってよい。
-- `box` の中の参照には、同じ条件が掛かる。
--
-- 示したこと。
--
-- - `owed-exact`。`CopyRefs σ` なら、ライフタイムの終わりに返す述語 (`Owed`) を満たす断片は、あっても一つである。
-- - `owed-exact-any-fails`。`owed-exact` から `CopyRefs σ` を外した文は、成り立たない。
--   指す先の型が `own u64` の参照では、指す先の領域の番地が違う二つの断片が、同じ値を返す述語を満たす。
-- - `split-rest`。引数の型 `σ` と結果の型 `τ` が、どちらも `CopyRefs` を満たすとする。
--   結果の表現の断片と交わらない残りの断片が、`short`、`long` の順に使え、その後方関数の組が、
--   ライフタイムごとの関数 `k` に分かれた形をしているなら、残りは、`k` について、別々に使える。
-- - `split-either-copy`。同じ型の範囲で、関数 `f` と引数 `x` について、純粋な意味の後方関数の組が、
--   ライフタイムごとの関数 `k` に分かれるなら、`f` の実行は、引数の表現から始めて、
--   別々の二つの分離含意の仕様 (`AfterAny`) を、`k` について満たす。確保の回数は、ちょうど `cost f x` である。
--
-- `split-rest` は、`one-apart-no-common` に、表現の述語の三つの性質を代入して出す。
-- 返す述語を満たす断片が、あっても一つであること (`owed-exact`)。
-- 返す断片と交わらない断片は、返す値を取り替えた断片とも交わらないこと (`owed-apart`)。
-- `short` の終わりに返す述語を満たす断片が、どれかの値について一つあれば、
-- 返す断片のすべてに、同じ中身で入っている番地が、ないこと (`owed-no-common`)。
-- 三つ目は、`Copy` の型のどの値にも、表す機械の値の違う、もう一つの値があること (`other`) から出る。
-- `split-either-copy` は、`TwoLifetimes.runs` の事後条件を、`split-rest` で書き換えたものである。
--
-- 示していないこと。
-- 指す先の型が領域を持つ場合の `LifetimeOrder.SplitEither` は、このモジュールでは、扱っていない。
-- `split-either-copy` から `CopyRefs` を丸ごと外した文 (`LifetimeOrder.SplitEither`) は、`LifetimeOrder.split-either` が示す。
-- `split-rest` から `CopyRefs` を丸ごと外した文が、偽であるかどうかは、分かっていない。
-- 仮定は、弱められる。証明が `CopyRefs` を使うのは、引数の型では `long` の終わりの述語、
-- 結果の型では `short` の終わりの述語に、補題を当てる所だけである。弱めた形は、`SplitCopyAt` で示す。
-- このモジュールの証明は、`SplitCopyAt` の証明と、重ねて置いてある。`SplitCopyAt` の定理の系に書き直す整理は、していない。
-- `split-either-copy` でなければ出ない仕様の例も、このモジュールには、ない (`Example` の所に書く)。
open import SankhataTheory.Allocator

module SankhataTheory.SplitCopy (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using ([])
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Nat using (znots; discreteℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import SankhataTheory.Syntax using (u64; prod; sum; own; Copy; Word64; toℕ; fromℕ)
open import SankhataTheory.Pure using (⟦_⟧)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; u64; prod; inl; inr; own; R-copy)
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L using (At; hole-root)
open import SankhataTheory.Reference L using (Around; Points)
open import SankhataTheory.FirstClass L using (place)
open import SankhataTheory.BothOrders using (unemp)
open import SankhataTheory.OneOrder using (Exact; NoCommon; one-apart-no-common)
open import SankhataTheory.TwoLifetimes L
open import SankhataTheory.LifetimeOrder L using (ShortFirst; Either; rep-room)

-- 型の中の参照の指す先の型が、どれも、領域を持たない (`Copy`)。
CopyRefs : RTy → Type
CopyRefs (val _) = Unit
CopyRefs (ref _ a) = Copy a
CopyRefs (σ ⊗ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (σ ⊕ τ) = CopyRefs σ × CopyRefs τ
CopyRefs (box σ) = CopyRefs σ

-- 予想 1。参照の指す先の型が領域を持たなければ、ライフタイムの終わりに返す述語を満たす断片は、あっても一つである。
OwedExact : Type
OwedExact = ∀ {σ} → CopyRefs σ → (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 2。予想 1 から、指す先の型が領域を持たないことを外した文。
OwedExactAny : Type
OwedExactAny = ∀ {σ} (x : gives σ) (g : Where σ x) (ℓ : Life) (q : owes σ x ℓ) →
  Exact (Owed σ x g ℓ q)

-- 予想 3。結果の表現と交わらない残りの断片が、`short`、`long` の順に使え、後方関数の組が、
-- ライフタイムごとの関数 `k` に分かれた形をしているなら、残りは、別々に使える。
-- 引数の型と結果の型の、参照の指す先の型は、どれも、領域を持たないとする。
SplitRest : Type
SplitRest = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (x : gives σ) (g : Where σ x) (y : gives τ) (g' : Where τ y) (k : Apart σ τ x y)
  (w' : Val) (a h : Heap Val) → Rep τ y g' w' a → Disjoint a h →
  ShortFirst σ τ x g y g' (λ q → k short q , k long) h → Either σ τ x g y g' k h

-- 予想 4。`LifetimeOrder.SplitEither` を、参照の指す先の型が領域を持たない場合に限った文。
-- 純粋な意味の後方関数の組が、ライフタイムごとの関数 `k` に分かれる関数の実行は、別々の二つの分離含意を残す。
SplitEitherCopy : Type
SplitEitherCopy = ∀ {σ τ} → CopyRefs σ → CopyRefs τ →
  (f : Fn σ τ) (x : gives σ) (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))

-- ここから、予想 1 と 2 の証明。

private
  inlᵛ inrᵛ : Val → Val
  inlᵛ = inl
  inrᵛ = inr

-- `Copy` の型の値を表す機械の値は、一つに決まる。
R-fun : ∀ {a v w w'} {h₁ h₂ : Heap Val} → Copy a → R a v w h₁ → R a v w' h₂ → w ≡ w'
R-fun _ (u64 _) (u64 _) = refl
R-fun (c₁ , c₂) (prod (sep _ r₁ r₂)) (prod (sep _ r₁' r₂')) = cong₂ pair (R-fun c₁ r₁ r₁') (R-fun c₂ r₂ r₂')
R-fun (c , _) (inl r) (inl r') = cong inlᵛ (R-fun c r r')
R-fun (_ , c) (inr r) (inr r') = cong inrᵛ (R-fun c r r')

-- 指す先の型が領域を持たなければ、場所の表現を満たす断片は、あっても一つである。
points-exact : ∀ {a} → Copy a → (l : Place) (C : Around l) (q : ⟦ a ⟧) → Exact (Points l C a q)
points-exact c (p , o) (C , hC) q (w , sep d pts r) (w' , sep d' pts r') =
  cong₂ (λ u k → single p (C u) ∪ k) (R-fun c r r') (unemp (R-copy c r) ∙ sym (unemp (R-copy c r')))

-- 予想 1 の証明。
owed-exact : OwedExact
owed-exact {val _} _ x g ℓ q ε ε = refl
owed-exact {ref short a} c x (l , C) short q o o' = points-exact c l C q o o'
owed-exact {ref long a} c x (l , C) long q o o' = points-exact c l C q o o'
owed-exact {ref short a} c x (l , C) long q ε ε = refl
owed-exact {ref long a} c x (l , C) short q ε ε = refl
owed-exact {σ ⊗ τ} (c , c') (x , y) (g , g') ℓ (q , q') (sep d o₁ o₂) (sep d' o₁' o₂') =
  cong₂ _∪_ (owed-exact {σ} c x g ℓ q o₁ o₁') (owed-exact {τ} c' y g' ℓ q' o₂ o₂')
owed-exact {σ ⊕ τ} (c , _) (inl x) g ℓ q o o' = owed-exact {σ} c x g ℓ q o o'
owed-exact {σ ⊕ τ} (_ , c) (inr y) g ℓ q o o' = owed-exact {τ} c y g ℓ q o o'
owed-exact {box σ} c x g ℓ q o o' = owed-exact {σ} c x g ℓ q o o'

-- 予想 2 の反例。指す先が `own u64` の参照は、指す先の領域の番地が違う二つの断片で、同じ値を返せる。
owed-exact-any-fails : ¬ OwedExactAny
owed-exact-any-fails H =
  ¬just≡nothing (λ i → H {σ = ref short (own u64)} n ((0 , []) , (λ w → w) , hole-root) short n
    (frag 1 (disjoint-single-left {h = single 1 (int n) ∪ ∅} {a = 0} {w = addr 1} refl))
    (frag 2 (disjoint-single-left {h = single 2 (int n) ∪ ∅} {a = 0} {w = addr 2} refl)) i 1)
  where
  n = fromℕ 0

  frag : (p : Addr) → Disjoint (single 0 (addr p)) (single p (int n) ∪ ∅) →
    At 0 (λ w → w) (own u64) n (single 0 (addr p) ∪ (single p (int n) ∪ ∅))
  frag p d = addr p , sep d pts (own (sep (disjoint-empty-right (single p (int n))) pts (u64 ε)))

-- ここから、予想 3 の証明。

-- 断片の合併についての、二つの小さな補題。`SplitCopyAt` でも使う。
keep-left : {x y : Maybe Val} {w : Val} → orElse x y ≡ just w → y ≡ nothing → x ≡ just w
keep-left {x} {y} e en with orElse≡just x y e
... | inl e₁ = e₁
... | inr e₂ = ⊥.rec (¬nothing≡just (sym en ∙ e₂))

left-nothing : {x y : Maybe Val} {v : Val} → (x ≡ nothing) ⊎ (y ≡ nothing) → y ≡ just v → x ≡ nothing
left-nothing (inl e) _ = e
left-nothing (inr e) ej = ⊥.rec (¬just≡nothing (sym ej ∙ e))

private
  unint : Val → Word64
  unint (int n) = n
  unint _ = fromℕ 0

  unpair₁ : Val → Val
  unpair₁ (pair w _) = w
  unpair₁ w = w

  uninj : Val → Val
  uninj (inl w) = w
  uninj (inr w) = w
  uninj w = w

  single-at : {a b : Addr} {v w : Val} → Dec (a ≡ b) → single a v b ≡ just w → v ≡ w
  single-at {a = a} {v = v} {w} (yes e) p =
    just-inj v w (sym (single-same a v) ∙ subst (λ c → single a v c ≡ just w) (sym e) p)
  single-at {v = v} (no ne) p = ⊥.rec (¬nothing≡just (sym (single-diff v ne) ∙ p))

  around-inj : ∀ {o} {C : Val → Val} → Hole o C → {w w' : Val} → C w ≡ C w' → w ≡ w'
  around-inj {o} hC {w} {w'} e =
    cong fst (just-inj _ _ (sym (hC .filled w) ∙ cong (focusAt o) e ∙ hC .filled w'))

-- `Copy` の型には、表す機械の値が違う、もう一つの値がある。
other : ∀ {a v w} {h : Heap Val} → Copy a → R a v w h →
  Σ[ v' ∈ ⟦ a ⟧ ] Σ[ w' ∈ Val ] R a v' w' ∅ × (¬ (w ≡ w'))
other {v = n} _ (u64 _) with discreteℕ (toℕ n) 0
... | yes e = fromℕ 1 , int (fromℕ 1) , u64 ε , λ p → znots (sym e ∙ cong (λ u → toℕ (unint u)) p)
... | no ne = fromℕ 0 , int (fromℕ 0) , u64 ε , λ p → ne (cong (λ u → toℕ (unint u)) p)
other {a = prod a b} {v = x , y} {w = pair w₁ w₂} (c₁ , c₂) (prod (sep _ r₁ r₂)) =
  let (x' , w₁' , r₁' , ne) = other c₁ r₁
  in (x' , y) , pair w₁' w₂ ,
     prod (sep (disjoint-empty-left ∅) r₁' (subst (R b y w₂) (unemp (R-copy c₂ r₂)) r₂)) ,
     λ p → ne (cong unpair₁ p)
other {a = sum a b} (c , _) (inl r) =
  let (x' , w' , r' , ne) = other c r in inl x' , inl w' , inl r' , λ p → ne (cong uninj p)
other {a = sum a b} (_ , c) (inr r) =
  let (y' , w' , r' , ne) = other c r in inr y' , inr w' , inr r' , λ p → ne (cong uninj p)

-- 指す先の型が領域を持たなければ、場所の表現を満たす断片の占める番地は、最後の中身に依らない。
points-apart : ∀ {a} → Copy a → (l : Place) (C : Around l) {q q' : ⟦ a ⟧} {p p' z : Heap Val} →
  Points l C a q p → Points l C a q' p' → Disjoint p z → Disjoint p' z
points-apart c (pa , o) (C , hC) {z = z} (w , sep d pts r) (w' , sep d' pts r') dz =
  disjoint-union-left
    (disjoint-single-left {h = z} {a = pa} {w = C w'}
      (disjoint-single-left-inv {a = pa} {w = C w} {h = z}
        (disjoint-union-left-inv {h₁ = single pa (C w)} dz .fst)))
    (subst (λ u → Disjoint u z) (sym (unemp (R-copy c r'))) (disjoint-empty-left z))

-- ライフタイムの終わりに返す断片も、同じである。
owed-apart : ∀ {σ} → CopyRefs σ → (x : gives σ) (g : Where σ x) (ℓ : Life) (q q' : owes σ x ℓ)
  {p p' z : Heap Val} → Owed σ x g ℓ q p → Owed σ x g ℓ q' p' → Disjoint p z → Disjoint p' z
owed-apart {val _} _ x g ℓ q q' {z = z} ε ε _ = disjoint-empty-left z
owed-apart {ref short a} c x (l , C) short q q' o o' dz = points-apart c l C o o' dz
owed-apart {ref long a} c x (l , C) long q q' o o' dz = points-apart c l C o o' dz
owed-apart {ref short a} c x (l , C) long q q' {z = z} ε ε _ = disjoint-empty-left z
owed-apart {ref long a} c x (l , C) short q q' {z = z} ε ε _ = disjoint-empty-left z
owed-apart {σ ⊗ τ} (c , c') (x , y) (g , g') ℓ (q₁ , q₂) (q₁' , q₂') (sep d o₁ o₂) (sep d' o₁' o₂') dz =
  let (d₁ , d₂) = disjoint-union-left-inv dz
  in disjoint-union-left (owed-apart {σ} c x g ℓ q₁ q₁' o₁ o₁' d₁) (owed-apart {τ} c' y g' ℓ q₂ q₂' o₂ o₂' d₂)
owed-apart {σ ⊕ τ} (c , _) (inl x) g ℓ q q' o o' dz = owed-apart {σ} c x g ℓ q q' o o' dz
owed-apart {σ ⊕ τ} (_ , c) (inr y) g ℓ q q' o o' dz = owed-apart {τ} c y g ℓ q q' o o' dz
owed-apart {box σ} c x g ℓ q q' o o' dz = owed-apart {σ} c x g ℓ q q' o o' dz

-- 指す先の型が領域を持たず、場所の表現を満たす断片が一つあれば、
-- 場所の表現を満たす断片のすべてに、同じ中身で入っている番地は、ない。
points-no-common : ∀ {a} → Copy a → (l : Place) (C : Around l) {q₀ : ⟦ a ⟧} {p₀ : Heap Val} →
  Points l C a q₀ p₀ → NoCommon (λ q → Points l C a q)
points-no-common c (pa , o) (C , hC) {q₀ = q₀} (w₀ , sep d pts r₀) ad w f =
  let (v' , w' , r' , ne) = other c r₀
      e₀ = keep-left (f q₀ _ (w₀ , sep d pts r₀)) (λ i → unemp (R-copy c r₀) i ad)
      e₁ = keep-left (f v' _ (w' , sep (disjoint-empty-right (single pa (C w'))) pts r')) refl
      dec = discreteℕ pa ad
  in ne (around-inj hC (single-at dec e₀ ∙ sym (single-at dec e₁)))

-- 参照の指す先の型が領域を持たず (`CopyRefs τ`)、`short` の終わりに返す述語を満たす断片が、
-- どれかの値について一つあれば、返す断片のすべてに、同じ中身で入っている番地は、ない。
owed-no-common : ∀ {τ} → CopyRefs τ → (y : gives τ) (g' : Where τ y) (q₀ : owes τ y short)
  {p₀ : Heap Val} → Owed τ y g' short q₀ p₀ → NoCommon (λ q → Owed τ y g' short q)
owed-no-common {val _} _ y g' q₀ ε ad w f = ¬nothing≡just (f tt ∅ ε)
owed-no-common {ref short a} c y (l , C) q₀ o ad w f = points-no-common c l C o ad w f
owed-no-common {ref long a} c y (l , C) q₀ ε ad w f = ¬nothing≡just (f tt ∅ ε)
owed-no-common {σ ⊗ τ} (c , c') (x , y) (g , g') (q₁ , q₂) (sep {h₁ = p₁} {h₂ = p₂} d o₁ o₂) ad w f =
  go (p₂ ad) refl
  where
  go : (m : Maybe Val) → p₂ ad ≡ m → ⊥
  go nothing e₂ = owed-no-common {σ} c x g q₁ o₁ ad w λ q p o →
    keep-left (f (q , q₂) (p ∪ p₂) (sep (owed-apart {σ} c x g short q₁ q o₁ o d) o o₂)) e₂
  go (just v) e₂ = owed-no-common {τ} c' y g' q₂ o₂ ad w λ q p o →
    subst (λ m → orElse m (p ad) ≡ just w) (left-nothing (d ad) e₂)
      (f (q₁ , q) (p₁ ∪ p)
        (sep (disjoint-sym (owed-apart {τ} c' y g' short q₂ q o₂ o (disjoint-sym d))) o₁ o))
owed-no-common {σ ⊕ τ} (c , _) (inl x) g q₀ o ad w f = owed-no-common {σ} c x g q₀ o ad w f
owed-no-common {σ ⊕ τ} (_ , c) (inr y) g q₀ o ad w f = owed-no-common {τ} c y g q₀ o ad w f
owed-no-common {box σ} c x g q₀ o ad w f = owed-no-common {σ} c x g q₀ o ad w f

-- 予想 3 の証明。`OneOrder.one-apart-no-common` に、表現の述語を代入する。
-- 渡せる断片と、二段目に渡す断片は、結果の表現の断片の中から、`rep-room` で取る。
split-rest : SplitRest
split-rest {σ} {τ} cσ cτ x g y g' k w' a h rep dah seq =
  let (p₀ , r₀ , P₀ , R₀ , dpr , sp , sr) = rep-room τ y g' rep
      q₀ = unchanged τ y short
      j₀ = unchanged τ y long
  in one-apart-no-common
       (λ q → Owed τ y g' short q) (λ q → Owed σ x g short (k short q))
       (λ q' → Owed τ y g' long q') (λ q' → Owed σ x g long (k long q'))
       h q₀ p₀ j₀ r₀ P₀
       (owed-no-common {τ} cτ y g' q₀ P₀)
       (λ q p o → disjoint-sym (owed-apart {τ} cτ y g' short q₀ q P₀ o (disjoint-subset sp dah)) ,
                  owed-apart {τ} cτ y g' short q₀ q P₀ o dpr)
       R₀ (disjoint-sym (disjoint-subset sr dah))
       (owed-exact {σ} cσ x g long (k long j₀))
       seq

-- 順の仕様は、後方関数の組が分かれた形をしていれば、別々の仕様を導く。
after-any-copy : ∀ {σ τ} → CopyRefs σ → CopyRefs τ → (x : gives σ) (g : Where σ x) (y : gives τ)
  (k : Apart σ τ x y) (w' : Val) →
  After σ τ x g (y , λ q → k short q , k long) w' ⊢ AfterAny σ τ x g (y , k) w'
after-any-copy {σ} {τ} cσ cτ x g y k w' (after {g' = g'} (sep d rep seq)) =
  after (sep d rep (split-rest {σ} {τ} cσ cτ x g y g' k w' _ _ rep d seq))

-- 予想 4 の証明。`runs` の事後条件を、予想 3 で書き換える。
split-either-copy : SplitEitherCopy
split-either-copy {σ} {τ} cσ cτ f x k e g w =
  triple-conseq (λ r → r) (runs f x g w) λ w' m →
    after-any-copy {σ} {τ} cσ cτ x g (⟦ f ⟧ᶠ x .fst) k w'
      (subst (λ b → After σ τ x g b w' _) (λ i → ⟦ f ⟧ᶠ x .fst , λ q → e q i) m)

-- 例。`long` の参照を `short` として借り直し、すぐに使い終える関数 `ended` に、`split-either-copy` を当てる。
-- `ended` は、`lend` の外で `shorten` を使い、ここでは、結果の型が `short` の参照である。
-- `TwoLifetimes.plain-runs` の条件も、`LifetimeOrder.long-only-either` の条件も、満たさない関数である。
-- ただし、`either` の仕様は、`TwoLifetimes.ended-any` が、直接に示しているものと同じである。
module Example (x z : ⟦ u64 ⟧) (g : Where (ref long u64 ⊗ ref short u64) (x , z)) (w : Val) where
  either : CountedTriple 0 (Rep (ref long u64 ⊗ ref short u64) (x , z) g w)
    (exec (ended {a = u64} {σ = ref short u64}) w)
    (AfterAny (ref long u64 ⊗ ref short u64) (ref short u64) (x , z) g
      (z , λ ℓ q → keep long ℓ x , q))
  either = split-either-copy {σ = ref long u64 ⊗ ref short u64} {τ = ref short u64} (tt , tt) tt
    (ended {a = u64} {σ = ref short u64}) (x , z) (λ ℓ q → keep long ℓ x , q) (λ _ → refl) g w

  -- `ended` のあとに、何もしない部品をつないだ関数。`TwoLifetimes.ended-any` は、この関数についての文ではない。
  -- ただし、この仕様も、`plain-runs` を `prim end ⨾ prim idf` に当てて、`ended-exec` に沿って書き換えれば、
  -- `split-either-copy` を使わずに出る (この導出は、使い捨てのファイルで検査した。リポジトリには入れていない)。
  -- `split-either-copy` でなければ出ない仕様の例は、作れていない。
  either-then : CountedTriple 0 (Rep (ref long u64 ⊗ ref short u64) (x , z) g w)
    (exec (ended {a = u64} {σ = ref short u64} ⨾ prim idf) w)
    (AfterAny (ref long u64 ⊗ ref short u64) (ref short u64) (x , z) g
      (z , λ ℓ q → keep long ℓ x , q))
  either-then = split-either-copy {σ = ref long u64 ⊗ ref short u64} {τ = ref short u64} (tt , tt) tt
    (ended {a = u64} {σ = ref short u64} ⨾ prim idf) (x , z) (λ ℓ q → keep long ℓ x , q) (λ _ → refl) g w

-- 例。番地 0 の領域の全体を指す `short` の参照が、`short` の終わりに値 `q` を返すときの断片は、
-- 番地 0 の領域一つである。`owed-exact` を当てると、述語を満たす断片は、これだけである。
module ExampleExact (x q : ⟦ u64 ⟧) where
  g₀ : Where (ref short u64) x
  g₀ = (0 , []) , (λ w → w) , hole-root

  cell : Heap Val
  cell = single 0 (int q) ∪ ∅

  holds : Owed (ref short u64) x g₀ short q cell
  holds = int q , sep (disjoint-empty-right _) pts (u64 ε)

  only : {h : Heap Val} → Owed (ref short u64) x g₀ short q h → h ≡ cell
  only o = owed-exact {σ = ref short u64} tt x g₀ short q o holds

-- 例。`short` の参照を受け取って、そのまま返したあとの残りに、`split-rest` を当てる。
-- 残りは、空の断片である。結果の表現の断片は、番地 0 の領域で、一段目に渡せる断片は、ある。
-- 残りが空なので、残りと交わらないという仮定と、`long` の側の仮定は、空の断片で成り立つ。
module ExampleRest (x : ⟦ u64 ⟧) where
  open ExampleExact x x using (g₀; cell; holds)

  seq : ShortFirst (ref short u64) (ref short u64) x g₀ x g₀ (λ q → q , λ q' → q') ∅
  seq q {h'} d o =
    subst (Owed (ref short u64) x g₀ short q ∗
        (all λ q' → Owed (ref short u64) x g₀ long q' −∗ Owed (ref short u64) x g₀ long q'))
      (union-empty h') (sep (disjoint-empty-right h') o (λ _ _ e → e))

  apart : Either (ref short u64) (ref short u64) x g₀ x g₀ (λ ℓ q → q) ∅
  apart = split-rest {σ = ref short u64} {τ = ref short u64} tt tt x g₀ x g₀ (λ ℓ q → q)
    (place (0 , [])) cell ∅ (ref holds) (disjoint-empty-right cell) seq
