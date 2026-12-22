-- 依存する対の借用
--
-- 依存する対 `A ▸ B` の成分を貸し、書き換わった成分が返ってきたときに、
-- 命令なしで対の表現に戻せるかを調べる。
-- 貸す形は、対象言語の対についての補題 (`Borrow` の `lend-fst` と `lend-snd`) と同じにする。
--
-- 第二成分は、いつでも貸せる (`lend-snd`)。
-- 第一成分は、第二成分の型 `B x` を決める添字である。添字を貸すあいだ、第二成分は動かない。
-- 借り手が添字を読むだけなら、いつでも貸せる (`lend-fst-read`)。
--
-- 添字を一度書き換えたあとで対に戻せるのは、残った第二成分が新しい型の値も表すとき、
-- そのときに限る (`keeps-returns`、`returns-keeps`)。
-- `returns-keeps` は、`A` が `Precise` かつ `Represented bump` で、もとの型 `B x` が `Finite` であることを使う。
--
-- どの新しい添字が返ってきても対に戻せるのは、`B` が添字に依存しないとき、そのときに限る
-- (`constant→lendable`、`lendable→constant`)。
-- `lendable→constant` は、`A` が `Precise` かつ `Represented bump` で、
-- どの `B x` も `Functional` かつ `Represented bump` かつ `Finite` であることを使う。
--
-- ここで貸せるというのは、戻した対の第二成分の純粋な値が、貸す前の純粋な値と新しい添字だけで
-- 決まることも含む (`back`)。
-- 何かの値を表していればよいとする弱い意味 (`WeaklyLendable`) でなら、`B` が添字に依存していても
-- 貸せることがある (`Padded-weakly-lendable`、`Padded-not-constant`)。
-- タグで決まる値 `MaybeBoxed` と、長さを隣に持つ配列では、弱い意味でも添字を貸せない
-- (`MaybeBoxed-not-lendable`、`Array-not-lendable`)。
-- その `MaybeBoxed` にも、純粋な値の上には、三つの法則を満たす添字へのレンズがある (`MaybeBoxed-lens`)。
-- 添字の型も `B x` も対象言語の型なら、弱い意味で貸せるだけで、型 `B x` は添字によらず同じになる
-- (`types-lendable`)。
--
-- 機械の上では、割り当て器が何でも、次の二つが成り立つ。
-- 型の付いた手続きに添字を貸し、残った第二成分が新しい型の値も表すなら、
-- 貸し借りのための命令も確保もなしに、対に戻る (`rewrite-index`)。
-- 対の全体は、添字の違う対とその場で取り替えられる (`swap-at`)。
module SankhataTheory.DependentBorrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun; secEq; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; [])
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬just≡nothing)
open import Cubical.Data.Nat using (znots)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage; nil; HasCmd; lit; exchange; onSum)
open import SankhataTheory.Pure
open import SankhataTheory.Cells using (costCmd)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Placement using (R-bounded)
open import SankhataTheory.Allocator using (Allocator; bump)
open import SankhataTheory.Coherence bump using (R-exists)
open import SankhataTheory.Dependent
open import SankhataTheory.IndexLens

open Allocator bump using (start-valid; taken-valid)

private variable
  X : Type
  A : Sem
  Δ : List Ty
  u : Usage
  a σ τ : Ty
  c : Cmd
  p : Addr
  o : Offset
  w w₁ w₂ : Val
  h h₁ h₂ H : Heap Val
  P Q : HProp Val

-- 場所にある値が、`A` の純粋な値 `x` を表す。`Borrow` の `At` を、意味としての型に広げたものである。
At : Addr → (Val → Val) → (A : Sem) → A .Pure → HProp Val
At p C A x = ex λ w → p ↦ C w ∗ A .Rep x w

-- 第二成分の借用。添字 `x` は変わらないので、`B x` のどの新しい値 `y'` が返ってきても、対に戻せる。
lend-snd : {B : A .Pure → Sem} (C : Val → Val) (w₁ w₂ : Val) → ∀ {x y} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
    At p (λ w → C (pair w₁ w)) (B x) y ∗
      all λ y' → At p (λ w → C (pair w₁ w)) (B x) y' −∗ At p C (A ▸ B) (x , y')
lend-snd C w₁ w₂ r = sep-mono (λ s → w₂ , s)
  (λ r₁ y' d (w , s) → pair w₁ w , sep-mono (λ z → z) pair (sep-left-comm (sep d r₁ s)))
  (sep-assoc⁻ (sep-mono (λ z → z) sep-comm r))

-- 添字の借用。第二成分の機械の値 `w₂` と断片は、もとの場所に残る。
-- それが `B x'` の値 `y'` も表すなら、新しい添字 `x'` を返して、対 `(x' , y')` に戻せる。
lend-fst : {B : A .Pure → Sem} (C : Val → Val) (w₁ w₂ : Val) → ∀ {x y} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
    At p (λ w → C (pair w w₂)) A x ∗
      all λ x' → all λ y' → all λ (_ : B x .Rep y w₂ ⊢ B x' .Rep y' w₂) →
        At p (λ w → C (pair w w₂)) A x' −∗ At p C (A ▸ B) (x' , y')
lend-fst C w₁ w₂ r = sep-mono (λ s → w₁ , s)
  (λ r₂ x' y' k d (w , s) → pair w w₂ ,
    sep-mono (λ z → z) (λ z → pair (sep-comm (sep-mono k (λ z → z) z)))
      (sep-left-comm (sep d r₂ s)))
  (sep-assoc⁻ r)

-- 添字の一度の書き換え

-- 添字を貸し、`x` から `x'` に書き換わって返ってくると、対 `(x , y)` のあった場所は、
-- 対 `(x' , y')` の表現に戻る。第二成分の機械の値 `w₂` は、もとの場所に残る。
-- 第二成分の新しい純粋な値 `y'` を問わない場合は、`B x` の代わりに `Some (B x)` をとる。
Returns : (A : Sem) (B : A .Pure → Sem) → (A ▸ B) .Pure → (A ▸ B) .Pure → Val → Type
Returns A B (x , y) (x' , y') w₂ = (C : Val → Val) (w₁ : Val) → ∀ {p} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
    At p (λ w → C (pair w w₂)) A x ∗
      (At p (λ w → C (pair w w₂)) A x' −∗ At p C (A ▸ B) (x' , y'))

-- 残った第二成分が `B x'` の値 `y'` も表すなら、対 `(x' , y')` に戻る。
keeps-returns : {B : A .Pure → Sem} → ∀ {x x' y y' w} →
  (B x .Rep y w ⊢ B x' .Rep y' w) → Returns A B (x , y) (x' , y') w
keeps-returns {B = B} k C w₁ r = sep-mono (λ z → z) (λ g → g _ _ k) (lend-fst {B = B} C w₁ _ r)

-- 添字を読むだけの借用。もとと同じ純粋な値を返すなら、どの型の族でも、もとの対に戻る。
lend-fst-read : {B : A .Pure → Sem} → ∀ {v w} → Returns A B v v w
lend-fst-read {A = A} {B = B} = keeps-returns {A = A} {B = B} λ r → r

private
  union-cancel : Disjoint h h₁ → Disjoint h h₂ → h ∪ h₁ ≡ h ∪ h₂ → h₁ ≡ h₂
  union-cancel {h = h} d₁ d₂ e = funExt λ a → go (h a) (d₁ a) (d₂ a) λ i → e i a
    where
    go : ∀ o {x y : Maybe Val} → (o ≡ nothing) ⊎ (x ≡ nothing) → (o ≡ nothing) ⊎ (y ≡ nothing) →
      orElse o x ≡ orElse o y → x ≡ y
    go nothing _ _ e = e
    go (just _) (inr e₁) (inr e₂) _ = e₁ ∙ sym e₂
    go (just _) (inl e₁) _ _ = ⊥.rec (¬just≡nothing e₁)
    go (just _) _ (inl e₂) _ = ⊥.rec (¬just≡nothing e₂)

  -- `P` を満たす部分が一つしかなければ、それを取り除いた残りの断片も一つに決まる。
  cancel : (∀ {h₁ h₂ H} → P h₁ → P h₂ → h₁ ⊆ H → h₂ ⊆ H → h₁ ≡ h₂) →
    P h₁ → Disjoint h₁ h₂ → (P ∗ Q) H → H ≡ h₁ ∪ h₂ → Q h₂
  cancel {h₁ = h₁} {h₂ = h₂} {Q = Q} one r d (sep {h₁ = k₁} {h₂ = k₂} d' r' q) e =
    let e₁ = one r' r (subst (k₁ ⊆_) e (subset-union-left k₁ k₂)) (subset-union-left h₁ h₂) in
    subst Q (union-cancel (subst (λ k → Disjoint k k₂) e₁ d') d (cong (_∪ k₂) (sym e₁) ∙ e)) q

  -- 対の第一成分の場所の表現は、ヒープの中に一つしかない。
  at-precise : Precise A → ∀ {x x' h₁ h₂ H} → At p (λ w → pair w w₂) A x h₁ →
    At p (λ w → pair w w₂) A x' h₂ → h₁ ⊆ H → h₂ ⊆ H → h₁ ≡ h₂
  at-precise {A = A} {p = p} {w₂ = w₂} pA {x' = x'} (w , sep d pts r) (w' , sep d' pts r') s s' =
    let (s₁ , s₂) = union-subset-inv d s
        (s₁' , s₂') = union-subset-inv d' s'
        e = cong (λ { (pair u _) → u ; u → u }) (just-inj (pair w w₂) (pair w' w₂)
          (sym (single-subset-inv {a = p} s₁) ∙ single-subset-inv s₁'))
    in cong₂ (λ u k → single p (pair u w₂) ∪ k) e
         (pA r (subst (λ u → A .Rep x' u _) (sym e) r') s₂ s₂' .snd)

  -- 対の場所の表現を、第一成分の場所の表現と、第二成分の表現に分ける。
  open-pair : {B : A .Pure → Sem} → ∀ {x y} → h p ≡ just (pair w₁ w₂) →
    At p (λ w → w) (A ▸ B) (x , y) h → (At p (λ w → pair w w₂) A x ∗ B x .Rep y w₂) h
  open-pair {A = A} {p = p} {B = B} {x} {y} e
      (_ , sep {h₂ = k} d pts (pair {w₁ = u₁} {w₂ = u₂} r)) =
    subst (λ u → (At p (λ w → pair w u) A x ∗ B x .Rep y u) _)
      (cong (λ { (pair _ u) → u ; u → u }) (just-inj _ _
        (sym (subset-union-left (single p (pair u₁ u₂)) k p _ (single-same p (pair u₁ u₂))) ∙ e)))
      (sep-mono (λ s → u₁ , s) (λ s → s) (sep-assoc⁻ (sep d pts r)))

-- どの表現の断片も、有限個のアドレスしか使わない。対象言語の型では、`R-bounded` がこれを示す。
Finite : Sem → Type
Finite A = ∀ {x w h} → A .Rep x w h → Σ[ n ∈ Addr ] Fresh h n

-- 逆に、対 `(x' , y')` に戻るなら、残った第二成分は `B x'` の値 `y'` も表す。
-- 領域全体を占める場所で、添字を `x` から `x'` に書き換えて返したときの対から、第二成分を取り出す。
returns-keeps : {B : A .Pure → Sem} → Precise A → Represented bump A → ∀ {x x' y y' w} →
  Finite (B x) → Returns A B (x , y) (x' , y') w → B x .Rep y w ⊢ B x' .Rep y' w
returns-keeps {A = A} {B = B} pA rA {x' = x'} {w = w₂} finite l {h₂} r₂ =
  let (w₁ , h₁ , p , r₁ , d₁₂ , hn₁) = place bump rA _ (finite r₂ .snd)
      free = hn₁ p ≤-refl
      (free₁ , free₂) = orElse≡nothing (h₁ p) (h₂ p) free
      c = single p (pair w₁ w₂)
      rebuild = cancel (at-precise pA) (w₁ , sep (disjoint-single-left free₁) pts r₁)
        (disjoint-union-left (disjoint-single-left free₂) d₁₂)
        (l (λ w → w) w₁ (sep (disjoint-single-left free) pts (sep d₁₂ r₁ r₂)))
        (sym (union-assoc c h₁ h₂))
      (w₁' , h₁' , _ , r₁' , d' , _) = place bump rA x' (taken-valid (pair w₁ w₂) hn₁)
      (d₁ , d₂) = disjoint-union-right-inv {f₁ = c} d'
      free₁' = disjoint-single-left-inv {a = p} {w = pair w₁ w₂} (disjoint-sym d₁)
      focus : At p (λ w → pair w w₂) A x' (single p (pair w₁' w₂) ∪ h₁')
      focus = w₁' , sep (disjoint-single-left free₁') pts r₁'
      d = disjoint-union-left {h₁ = single p (pair w₁' w₂)} (disjoint-single-left free₂)
        (disjoint-union-right-inv {f₁ = h₁} d₂ .snd)
      e = union-comm (disjoint-sym d)
  in cancel (at-precise pA) focus d
       (open-pair {A = A} {B = B} (cong (λ H → H p) e ∙
           cong (λ o → orElse (orElse o (h₁' p)) (h₂ p)) (single-same p (pair w₁' w₂)))
         (rebuild (disjoint-sym d) focus)) e

-- 添字の借用

-- 添字を貸せる。どの新しい添字 `x'` が返ってきても、対に戻せる。
-- 戻した対の第二成分の純粋な値は、二つの添字と、貸す前の純粋な値 `y` から、`back` で決まる。
record Lendable (A : Sem) (B : A .Pure → Sem) : Type where
  field
    back : ∀ {x} x' → B x .Pure → B x' .Pure
    lend : (C : Val → Val) (w₁ w₂ : Val) → ∀ {p x y} →
      p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
        At p (λ w → C (pair w w₂)) A x ∗
          all λ x' → At p (λ w → C (pair w w₂)) A x' −∗ At p C (A ▸ B) (x' , back x' y)

open Lendable public

-- 添字を貸せるなら、どの新しい添字 `x'` についても、一度の書き換えのあとで対に戻る。
lendable→returns : {B : A .Pure → Sem} (l : Lendable A B) → ∀ {x y w} x' →
  Returns A B (x , y) (x' , l .back x' y) w
lendable→returns l x' C w₁ r = sep-mono (λ z → z) (λ g → g x') (l .lend C w₁ _ r)

-- 型の族が添字に依存しない。
-- どの二つの添字でも、純粋な値の型は同値で、対応する純粋な値を、同じ機械の値と断片が表す。
Constant : (X → Sem) → Type
Constant B = ∀ x x' → Σ[ t ∈ B x .Pure ≃ B x' .Pure ] ∀ {y w h} →
  (B x .Rep y w h → B x' .Rep (equivFun t y) w h) ×
    (B x' .Rep (equivFun t y) w h → B x .Rep y w h)

-- 型の族が添字に依存しなければ、添字を貸せる。
constant→lendable : {B : A .Pure → Sem} → Constant B → Lendable A B
constant→lendable c .back x' = equivFun (c _ x' .fst)
constant→lendable {B = B} c .lend C w₁ w₂ r =
  sep-mono (λ z → z) (λ k x' → k x' _ (c _ x' .snd .fst)) (lend-fst {B = B} C w₁ w₂ r)

-- どの `B x` も `Functional` かつ `Represented bump` であるとする。
-- さらに、`B x` の値の表現は、どの添字 `x'` についても `B x'` の値の表現でもあり、
-- その純粋な値が `back` で決まるとする。
module _ {B : X → Sem} (fB : ∀ x → Functional (B x)) (rB : ∀ x → Represented bump (B x))
  (back : ∀ {x} x' → B x .Pure → B x' .Pure)
  (keep : ∀ {x y w h} x' → B x .Rep y w h → B x' .Rep (back x' y) w h) where

  -- 添字を変えなければ、純粋な値は変わらない。
  back-same : ∀ {x} (y : B x .Pure) → back x y ≡ y
  back-same y = let (_ , _ , _ , r , _) = place bump (rB _) y start-valid in fB _ (keep _ r) r

  -- `x'` を経て `x''` に変えても、直接 `x''` に変えても、純粋な値は同じである。
  back-back : ∀ {x} x' x'' (y : B x .Pure) → back x'' (back x' y) ≡ back x'' y
  back-back x' x'' y =
    let (_ , _ , _ , r , _) = place bump (rB _) y start-valid in
    fB _ (keep x'' (keep x' r)) (keep x'' r)

  -- このとき、型の族は添字に依存しない。
  keep→constant : Constant B
  keep→constant x x' =
    isoToEquiv (iso (back x') (back x) (round x) (round x')) ,
    keep x' , λ r → subst (λ y → B x .Rep y _ _) (round x' _) (keep x r)
    where
    round : ∀ {x} x' (y : B x .Pure) → back x (back x' y) ≡ y
    round x' y = back-back x' _ y ∙ back-same y

  -- 純粋な値だけを見ると、三つの法則を満たすレンズになる。
  keep→lens : IndexLens (λ x → B x .Pure)
  keep→lens .put (_ , y) x' = x' , back x' y
  keep→lens .get-put _ _ = refl
  keep→lens .put-get (x , y) = cong (x ,_) (back-same y)
  keep→lens .put-put (_ , y) x' x'' = cong (x'' ,_) (back-back x' x'' y)

-- 添字を貸せるなら、型の族は添字に依存しない。
lendable→constant : {B : A .Pure → Sem} → Precise A → Represented bump A →
  (∀ x → Functional (B x)) → (∀ x → Represented bump (B x)) → (∀ x → Finite (B x)) →
  Lendable A B → Constant B
lendable→constant {B = B} pA rA fB rB finite l = keep→constant fB rB (l .back) λ x' →
  returns-keeps {B = B} pA rA (finite _) (lendable→returns l x')

-- 弱い意味での添字の借用

-- 弱い意味で添字を貸せる。第二成分の純粋な値を忘れた族 `Some (B x)` で、添字を貸せることである。
-- だから、戻した対の第二成分は、`B x'` の何かの値を表していればよい。
WeaklyLendable : (A : Sem) → (A .Pure → Sem) → Type
WeaklyLendable A B = Lendable A λ x → Some (B x)

lendable→weakly : {B : A .Pure → Sem} → Lendable A B → WeaklyLendable A B
lendable→weakly _ .back _ _ = tt
lendable→weakly {A = A} {B = B} l .lend C w₁ w₂ (sep d q (sep d' r (_ , s))) =
  sep-mono (λ z → z) (λ g x' d t → drop (g x' d t)) (l .lend C w₁ w₂ (sep d q (sep d' r s)))
  where
  drop : ∀ {p x y} → At p C (A ▸ B) (x , y) ⊢ At p C (A ▸ λ x → Some (B x)) (x , tt)
  drop (w , t) =
    w , sep-mono (λ z → z) (λ { (pair r) → pair (sep-mono (λ z → z) (λ s → _ , s) r) }) t

private
  -- 弱い意味で貸せるなら、残った第二成分は、そのまま `B x'` の何かの値を表す。
  weakly-keeps : {B : ⟦ σ ⟧ → Sem} → WeaklyLendable ⌜ σ ⌝ B → ∀ {x x' y w} → Finite (B x) →
    B x .Rep y w ⊢ ex λ y' → B x' .Rep y' w
  weakly-keeps {σ = σ} {B = B} l finite r =
    returns-keeps {A = ⌜ σ ⌝} {B = λ x → Some (B x)} R-precise (⌜⌝-represented bump σ)
      (λ (_ , r) → finite r) (lendable→returns l _) (_ , r)

-- タグを `inr` から `inl` に書き換えると、残った機械整数は、領域を所有する値にならない。
MaybeBoxed-not-lendable : ¬ WeaklyLendable ⌜ sum u64 u64 ⌝ MaybeBoxed
MaybeBoxed-not-lendable l
  with weakly-keeps {B = MaybeBoxed} l {x = inr (fromℕ 0)} {x' = inl (fromℕ 0)} {y = fromℕ 0}
    R-bounded (u64 ε)
... | _ , ()

-- `MaybeBoxed` の純粋な値の型は、タグによらず同じである。だから、純粋な値の上のレンズはある。
MaybeBoxed-lens : IndexLens (λ x → MaybeBoxed x .Pure)
MaybeBoxed-lens = fixed→lens Word64 λ { (inl _) → idEquiv Word64 ; (inr _) → idEquiv Word64 }

-- 長さを `0` から `1` に書き換えると、残った空の配列は、長さ `1` の配列にならない。
Array-not-lendable : ¬ WeaklyLendable ⌜ u64 ⌝ (λ n → Vec A (toℕ n))
Array-not-lendable {A = A} l
  with weakly-keeps {B = λ n → Vec A (toℕ n)} l {x = fromℕ 0} {x' = fromℕ 1} {y = tt}
    (λ (_ , r) → R-bounded r) (fromℕ 0 , u64 ε)
... | _ , ()

-- タグが `inl` なら機械整数の値を忘れ、`inr` なら覚えておく。
Padded : ⟦ sum u64 u64 ⟧ → Sem
Padded (inl _) = Padding
Padded (inr _) = ⌜ u64 ⌝

Padded-precise : ∀ x → Precise (Padded x)
Padded-precise (inl _) = Some-precise {A = ⌜ u64 ⌝} R-precise
Padded-precise (inr _) = R-precise

Padded-represented : ∀ x → Represented bump (Padded x)
Padded-represented (inl _) = Some-represented bump (fromℕ 0) (⌜⌝-represented bump u64)
Padded-represented (inr _) = ⌜⌝-represented bump u64

-- どちらのタグでも、残った機械整数は、もう一方のタグの型の何かの値を表す。
Padded-weakly-lendable : WeaklyLendable ⌜ sum u64 u64 ⌝ Padded
Padded-weakly-lendable = constant→lendable λ x x' → idEquiv Unit , move x x' , move x' x
  where
  move : ∀ x x' {w} → Some (Padded x) .Rep tt w ⊢ Some (Padded x') .Rep tt w
  move (inl _) (inl _) r = r
  move (inl _) (inr _) (_ , r) = r
  move (inr _) (inl _) r = tt , r
  move (inr _) (inr _) r = r

-- 純粋な値の型は、`inl` では元が一つしかなく、`inr` では二つ以上あるので、同値でない。
Padded-not-constant : ¬ Constant Padded
Padded-not-constant c =
  let t = c (inl (fromℕ 0)) (inr (fromℕ 0)) .fst in
  znots (cong toℕ (sym (secEq t (fromℕ 0)) ∙ secEq t (fromℕ 1)))

private
  -- 一つのヒープの部分の上で、同じ機械の値が、`σ` の値 `v` と `τ` の何かの値を表す。
  data Overlap (σ τ : Ty) (v : ⟦ σ ⟧) : Type where
    both : ∀ {v'} → R σ v w h₁ → R τ v' w h₂ → h₁ ⊆ H → h₂ ⊆ H → Overlap σ τ v

  point : (τ : Ty) → ⟦ τ ⟧
  point u64 = fromℕ 0
  point (prod a b) = point a , point b
  point (sum a b) = inl (point a)
  point (own a) = point a

  -- `σ` のどの値についても重なりがあれば、二つの型は等しい。
  overlap→≡ : (σ τ : Ty) → ((v : ⟦ σ ⟧) → Overlap σ τ v) → σ ≡ τ
  overlap→≡ u64 τ O with O (fromℕ 0)
  ... | both (u64 _) (u64 _) _ _ = refl
  overlap→≡ (prod a b) τ O with O (point (prod a b))
  ... | both (prod _) (prod {a = a'} {b = b'} _) _ _ =
    cong₂ prod (overlap→≡ a a' λ x → first (O (x , point b)))
      (overlap→≡ b b' λ y → second (O (point a , y)))
    where
    first : ∀ {x y} → Overlap (prod a b) (prod a' b') (x , y) → Overlap a a' x
    first (both (prod (sep d r _)) (prod (sep d' r' _)) s s') =
      both r r' (union-subset-inv d s .fst) (union-subset-inv d' s' .fst)
    second : ∀ {x y} → Overlap (prod a b) (prod a' b') (x , y) → Overlap b b' y
    second (both (prod (sep d _ r)) (prod (sep d' _ r')) s s') =
      both r r' (union-subset-inv d s .snd) (union-subset-inv d' s' .snd)
  overlap→≡ (sum a b) τ O with O (inl (point a))
  ... | both (inl _) (inl {a = a'} {b = b'} _) _ _ =
    cong₂ sum (overlap→≡ a a' λ x → left (O (inl x))) (overlap→≡ b b' λ y → right (O (inr y)))
    where
    left : ∀ {x} → Overlap (sum a b) (sum a' b') (inl x) → Overlap a a' x
    left (both (inl r) (inl r') s s') = both r r' s s'
    right : ∀ {y} → Overlap (sum a b) (sum a' b') (inr y) → Overlap b b' y
    right (both (inr r) (inr r') s s') = both r r' s s'
  overlap→≡ (own a) τ O with O (point a)
  ... | both (own _) (own {a = a'} _) _ _ = cong own (overlap→≡ a a' λ x → inside (O x))
    where
    inside : ∀ {x} → Overlap (own a) (own a') x → Overlap a a' x
    inside (both {v' = v'} (own {w = w} {p = p} (sep d pts r))
        (own {w = w'} (sep {h₂ = k} d' pts r')) s s') =
      let (s₁ , s₂) = union-subset-inv d s
          (s₁' , s₂') = union-subset-inv d' s'
          e = just-inj w w' (sym (single-subset-inv {a = p} s₁) ∙ single-subset-inv s₁')
      in both r (subst (λ w → R a' v' w k) (sym e) r') s₂ s₂'

-- 対象言語の型の族で、どの添字の値の表現も、どの添字についても何かの値の表現であるなら、
-- 型は添字によらず同じである。
types-constant : {τ : X → Ty} → (∀ {x x' v w} → R (τ x) v w ⊢ ex λ v' → R (τ x') v' w) →
  ∀ x x' → τ x ≡ τ x'
types-constant {τ = τ} H x x' = overlap→≡ (τ x) (τ x') λ v →
  let (_ , h , _ , r , _) = R-exists (τ x) v start-valid
      (_ , r') = H r
  in both r r' (subset-refl h) (subset-refl h)

-- 添字の型も対象言語の型なら、弱い意味で貸せるだけで、型は添字によらず同じになる。
types-lendable : {τ : ⟦ σ ⟧ → Ty} → WeaklyLendable ⌜ σ ⌝ (λ x → ⌜ τ x ⌝) → ∀ x x' → τ x ≡ τ x'
types-lendable {τ = τ} l = types-constant (weakly-keeps {B = λ x → ⌜ τ x ⌝} l R-bounded)

-- 機械の上の書き換え

-- タグを変えずに、タグの中身を `0` に書き換え、古い中身を返す手続き。
clearPayload : Cmd
clearPayload = onSum (exchange (lit (fromℕ 0))) (exchange (lit (fromℕ 0)))

clearPayload-typed : HasCmd [] [] (sum u64 u64) clearPayload u64
clearPayload-typed = onSum (exchange (lit nil)) (exchange (lit nil))

-- `clearPayload` を添字に使ったあとの、対の純粋な値。第二成分は変わらない。
cleared : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure → (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure
cleared (inl _ , y) = inl (fromℕ 0) , y
cleared (inr _ , y) = inr (fromℕ 0) , y

-- 機械の計算についての主張。割り当て器 `L` は何でもよい。
module _ (L : Allocator) where

  open import SankhataTheory.Machine word64 L using (module M; runCmd)
  open import SankhataTheory.Triple L
  open import SankhataTheory.Borrow L using (triple-lend; hole-root; hole-part)
  open import SankhataTheory.Adequacy L using (fundamentalCmd)

  -- 型の付いた手続き `c` に、依存する対の添字を貸す。
  -- `c` は、添字を `x` から `act d x γ .fst` に書き換える。残った第二成分が新しい型の値 `y'` も表すなら、
  -- `c` が終わったとき、場所の表現は、新しい添字と `y'` の対に戻っている。
  -- `onFst c` の実行は、定義により、第一成分の場所での `c` の実行である。貸し借りのための命令はない。
  -- 確保の回数は、`c` の確保の回数である。
  rewrite-index : {B : ⟦ a ⟧ → Sem} (d : HasCmd Δ u a c τ) (x : ⟦ a ⟧) (γ : Env Δ) (ρ : List Val) →
    ∀ {y y'} → (∀ {w} → B x .Rep y w ⊢ B (act d x γ .fst) .Rep y' w) →
    (p : Addr) (C : Val → Val) → Hole o C →
    CountedTriple (costCmd 1 0 d x γ) (At p C (⌜ a ⌝ ▸ B) (x , y) ∗ REnv Δ u γ ρ)
      (runCmd (onFst c) (p , o) ρ)
      (λ r → At p C (⌜ a ⌝ ▸ B) (act d x γ .fst , y') ∗ R τ (act d x γ .snd) r)
  rewrite-index {a = a} {B = B} d x γ ρ {y} {y'} k p C hC
      .spec h f s (sep dj (_ , sep dj' z (pair {w₁ = w₁} {w₂ = w₂} r)) hE) =
    triple-conseq (λ q → q)
      (triple-lend {G = λ x' → all λ y' → all λ (_ : B x .Rep y w₂ ⊢ B x' .Rep y' w₂) →
          At p C (⌜ a ⌝ ▸ B) (x' , y')}
        (λ q → sep-mono (λ t → t) (λ g x' d t y' e → g x' y' e d t) (lend-fst {B = B} C w₁ w₂ q))
        (fundamentalCmd d x γ ρ p _ (hole-part C π₁ (λ w → pair w w₂) (λ _ → refl) hC)))
      (λ _ → sep-mono (λ g → g y' k) (λ q → q))
      .spec h f s (sep dj (sep dj' z r) hE)

  -- `MaybeBoxed` はタグに依存する。それでも、タグを変えない `clearPayload` に添字を貸すと、対に戻る。
  -- 確保は一度もしない。
  MaybeBoxed-rewrite : (v : (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) .Pure) (p : Addr) →
    CountedTriple 0 (At p (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) v ∗ emp)
      (runCmd (onFst clearPayload) (p , []) [])
      (λ r → At p (λ w → w) (⌜ sum u64 u64 ⌝ ▸ MaybeBoxed) (cleared v) ∗
        R u64 (act clearPayload-typed (v .fst) tt .snd) r)
  MaybeBoxed-rewrite (inl _ , _) p =
    rewrite-index {B = MaybeBoxed} clearPayload-typed _ tt [] (λ r → r) p (λ w → w) hole-root
  MaybeBoxed-rewrite (inr _ , _) p =
    rewrite-index {B = MaybeBoxed} clearPayload-typed _ tt [] (λ r → r) p (λ w → w) hole-root

  -- 場所にある値を、その場で、ほかの値と取り替える。型は違ってもよい。
  -- 古い値が、もとの純粋な値を表して返る。
  -- `A` と `B` を同じ依存する対にすれば、対の全体を、添字の違う対と取り替える規則になる。
  swap-at : (A B : Sem) (C : Val → Val) → Hole o C → (p : Addr) (w : Val) → ∀ {x y} →
    CountedTriple 0 (At p C A x ∗ B .Rep y w) (M.swap (p , o) w) (λ r → At p C B y ∗ A .Rep x r)
  swap-at A _ C hC p w {x} .spec h f s (sep d (w' , q) r) =
    triple-conseq sep-assoc (triple-frame _ (triple-swap C hC p w' w))
      (λ c q' → let (e , q'') = lift-sep (sep-assoc q') in
        sep-mono (λ z → w , z) (λ r → subst (λ c → A .Rep x c _) (sym e) r)
          (sep-assoc⁻ (sep-mono (λ z → z) sep-comm q''))) .spec h f s (sep d q r)
