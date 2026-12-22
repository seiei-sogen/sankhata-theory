-- 依存する対の借用
--
-- 依存する対 `A ▸ B` の成分を貸し、書き換わった成分が返ってきたときに、
-- 命令なしで対の表現に戻せるかを調べる。
-- 貸す形は、対象言語の対についての補題 (`Borrow` の `lend-fst` と `lend-snd`) と同じにする。
--
-- 第二成分と、対の全体は、いつでも貸せる (`lend-snd`、`lend-whole`)。
-- 第一成分は、第二成分の型 `B x` を決める添字である。添字を貸すあいだ、第二成分は動かない。
-- だから、新しい添字 `x'` を返せるのは、残った第二成分が `B x'` の値も表すときに限る
-- (`lend-fst`、`lendable-keeps`)。
-- 借り手が添字を読むだけなら、いつでも貸せる (`lend-fst-read`)。
--
-- 借り手がどの新しい添字を返してもよいのは、`B` が添字に依存しないとき、そのときに限る
-- (`lendable→constant`、`constant→lendable`)。
-- `lendable→constant` は、`A` と `B x` の表現についての条件を使う。
-- 対象言語の型は、どれもその条件を満たす。
-- 札で決まる値 `MaybeBoxed` と、長さを隣に持つ配列では、そのような借用はできない
-- (`MaybeBoxed-not-lendable`、`Array-not-lendable`)。
--
-- 残った第二成分がどの添字の値も表すなら、純粋な値の上に、三つの法則を満たすレンズもある
-- (`keep→lens`)。
-- 逆は成り立たない。`MaybeBoxed` の添字は貸せないが、そのレンズはある (`MaybeBoxed-lens`)。
--
-- ここで貸せるというのは、返したあとの第二成分の純粋な値が、貸す前の純粋な値だけで決まることも含む。
-- 残った第二成分が `B x'` の何かの値を表しさえすればよいとすると、
-- `B` が添字に依存していても貸せることがある (`Padded-rereads`、`Padded-not-constant`)。
-- `B x` が対象言語の型なら、この弱い条件からでも、型 `B x` は添字によらず同じになる
-- (`types-constant`)。
--
-- 述べるのはヒープ述語の含意なので、割り当て器によらない。
-- 証明で表現の置き場所を選ぶときにだけ、割り当て器 `bump` を使う。
module SankhataTheory.DependentBorrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun; secEq; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬just≡nothing)
open import Cubical.Data.Nat using (suc; _+_; znots)
open import Cubical.Data.Nat.Order using (≤-refl; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator using (Allocator; bump)
open import SankhataTheory.Triple bump using (triple-conseq)
open import SankhataTheory.Coherence bump using (R-exists)
open import SankhataTheory.Dependent
open import SankhataTheory.IndexLens

open Allocator bump using (start-valid; taken-valid)

private variable
  X : Type
  A : Sem
  τ : Ty
  p n : Addr
  w w₁ w₂ : Val
  h h₁ h₂ H : Heap Val
  P Q : HProp Val
  C : Val → Val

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

-- 添字を読むだけの借用。もとと同じ純粋な値を返すなら、どの型の族でも対に戻せる。
lend-fst-read : {B : A .Pure → Sem} (C : Val → Val) (w₁ w₂ : Val) → ∀ {x y} →
  p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
    At p (λ w → C (pair w w₂)) A x ∗
      (At p (λ w → C (pair w w₂)) A x −∗ At p C (A ▸ B) (x , y))
lend-fst-read {A = A} {B = B} C w₁ w₂ r =
  sep-mono (λ z → z) (λ k → k _ _ (λ z → z)) (lend-fst {A = A} {B = B} C w₁ w₂ r)

-- 対の全体の借用。借り手は、添字と第二成分をまとめて書き換える。どの型 `A` でも成り立つ。
lend-whole : ∀ {x} → At p C A x ⊢ At p C A x ∗ all λ x' → At p C A x' −∗ At p C A x'
lend-whole r = sep-comm (sep (disjoint-empty-left _) (λ _ _ s → s) r)

-- 添字を貸せる。どの新しい添字 `x'` が返ってきても、対に戻せる。
-- 戻した対の第二成分の純粋な値は、貸す前の純粋な値 `y` から `back` で決まる。
record Lendable (A : Sem) (B : A .Pure → Sem) : Type where
  field
    back : ∀ {x} x' → B x .Pure → B x' .Pure
    lend : (C : Val → Val) (w₁ w₂ : Val) → ∀ {p x y} →
      p ↦ C (pair w₁ w₂) ∗ (A .Rep x w₁ ∗ B x .Rep y w₂) ⊢
        At p (λ w → C (pair w w₂)) A x ∗
          all λ x' → At p (λ w → C (pair w w₂)) A x' −∗ At p C (A ▸ B) (x' , back x' y)

open Lendable public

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

-- 添字を貸せるなら、第二成分の機械の値と断片は、どの添字 `x'` についても、そのまま `B x'` の値を表す。
-- 領域全体を占める場所で、添字を `x` から `x'` に書き換えて返したときの対から、第二成分を取り出す。
lendable-keeps : {B : A .Pure → Sem} → Precise A → Represented bump A → (l : Lendable A B) →
  ∀ {x y w h n} x' → Fresh h n → B x .Rep y w h → B x' .Rep (l .back x' y) w h
lendable-keeps {A = A} {B = B} pA rA l {y = y} {w₂} {h₂} x' hn r₂ =
  let (w₁ , h₁ , p , r₁ , d₁₂ , hn₁) = place bump rA _ hn
      free = hn₁ p ≤-refl
      (free₁ , free₂) = orElse≡nothing (h₁ p) (h₂ p) free
      c = single p (pair w₁ w₂)
      rebuild = cancel (at-precise pA) (w₁ , sep (disjoint-single-left free₁) pts r₁)
        (disjoint-union-left (disjoint-single-left free₂) d₁₂)
        (l .lend (λ w → w) w₁ w₂ {y = y} (sep (disjoint-single-left free) pts (sep d₁₂ r₁ r₂)))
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
         (rebuild x' (disjoint-sym d) focus)) e

-- どの表現の断片も、有限個のアドレスしか使わない。
Finite : Sem → Type
Finite A = ∀ {x w h} → A .Rep x w h → Σ[ n ∈ Addr ] Fresh h n

-- 対象言語の型は、どれも `Finite` である。
R-finite : Finite ⌜ τ ⌝
R-finite (u64 ε) = 0 , fresh-empty 0
R-finite (prod (sep _ r₁ r₂)) =
  let (n₁ , f₁) = R-finite r₁
      (n₂ , f₂) = R-finite r₂
  in n₁ + n₂ , fresh-union (fresh-mono f₁ ≤SumLeft) (fresh-mono f₂ ≤SumRight)
R-finite (inl r) = R-finite r
R-finite (inr r) = R-finite r
R-finite (own {w = w} {p = p} (sep _ pts r)) =
  let (n , f) = R-finite r in
  suc p + n ,
  fresh-union (fresh-mono (fresh-single {a = p} {w = w} ≤-refl) ≤SumLeft) (fresh-mono f ≤SumRight)

-- 残った第二成分が、どの添字 `x'` についても `B x'` の値を表し、
-- その純粋な値が、もとの純粋な値から `back` で決まるとする。
module _ {B : X → Sem} (fB : ∀ x → Functional (B x)) (rB : ∀ x → Represented bump (B x))
  (back : ∀ {x} x' → B x .Pure → B x' .Pure)
  (keep : ∀ {x y w h} x' → B x .Rep y w h → B x' .Rep (back x' y) w h) where

  -- 添字を変えなければ、純粋な値は変わらない。
  back-same : ∀ {x} (y : B x .Pure) → back x y ≡ y
  back-same y = let (_ , _ , _ , r , _) = place bump (rB _) y start-valid in fB _ (keep _ r) r

  -- 続けて二度変えると、あとの添字だけが残る。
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
lendable→constant pA rA fB rB finite l =
  keep→constant fB rB (l .back) λ x' r → lendable-keeps pA rA l x' (finite _ r .snd) r

-- 貸せない例

-- 機械の値も断片もそのままで、どの添字 `x'` についても `B x'` の何かの値を表す。
-- 断片は、有限個のアドレスしか使わないものに限る。
Rereads : (X → Sem) → Type
Rereads B = ∀ x x' {y w h n} → Fresh h n → B x .Rep y w h → ex (λ y' → B x' .Rep y' w) h

lendable→rereads : {B : A .Pure → Sem} → Precise A → Represented bump A → Lendable A B → Rereads B
lendable→rereads pA rA l _ x' hn r = _ , lendable-keeps pA rA l x' hn r

-- 札を `inr` から `inl` に書き換えると、残った機械整数は、領域を所有する値にならない。
MaybeBoxed-not-rereads : ¬ Rereads MaybeBoxed
MaybeBoxed-not-rereads H
  with H (inr (fromℕ 0)) (inl (fromℕ 0)) {y = fromℕ 0} (fresh-empty 0) (u64 ε)
... | _ , ()

MaybeBoxed-not-lendable : ¬ Lendable ⌜ sum u64 u64 ⌝ MaybeBoxed
MaybeBoxed-not-lendable l =
  MaybeBoxed-not-rereads (lendable→rereads R-precise (⌜⌝-represented bump _) l)

-- `MaybeBoxed` の純粋な値の型は、札によらず同じである。だから、純粋な値の上のレンズはある。
MaybeBoxed-lens : IndexLens (λ x → MaybeBoxed x .Pure)
MaybeBoxed-lens = factors→lens
  ((λ _ → Word64) , λ { (inl _) → idEquiv Word64 ; (inr _) → idEquiv Word64 })

-- 長さを `0` から `1` に書き換えると、残った空の配列は、長さ `1` の配列にならない。
Vec-not-rereads : ¬ Rereads (λ n → Vec A (toℕ n))
Vec-not-rereads H with H (fromℕ 0) (fromℕ 1) {y = fromℕ 0} (fresh-empty 0) (u64 ε)
... | _ , ()

Array-not-lendable : ¬ Lendable ⌜ u64 ⌝ (λ n → Vec A (toℕ n))
Array-not-lendable l = Vec-not-rereads (lendable→rereads R-precise (⌜⌝-represented bump _) l)

-- 何かの値を表すという条件

-- 機械整数で場所を埋めるだけの型。どの機械整数も、ただ一つの純粋な値を表す。
Padding : Sem
Padding .Pure = Unit
Padding .Rep _ w = ex λ n → R u64 n w

-- 札が `inl` なら機械整数の値を忘れ、`inr` なら覚えておく。
Padded : ⟦ sum u64 u64 ⟧ → Sem
Padded (inl _) = Padding
Padded (inr _) = ⌜ u64 ⌝

Padded-precise : ∀ x → Precise (Padded x)
Padded-precise (inl _) (_ , r) (_ , r') s s' = refl , R-precise r r' s s' .snd
Padded-precise (inr _) = R-precise

Padded-represented : ∀ x → Represented bump (Padded x)
Padded-represented (inl _) _ =
  let (m , k , t) = ⌜⌝-represented bump u64 (fromℕ 0) in
  m , k , triple-conseq (λ e → e) t λ _ r → _ , r
Padded-represented (inr _) = ⌜⌝-represented bump u64

Padded-rereads : Rereads Padded
Padded-rereads (inl _) (inl _) _ r = tt , r
Padded-rereads (inl _) (inr _) _ r = r
Padded-rereads (inr _) (inl _) _ r = tt , _ , r
Padded-rereads (inr _) (inr _) _ r = _ , r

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

-- 対象言語の型の族なら、何かの値を表すという条件だけで、型は添字によらず同じになる。
types-constant : {τ : X → Ty} → Rereads (λ x → ⌜ τ x ⌝) → ∀ x x' → τ x ≡ τ x'
types-constant {τ = τ} H x x' = overlap→≡ (τ x) (τ x') λ v →
  let (_ , h , _ , r , _ , hn) = R-exists (τ x) v (fresh-empty 0)
      (_ , r') = H x x' (fresh-union-inv {h₁ = h} hn .fst) r
  in both r r' (subset-refl h) (subset-refl h)
