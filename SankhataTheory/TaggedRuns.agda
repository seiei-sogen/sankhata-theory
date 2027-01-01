-- 借り直した印を運ぶ実行。結果に借り直した印が残らない関数の実行が、別々の二つの分離含意を残すこと
--
-- 二つのライフタイムを持つ参照の言語 (`TwoLifetimes`) で、予想 `LifetimeOrder.SplitEither` に、
-- 結果の値に借り直した印の付いた参照が残っていないという仮定 (`Reborrowed.CleanResult`) を足した文を示す。
-- 予想そのものの証明 (`LifetimeOrder.split-either`) は、この文と、純粋な側の定理 `Reborrowed.splits-clean` から出る。
--
-- 考え方。`short` の終わりを、二つの段に分ける。
-- もとから `short` の参照が返す段 (`native`) と、`long` を借り直した参照 (印が `true`) が返す段 (`borrowed`) である。
-- `long` の終わり (`late`) と合わせて、段は三つになる。
-- 参照は、ライフタイムと印 (`Reborrowed.Tag`) で決まる、ただ一つの段で、指す先の場所の表現を返す (`OwedS`)。
--
-- 示したこと。
--
-- - `tagged-runs`。引数の中の参照の印が何であっても、関数 `f` の実行は、引数の表現から始めて、
--   メモリエラーを起こさずに停止し、ちょうど `cost f x` 回だけ確保し、結果は `⟦ f ⟧ᶠ x` の前向きの値を表す。
--   残る断片は、`native` の段の分離含意が一つと、`borrowed`、`late` の順に使える二段の分離含意である (`TagW`)。
--   結果の中の参照の印は、`tagᶠ f x` が決める。返る中身は、`⟦ f ⟧ᶠ x` の後方関数の組そのものが決める。
-- - `clean-either`。引数の参照を、どれも借り直したものでないとして始めたとき (`fresh`)、
--   結果の値に借り直した印の付いた参照が残っていなければ (`CleanResult`)、
--   純粋な意味の後方関数の組がライフタイムごとの関数 `k` に分かれる関数の実行は、
--   別々の二つの分離含意の仕様 (`AfterAny`) を、`k` について満たす。確保の回数は、ちょうど `cost f x` である。
--   引数の型にも、結果の型にも、条件はない。
--
-- 証明について。
-- 部品は、どれも、段ごとに別々の、三つの分離含意を残す (`After3`)。
-- 部品は、印を、もとの参照から、そこから作った参照へ、そのまま運ぶ (`tagᵖ`) からである。
-- この部分の証明は、`TwoLifetimes` の部品の適合性の証明を、三つの段に写したものである。
-- `shorten` は、`borrowed` の段で受け取った場所の表現を、`late` の段で、引数の `long` の参照に返す。
-- `borrowed` の段と `late` の段をまたぐのは、`shorten` だけである。`lend` で貸す先の実行には、`TwoLifetimes.runs` を使う。
-- `clean-either` では、結果の側の `borrowed` の段が、何も受け取らないので、
-- 二段の分離含意の一段目を、空の断片を渡して先に使う。引数の側の `borrowed` の段は、何も返さない。
-- 残る `native` の段と `late` の段の分離含意が、`short` と `long` の、別々の二つの分離含意になる。
--
-- 示していないこと。
-- `CleanResult` の仮定のない文は、このモジュールでは、扱っていない (`LifetimeOrder.split-either` が扱う)。
-- 逆向き (実行が `AfterAny` を満たすなら、結果に借り直した印が残らない) も、扱っていない。
open import SankhataTheory.Allocator

module SankhataTheory.TaggedRuns (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax using (Ty; prod; sum; own; word64)
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Borrow L
open import SankhataTheory.Adequacy L
open import SankhataTheory.Reference L using (Points; Reborrows; at-fst; at-snd; at-own)
open import SankhataTheory.FirstClass L using (place; through; variant; pointees)
open import SankhataTheory.TwoLifetimes L
open Internal
open import SankhataTheory.Reborrowed L

open M using (_>>=_)

private variable
  a b : Ty
  ℓ : Life
  σ τ : RTy
  h : Heap Val

-- 段。`short` の終わりを、もとから `short` の参照が返す段 `native` と、
-- `long` を借り直した参照が返す段 `borrowed` に分ける。`late` は、`long` の終わりである。
data Stage : Type where
  native borrowed late : Stage

-- 段が属するライフタイム。
life : Stage → Life
life native = short
life borrowed = short
life late = long

-- ライフタイム `ℓ`、印 `t` の参照が、段 `s` に返すもの。
-- 参照は、ただ一つの段で、場所の表現を返す。ほかの段では、何も返さない。
atS : {A : Type} (ℓ : Life) (t : RefTag ℓ) (s : Stage) → (A → HProp Val) → at ℓ (life s) A → HProp Val
atS short false native P q = P q
atS short false borrowed _ _ = emp
atS short false late _ _ = emp
atS short true native _ _ = emp
atS short true borrowed P q = P q
atS short true late _ _ = emp
atS long tt native _ _ = emp
atS long tt borrowed _ _ = emp
atS long tt late P q = P q

-- 段 `s` に、値 `x` の中の参照が返すもの。`Owed` を、印 `t` で、三つの段に分けたものである。
OwedS : (σ : RTy) (x : gives σ) → Where σ x → Tag σ x → (s : Stage) → owes σ x (life s) → HProp Val
OwedS (val _) _ _ _ _ _ = emp
OwedS (ref ℓ a) _ (l , C) t s q = atS ℓ t s (Points l C a) q
OwedS (σ ⊗ τ) (x , y) (g , g') (t , t') s (q , q') = OwedS σ x g t s q ∗ OwedS τ y g' t' s q'
OwedS (σ ⊕ τ) (inl x) g t s q = OwedS σ x g t s q
OwedS (σ ⊕ τ) (inr y) g t s q = OwedS τ y g t s q
OwedS (box σ) x g t s q = OwedS σ x g t s q

-- 段ごとに別々の、三つの分離含意。`AnyW` の `short` の分離含意を、二つの段に分けたものである。
Any3W : (σ τ : RTy) (x : gives σ) (g : Where σ x) (t : Tag σ x) (y : gives τ) →
  Apart σ τ x y → Tag τ y → Where τ y → HProp Val
Any3W σ τ x g t y k t' g' =
  Gives (OwedS τ y g' t' native) (OwedS σ x g t native) (k short) ∗
  Gives (OwedS τ y g' t' borrowed) (OwedS σ x g t borrowed) (k short) ∗
  Gives (OwedS τ y g' t' late) (OwedS σ x g t late) (k long)

-- 結果 `w'` は `y` を表し、結果の中の参照の印は `t'` である。
-- 残りの断片は、三つの段の、別々の分離含意である。
data After3 (σ τ : RTy) (x : gives σ) (g : Where σ x) (t : Tag σ x)
    (y : gives τ) (k : Apart σ τ x y) (t' : Tag τ y) (w' : Val) : HProp Val where
  after3 : ∀ {g'} → (Rep τ y g' w' ∗ Any3W σ τ x g t y k t' g') h → After3 σ τ x g t y k t' w' h

-- 関数の実行が残す断片。
-- `native` の段の分離含意が一つと、`borrowed`、`late` の順に使える、二段の分離含意である。
-- 返る中身は、後方関数の組 `b` が決める。
TagW : (σ τ : RTy) (x : gives σ) (g : Where σ x) (t : Tag σ x) (y : gives τ) →
  Back σ τ x y → Tag τ y → Where τ y → HProp Val
TagW σ τ x g t y b t' g' =
  Gives (OwedS τ y g' t' native) (OwedS σ x g t native) (λ q → b q .fst) ∗
  Seq (OwedS τ y g' t' borrowed) (OwedS σ x g t borrowed)
    (OwedS τ y g' t' late) (OwedS σ x g t late) b

private
  -- 分離含意の、受け取る断片と返す断片を、含意で言い換える。
  gives-mono : {A E E' : Type} {P P' : A → HProp Val} {Q : E → HProp Val} {Q' : E' → HProp Val}
    {k : A → E} {k' : A → E'} →
    (∀ q → P' q ⊢ P q) → (∀ q → Q (k q) ⊢ Q' (k' q)) → Gives P Q k ⊢ Gives P' Q' k'
  gives-mono f f' t q d o = f' q (t q d (f q o))

  -- 引数の中の参照が、そのまま結果の中にあるとき。`still` の、三つの段の版である。
  still3 : ∀ {x g t y g' t' w'} {k : Apart σ τ x y} →
    (∀ s q → OwedS τ y g' t' s q ⊢ OwedS σ x g t s (k (life s) q)) →
    Rep τ y g' w' ⊢ After3 σ τ x g t y k t' w'
  still3 f r = after3 (sep-mono (λ r → r)
    (λ e → sep-mono {P = emp} {Q = emp ∗ emp} (λ { ε q _ o → f native q o })
      (sep-mono {P = emp} {Q = emp} (λ { ε q _ o → f borrowed q o }) (λ { ε q _ o → f late q o }))
      (emp-sep⁻ (emp-sep⁻ e)))
    (sep-emp⁻ r))

  -- 参照が返す分離含意を、三つの段に分ける。参照の段でない段は、何も運ばない。
  part3 : {A E : Type} (ℓ : Life) (t : RefTag ℓ) {P : A → HProp Val} {Q : E → HProp Val} {k : A → E} →
    Gives P Q k ⊢
    Gives (atS ℓ t native P) (atS ℓ t native Q) (map-at ℓ short k) ∗
    Gives (atS ℓ t borrowed P) (atS ℓ t borrowed Q) (map-at ℓ short k) ∗
    Gives (atS ℓ t late P) (atS ℓ t late Q) (map-at ℓ long k)
  part3 short false u = sep-mono (λ u → u)
    (λ e → sep-mono {P = emp} {Q = emp} (λ { ε _ _ o → o }) (λ { ε _ _ o → o }) (emp-sep⁻ e))
    (sep-emp⁻ u)
  part3 short true u = sep-mono {P = emp} (λ { ε _ _ o → o })
    (λ u → sep-mono {Q = emp} (λ u → u) (λ { ε _ _ o → o }) (sep-emp⁻ u))
    (emp-sep⁻ u)
  part3 long tt u = sep-mono {P = emp} (λ { ε _ _ o → o })
    (λ u → sep-mono {P = emp} (λ { ε _ _ o → o }) (λ u → u) (emp-sep⁻ u))
    (emp-sep⁻ u)

  part₂3 : {A E : Type} (ℓ : Life) (t : RefTag ℓ)
    {P₁ : A → HProp Val} {P₂ : E → HProp Val} {Q : A × E → HProp Val} →
    Gives (λ v → P₁ (v .fst) ∗ P₂ (v .snd)) Q (λ v → v) ⊢
    Gives (λ v → atS ℓ t native P₁ (v .fst) ∗ atS ℓ t native P₂ (v .snd))
      (atS ℓ t native Q) (zip-at ℓ short) ∗
    Gives (λ v → atS ℓ t borrowed P₁ (v .fst) ∗ atS ℓ t borrowed P₂ (v .snd))
      (atS ℓ t borrowed Q) (zip-at ℓ short) ∗
    Gives (λ v → atS ℓ t late P₁ (v .fst) ∗ atS ℓ t late P₂ (v .snd))
      (atS ℓ t late Q) (zip-at ℓ long)
  part₂3 short false u = sep-mono (λ u → u)
    (λ e → sep-mono {P = emp} {Q = emp} (λ { ε _ _ o → emp-sep o }) (λ { ε _ _ o → emp-sep o })
      (emp-sep⁻ e))
    (sep-emp⁻ u)
  part₂3 short true u = sep-mono {P = emp} (λ { ε _ _ o → emp-sep o })
    (λ u → sep-mono {Q = emp} (λ u → u) (λ { ε _ _ o → emp-sep o }) (sep-emp⁻ u))
    (emp-sep⁻ u)
  part₂3 long tt u = sep-mono {P = emp} (λ { ε _ _ o → emp-sep o })
    (λ u → sep-mono {P = emp} (λ { ε _ _ o → emp-sep o }) (λ u → u) (emp-sep⁻ u))
    (emp-sep⁻ u)

  -- 使い終えた参照の持つ断片は、参照の段に返る。
  keepP3 : {A : Type} (ℓ : Life) (t : RefTag ℓ) (P : A → HProp Val) (x : A) →
    P x ⊢ atS ℓ t native P (keep ℓ short x) ∗ atS ℓ t borrowed P (keep ℓ short x) ∗
      atS ℓ t late P (keep ℓ long x)
  keepP3 short false P x p = sep-mono (λ p → p) emp-sep⁻ (sep-emp⁻ p)
  keepP3 short true P x p = emp-sep⁻ (sep-emp⁻ p)
  keepP3 long tt P x p = emp-sep⁻ (emp-sep⁻ p)

  -- 場所を借りて場所を返す計算の仕様から、参照についての仕様を作る。作った参照は、もとの参照の印を持つ。
  runs-through3 : ∀ {m c x g w} (t : RefTag ℓ) → Reborrows a b m c →
    CountedTriple 0 (Rep (ref ℓ a) x g w) (through w m)
      (After3 (ref ℓ a) (ref ℓ b) x g t (c x .fst) (λ ℓ' → map-at ℓ ℓ' (c x .snd)) t)
  runs-through3 {ℓ = ℓ} {a = a} {b = b} {m = m} {c = c} {x = x} t H = counted λ where
    h f s (ref {l = l} {C = C} r) → triple-place l {k = λ l → m l >>= λ l' → M.pure (place l')}
      (triple-bind (H l C _) λ l' → triple-pure λ (C' , r) →
        after3 (sep-mono (ref {l = l'} {C = C'})
          (part3 ℓ t {P = Points l' C' b} {Q = Points l C a} {k = c x .snd}) r))
      .spec h f s r

  -- 部品の適合性。部品は、どれも、三つの段の、別々の分離含意を残す。`prims` の、三つの段の版である。
  prims3 : (p : Prim σ τ) (x : gives σ) (g : Where σ x) (t : Tag σ x) (w : Val) →
    CountedTriple (costᵖ p x) (Rep σ x g w) (execᵖ p w)
      (After3 σ τ x g t (⟦ p ⟧ᵖ x .fst) (⟦ p ⟧ᵖ x .snd) (tagᵖ p x t))
  prims3 (tm e d) x _ _ w =
    triple-conseq (λ { (val r) → sep-emp⁻ r }) (fundamental d (x , tt) (w ∷ []))
      λ _ r → still3 (λ _ _ o → o) (val r)
  prims3 idf _ _ _ _ = triple-pure (still3 λ _ _ o → o)
  prims3 swap _ _ _ _ = counted λ where
    h f s (pair r) →
      triple-pure (λ r → still3 (λ _ _ → sep-comm) (pair (sep-comm r))) .spec h f s r
  prims3 assoc _ _ _ _ = counted λ where
    h f s (pair (sep d (pair r) r')) →
      triple-pure (λ r → still3 (λ _ _ → sep-assoc⁻) (pair (sep-mono (λ r → r) pair (sep-assoc r))))
        .spec h f s (sep d r r')
  prims3 join _ _ _ _ = counted λ where
    h f s (pair (sep d (val r) (val r'))) →
      triple-pure (λ r → still3 (λ _ _ → emp-sep⁻) (val (prod r))) .spec h f s (sep d r r')
  prims3 split _ _ _ _ = counted λ where
    h f s (val (prod r)) →
      triple-pure (λ r → still3 (λ _ _ → emp-sep) (pair (sep-mono val val r))) .spec h f s r
  prims3 left _ _ _ _ = triple-pure λ r → still3 (λ _ _ o → o) (inl r)
  prims3 right _ _ _ _ = triple-pure λ r → still3 (λ _ _ o → o) (inr r)
  prims3 dist (inl _ , _) _ _ _ = counted λ where
    h f s (pair (sep d (inl r) r')) →
      triple-pure (λ r → still3 (λ _ _ o → o) (inl (pair r))) .spec h f s (sep d r r')
  prims3 dist (inr _ , _) _ _ _ = counted λ where
    h f s (pair (sep d (inr r) r')) →
      triple-pure (λ r → still3 (λ _ _ o → o) (inr (pair r))) .spec h f s (sep d r r')
  prims3 test (inl _) _ _ _ = triple-pure λ { (val (inl r)) → still3 (λ _ _ o → o) (inl (val r)) }
  prims3 test (inr _) _ _ _ = triple-pure λ { (val (inr r)) → still3 (λ _ _ o → o) (inr (val r)) }
  prims3 {τ = σ} (drop c) (_ , z) (_ , g) _ _ = counted λ where
    h f s (pair {w₂ = w} (sep d (val r) r')) → triple-pure
      (λ r → still3 (λ _ _ → emp-sep⁻) (emp-sep {P = Rep σ z g w} r)) .spec h f s (sep d (R-copy c r) r')
  prims3 new _ _ _ w =
    triple-bind (triple-conseq emp-sep⁻ (triple-frame _ (triple-alloc w)) λ _ r → r) λ _ →
      triple-pure λ r → still3 (λ _ _ o → o) (box r)
  prims3 {τ = σ} take x g _ _ = counted λ where
    h f s (box {w = w} {p = p} r) → triple-conseq (λ r → r) (triple-frame _ (triple-free p w))
      (λ c r → let (e , r) = lift-sep r in
        still3 (λ _ _ o → o) (subst (λ c → Rep σ x g c _) (sym e) r)) .spec h f s r
  prims3 exchange _ _ _ _ = counted λ where
    h f s (pair {w₂ = w} (sep d (ref {l = p , o} {C = C , hC} r) (val r'))) → triple-place (p , o)
      {k = λ l → M.swap l w >>= λ w' → M.pure (pair (place (p , o)) w')}
      (triple-then (triple-swap-at C hC p _) λ _ → triple-pure λ r →
        still3 (λ _ _ o → o) (pair (sep-mono (ref {C = C , hC}) val r))) .spec h f s (sep d r r')
  prims3 (end {ℓ = ℓ} {a = a}) (x , _) ((l , C) , _) (t , _) _ = counted λ where
    h f s (pair (sep d (ref r) r')) →
      triple-pure (λ r → after3 (sep-mono (λ r → r)
          (λ r → sep-mono (λ r q d o → sep d r o)
            (sep-mono (λ r q d o → sep d r o) (λ r q d o → sep d r o))
            (keepP3 ℓ t (Points l C a) x r))
          (sep-comm r)))
        .spec h f s (sep d r r')
  prims3 toFst _ _ t _ = runs-through3 t at-fst
  prims3 toSnd _ _ t _ = runs-through3 t at-snd
  prims3 (toOwn {ℓ = short}) _ _ t _ =
    triple-conseq (λ r → r) (runs-through3 t at-own) λ _ → λ { (after3 r) → after3 r }
  prims3 (toOwn {ℓ = long}) _ _ t _ =
    triple-conseq (λ r → r) (runs-through3 t at-own) λ _ → λ { (after3 r) → after3 r }
  prims3 (toSum {ℓ = ℓ} {a = a} {b = b}) (inl _) _ t _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
      (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (inl {w = w} r)) →
          triple-pure (λ r → after3 (sep-mono
            (λ r → inl (ref {C = _ , hole-part C ι₁ inl (λ _ → refl) hC} r))
            (part3 ℓ t {P = At p (λ w → C (inl w)) a} {Q = At p C (sum a b)} {k = inl})
            (lend-inl C w r))) .spec h f s (sep d z r)) .spec h f s r
  prims3 (toSum {ℓ = ℓ} {a = a} {b = b}) (inr _) _ t _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= variant l}
      (triple-bind {g = variant (p , o)} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (inr {w = w} r)) →
          triple-pure (λ r → after3 (sep-mono
            (λ r → inr (ref {C = _ , hole-part C ι₂ inr (λ _ → refl) hC} r))
            (part3 ℓ t {P = At p (λ w → C (inr w)) b} {Q = At p C (sum a b)} {k = inr})
            (lend-inr C w r))) .spec h f s (sep d z r)) .spec h f s r
  prims3 (both {ℓ = ℓ} {a = a} {b = b}) _ _ t _ = counted λ where
    h f s (ref {l = p , o} {C = C , hC} r) → triple-place (p , o) {k = λ l → M.load l >>= pointees}
      (triple-bind {g = pointees} (triple-load-at C hC p) λ _ → counted λ where
        h f s (sep d z (prod (sep d' (own {w = w₁} {p = q₁} r₁) (own {w = w₂} {p = q₂} r₂)))) →
          triple-pure (λ r → after3 (sep-mono
            (λ r → pair (sep-mono (λ r → ref {C = _ , hole-root} (w₁ , r))
              (λ r → ref {C = _ , hole-root} (w₂ , r)) r))
            (λ z → part₂3 ℓ t {P₁ = At q₁ (λ w → w) a} {P₂ = At q₂ (λ w → w) b}
              {Q = At p C (prod (own a) (own b))}
              (λ _ d o → pair (addr q₁) (addr q₂) , sep d z (prod (sep-mono own-at own-at o))))
            (sep-comm r))) .spec h f s (sep d z (sep d' r₁ r₂))) .spec h f s r

-- 関数の適合性の、印を運ぶ版。
-- 部品は `prims3` による。`borrowed` と `late` の二つの段の分離含意は、二段の分離含意にまとめる。
-- `shorten` は、`borrowed` の段で受け取った場所の表現を、`late` の段で返す。
tagged-runs : (f : Fn σ τ) (x : gives σ) (g : Where σ x) (t : Tag σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w)
    (Post τ (⟦ f ⟧ᶠ x .fst) (TagW σ τ x g t (⟦ f ⟧ᶠ x .fst) (⟦ f ⟧ᶠ x .snd) (tagᶠ f x t)))
tagged-runs {σ} {τ} (prim p) x g t w =
  triple-conseq (λ r → r) (prims3 p x g t w) λ _ → λ where
    (after3 {g' = g'} r) → g' , sep-mono (λ r → r)
      (sep-mono (λ u → u)
        (any-seq {P = OwedS τ y g' t' borrowed} {P' = OwedS σ x g t borrowed}
          {Q = OwedS τ y g' t' late} {Q' = OwedS σ x g t late} {k₁ = k short} {k₂ = k long})) r
  where
  y = ⟦ p ⟧ᵖ x .fst
  k = ⟦ p ⟧ᵖ x .snd
  t' = tagᵖ p x t
tagged-runs {σ} {ρ} (_⨾_ {τ = τ} f f') x g t w =
  then-post (tagged-runs f x g t w)
    (λ g₁ w → tagged-runs f' y g₁ t₁ w)
    (λ g₁ g₂ r → sep-mono
      (gives-trans {P = OwedS ρ z g₂ t₂ native} {Q = OwedS τ y g₁ t₁ native}
        {S = OwedS σ x g t native} {k' = λ q → k' q .fst} {k = λ q → k q .fst})
      (seq-trans {P₂ = OwedS ρ z g₂ t₂ borrowed} {P₁ = OwedS τ y g₁ t₁ borrowed}
        {P₀ = OwedS σ x g t borrowed} {Q₂ = OwedS ρ z g₂ t₂ late} {Q₁ = OwedS τ y g₁ t₁ late}
        {Q₀ = OwedS σ x g t late} {k' = k'} {k = k})
      (shuffle r))
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
  z = ⟦ f' ⟧ᶠ y .fst
  k' = ⟦ f' ⟧ᶠ y .snd
  t₁ = tagᶠ f x t
  t₂ = tagᶠ f' y t₁
tagged-runs (first {σ = σ} {τ = τ} {ρ = ρ} f) (x , z) (g , g₀) (t , t₀) w =
  first-post (λ w₁ → tagged-runs f x g t w₁)
    (λ g₁ → sep-mono
      (gives-frame {P = OwedS τ y g₁ t₁ native} {Q = OwedS σ x g t native}
        {S = OwedS ρ z g₀ t₀ native} {k = λ q → k q .fst})
      (seq-frame {P = OwedS τ y g₁ t₁ borrowed} {P' = OwedS σ x g t borrowed}
        {Q = OwedS τ y g₁ t₁ late} {Q' = OwedS σ x g t late}
        {S = OwedS ρ z g₀ t₀ borrowed} {T = OwedS ρ z g₀ t₀ late} {k = k}))
  where
  y = ⟦ f ⟧ᶠ x .fst
  k = ⟦ f ⟧ᶠ x .snd
  t₁ = tagᶠ f x t
tagged-runs (branch f _) (inl x) g t _ = counted λ where
  h fr s (inl r) →
    triple-conseq (λ r → r) (tagged-runs f x g t _) (λ _ r → r) .spec h fr s r
tagged-runs (branch _ f) (inr y) g t _ = counted λ where
  h fr s (inr r) →
    triple-conseq (λ r → r) (tagged-runs f y g t _) (λ _ r → r) .spec h fr s r
tagged-runs (shorten {a = a}) x (l , C) _ _ = triple-pure λ where
  (ref r) → (l , C) , sep-mono (λ r → r)
    (λ e → sep-mono {P = emp} {Q = emp}
      (λ { ε _ _ o → o })
      (λ { ε q _ o → emp-sep⁻ (λ _ d e → sep-emp {P = Points l C a q} (sep d o e)) })
      (emp-sep⁻ e))
    (sep-emp⁻ (ref {C = C} r))
tagged-runs (lend {a = a} {b = b} {c = c} f) x g t w =
  triple-conseq (λ r → r) (lends f (runs f) x g w) λ _ → λ where
    (after {g' = g'} r) → g' , sep-mono (λ r → r)
      (sep-mono (λ u → u)
        (λ u → any-seq {P = OwedS τ' y g' (tt , tt) borrowed} {P' = OwedS σ' x g t borrowed}
            {Q = OwedS τ' y g' (tt , tt) late} {Q' = OwedS σ' x g t late}
            {k₁ = λ _ → tt , tt} {k₂ = λ _ → tt , tt}
          (sep-mono {P = emp} (λ { ε _ _ o → o }) (λ u → u) (emp-sep⁻ u)))) r
  where
  σ' = val (own a) ⊗ val b
  τ' = val (own a) ⊗ val c
  y = ⟦ lend f ⟧ᶠ x .fst

private
  -- 引数の側。印が `fresh` なら、`native` の段は、`short` の終わりと同じものを返す。
  fresh-native : (σ : RTy) (x : gives σ) (g : Where σ x) (q : owes σ x short) →
    OwedS σ x g (fresh σ x) native q ⊢ Owed σ x g short q
  fresh-native (val _) _ _ _ o = o
  fresh-native (ref short _) _ _ _ o = o
  fresh-native (ref long _) _ _ _ o = o
  fresh-native (σ ⊗ τ) (x , y) (g , g') (q , q') o =
    sep-mono (fresh-native σ x g q) (fresh-native τ y g' q') o
  fresh-native (σ ⊕ τ) (inl x) g q o = fresh-native σ x g q o
  fresh-native (σ ⊕ τ) (inr y) g q o = fresh-native τ y g q o
  fresh-native (box σ) x g q o = fresh-native σ x g q o

  -- 引数の側。印が `fresh` なら、`borrowed` の段は、何も返さない。
  fresh-borrowed : (σ : RTy) (x : gives σ) (g : Where σ x) (q : owes σ x short) →
    OwedS σ x g (fresh σ x) borrowed q ⊢ emp
  fresh-borrowed (val _) _ _ _ o = o
  fresh-borrowed (ref short _) _ _ _ o = o
  fresh-borrowed (ref long _) _ _ _ o = o
  fresh-borrowed (σ ⊗ τ) (x , y) (g , g') (q , q') o =
    emp-sep (sep-mono (fresh-borrowed σ x g q) (fresh-borrowed τ y g' q') o)
  fresh-borrowed (σ ⊕ τ) (inl x) g q o = fresh-borrowed σ x g q o
  fresh-borrowed (σ ⊕ τ) (inr y) g q o = fresh-borrowed τ y g q o
  fresh-borrowed (box σ) x g q o = fresh-borrowed σ x g q o

  -- 結果の側。借り直した印がなければ、`short` の終わりに返すものは、`native` の段に返すものである。
  clean-native : (τ : RTy) (y : gives τ) (g : Where τ y) (t : Tag τ y) → Clean τ y t →
    (q : owes τ y short) → Owed τ y g short q ⊢ OwedS τ y g t native q
  clean-native (val _) _ _ _ _ _ o = o
  clean-native (ref short _) _ _ false _ _ o = o
  clean-native (ref short _) _ _ true ()
  clean-native (ref long _) _ _ _ _ _ o = o
  clean-native (σ ⊗ τ) (x , y) (g , g') (t , t') (c , c') (q , q') o =
    sep-mono (clean-native σ x g t c q) (clean-native τ y g' t' c' q') o
  clean-native (σ ⊕ τ) (inl x) g t c q o = clean-native σ x g t c q o
  clean-native (σ ⊕ τ) (inr y) g t c q o = clean-native τ y g t c q o
  clean-native (box σ) x g t c q o = clean-native σ x g t c q o

  -- 結果の側。借り直した印がなければ、`borrowed` の段は、何も受け取らない。
  clean-borrowed : (τ : RTy) (y : gives τ) (g : Where τ y) (t : Tag τ y) → Clean τ y t →
    (q : owes τ y short) → emp ⊢ OwedS τ y g t borrowed q
  clean-borrowed (val _) _ _ _ _ _ o = o
  clean-borrowed (ref short _) _ _ false _ _ o = o
  clean-borrowed (ref short _) _ _ true ()
  clean-borrowed (ref long _) _ _ _ _ _ o = o
  clean-borrowed (σ ⊗ τ) (x , y) (g , g') (t , t') (c , c') (q , q') o =
    sep-mono (clean-borrowed σ x g t c q) (clean-borrowed τ y g' t' c' q') (emp-sep⁻ o)
  clean-borrowed (σ ⊕ τ) (inl x) g t c q o = clean-borrowed σ x g t c q o
  clean-borrowed (σ ⊕ τ) (inr y) g t c q o = clean-borrowed τ y g t c q o
  clean-borrowed (box σ) x g t c q o = clean-borrowed σ x g t c q o

  -- どの印でも、`late` の段は、`long` の終わりと同じものを返す。
  late-long : (σ : RTy) (x : gives σ) (g : Where σ x) (t : Tag σ x) (q : owes σ x long) →
    OwedS σ x g t late q ⊢ Owed σ x g long q
  late-long (val _) _ _ _ _ o = o
  late-long (ref short _) _ _ false _ o = o
  late-long (ref short _) _ _ true _ o = o
  late-long (ref long _) _ _ _ _ o = o
  late-long (σ ⊗ τ) (x , y) (g , g') (t , t') (q , q') o =
    sep-mono (late-long σ x g t q) (late-long τ y g' t' q') o
  late-long (σ ⊕ τ) (inl x) g t q o = late-long σ x g t q o
  late-long (σ ⊕ τ) (inr y) g t q o = late-long τ y g t q o
  late-long (box σ) x g t q o = late-long σ x g t q o

  long-late : (σ : RTy) (x : gives σ) (g : Where σ x) (t : Tag σ x) (q : owes σ x long) →
    Owed σ x g long q ⊢ OwedS σ x g t late q
  long-late (val _) _ _ _ _ o = o
  long-late (ref short _) _ _ false _ o = o
  long-late (ref short _) _ _ true _ o = o
  long-late (ref long _) _ _ _ _ o = o
  long-late (σ ⊗ τ) (x , y) (g , g') (t , t') (q , q') o =
    sep-mono (long-late σ x g t q) (long-late τ y g' t' q') o
  long-late (σ ⊕ τ) (inl x) g t q o = long-late σ x g t q o
  long-late (σ ⊕ τ) (inr y) g t q o = long-late τ y g t q o
  long-late (box σ) x g t q o = long-late σ x g t q o

-- `LifetimeOrder.SplitEither` に、`CleanResult` の仮定を足したもの。
-- 引数の参照を、どれも借り直したものでないとして始める。
-- 結果の値に、借り直した印の付いた参照が残っていなければ、`borrowed` の段は、結果の側で何も受け取らず、
-- 引数の側で何も返さない。だから、二段の分離含意の一段目を、空の断片を渡して先に使える。
-- 残る `native` の段と `late` の段の分離含意が、`short` と `long` の、別々の二つの分離含意になる。
clean-either : ∀ {σ τ} (f : Fn σ τ) (x : gives σ) → CleanResult f x →
  (k : Apart σ τ x (⟦ f ⟧ᶠ x .fst)) →
  ((q : owes τ (⟦ f ⟧ᶠ x .fst) short) → ⟦ f ⟧ᶠ x .snd q ≡ (k short q , k long)) →
  (g : Where σ x) (w : Val) →
  CountedTriple (cost f x) (Rep σ x g w) (exec f w) (AfterAny σ τ x g (⟦ f ⟧ᶠ x .fst , k))
clean-either {σ} {τ} f x c k e g w =
  triple-conseq (λ r → r) (tagged-runs f x g t w) λ _ → λ where
    (g' , r) → after (sep-mono (λ r → r) (sep-mono (short-part g') (long-part g')) r)
  where
  y = ⟦ f ⟧ᶠ x .fst
  K = ⟦ f ⟧ᶠ x .snd
  t = fresh σ x
  t' = tagᶠ f x t
  -- 結果の側の `short` の参照が、中身を変えずに返す場合。`borrowed` の段を先に使うときに、渡す値である。
  q₀ = unchanged τ y short

  short-part : ∀ g' → Gives (OwedS τ y g' t' native) (OwedS σ x g t native) (λ q → K q .fst) ⊢
    Gives (Owed τ y g' short) (Owed σ x g short) (k short)
  short-part g' = gives-mono {P = OwedS τ y g' t' native} {P' = Owed τ y g' short}
    {Q = OwedS σ x g t native} {Q' = Owed σ x g short} {k = λ q → K q .fst} {k' = k short}
    (clean-native τ y g' t' c)
    (λ q {h} o → subst (λ m → Owed σ x g short m h) (cong fst (e q))
      (fresh-native σ x g (K q .fst) o))

  long-part : ∀ g' → Seq (OwedS τ y g' t' borrowed) (OwedS σ x g t borrowed)
      (OwedS τ y g' t' late) (OwedS σ x g t late) K ⊢
    Gives (Owed τ y g' long) (Owed σ x g long) (k long)
  long-part g' u = gives-mono {P = OwedS τ y g' t' late} {P' = Owed τ y g' long}
    {Q = OwedS σ x g t late} {Q' = Owed σ x g long} {k = K q₀ .snd} {k' = k long}
    (long-late τ y g' t')
    (λ q {h} o → subst (λ m → Owed σ x g long (m q) h) (cong snd (e q₀))
      (late-long σ x g t (K q₀ .snd q) o))
    (emp-sep (sep-mono (fresh-borrowed σ x g (K q₀ .fst)) (λ v → v)
      (fire (OwedS σ x g t borrowed (K q₀ .fst) ∗
          Gives (OwedS τ y g' t' late) (OwedS σ x g t late) (K q₀ .snd))
        (λ d o → u q₀ d (clean-borrowed τ y g' t' c q₀ o)))))

