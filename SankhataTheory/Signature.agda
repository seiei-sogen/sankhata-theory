-- やりとりする値の型が、それまでの値で決まる関数
--
-- `Lifetimes` は、参照の個数と型が、値によらずに決まっている関数を扱う。
-- ここでは、参照の個数も型も、それまでにやりとりした値で決まってよいとする。
-- Rust の `fn(&mut A) -> Option<&mut B>` が、その例である。
-- その代わりに、ライフタイムは一列に並んでいるものだけを考える。
--
-- この場合も、どの呼び出し側とも矛盾しない予言の関係は、ちょうど後方関数の組のグラフである
-- (`callee-consistent`、`consistent-callee`)。
module SankhataTheory.Signature where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv; isContr→Equiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Sigma
  using (Σ-syntax; _×_; _,_; fst; snd; Σ-cong-equiv-snd; Σ-contractFst)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr; discrete⊎)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no; Discrete→isSet)

-- 関数と呼び出し側のやりとりの型。
-- 呼び出し側が `I` の値を渡し、関数が `O` の値を返すことを、順に繰り返す。
data Signature : Type₁ where
  end : Signature
  turn : (I : Type) (O : I → Type) → ((i : I) → O i → Signature) → Signature

-- やりとりの記録。渡した値と返した値の、すべての組である。
Play : Signature → Type
Play end = Unit
Play (turn I O s) = Σ[ i ∈ I ] Σ[ o ∈ O i ] Play (s i o)

-- 関数。それまでに渡された値だけから、返す値を決める。
Callee : Signature → Type
Callee end = Unit
Callee (turn I O s) = (i : I) → Σ[ o ∈ O i ] Callee (s i o)

-- 呼び出し側。それまでに返された値だけから、渡す値を決める。
Caller : Signature → Type
Caller end = Unit
Caller (turn I O s) = Σ[ i ∈ I ] ((o : O i) → Caller (s i o))

-- 呼び出し側 `k` のとおりに進み、条件 `R` を満たす記録。
Meet : (s : Signature) → Caller s → (Play s → Type) → Type
Meet end _ R = R tt
Meet (turn I O s) (i , k) R = Σ[ o ∈ O i ] Meet (s i o) (k o) λ p → R (i , o , p)

-- 条件 `R` は、どの呼び出し側とも矛盾しない。どの呼び出し側とも、満たす記録がちょうど一つある。
Consistent : (s : Signature) → (Play s → Type) → Type
Consistent s R = (k : Caller s) → isContr (Meet s k R)

-- 関数 `c` のとおりに進んだ記録である、という条件。
graph : (s : Signature) → Callee s → Play s → Type
graph end _ _ = Unit
graph (turn I O s) c (i , o , p) =
  Σ[ e ∈ c i .fst ≡ o ] graph (s i o) (subst (λ o → Callee (s i o)) e (c i .snd)) p

private
  Meet-Σ : (s : Signature) (k : Caller s) {E : Type} (R : E → Play s → Type) →
    Meet s k (λ p → Σ[ e ∈ E ] R e p) ≃ (Σ[ e ∈ E ] Meet s k (R e))
  Meet-Σ end _ _ = idEquiv _
  Meet-Σ (turn I O s) (i , k) R =
    compEquiv (Σ-cong-equiv-snd λ o → Meet-Σ (s i o) (k o) λ e p → R e (i , o , p))
      (isoToEquiv (iso (λ (o , e , m) → e , o , m) (λ (e , o , m) → o , e , m)
        (λ _ → refl) (λ _ → refl)))

-- 関数は、どの呼び出し側とも矛盾しない。
callee-consistent : (s : Signature) (c : Callee s) → Consistent s (graph s c)
callee-consistent end _ _ = isContrUnit
callee-consistent (turn I O s) c (i , k) =
  isOfHLevelRespectEquiv 0 (invEquiv eq)
    (subst (λ c → isContr (Meet _ (k o₀) (graph _ c)))
      (sym (substRefl {B = λ o → Callee (s i o)} _))
      (callee-consistent (s i o₀) (c i .snd) (k o₀)))
  where
  o₀ = c i .fst
  G : (o : O i) → o₀ ≡ o → Type
  G o e = Meet (s i o) (k o) (graph (s i o) (subst (λ o → Callee (s i o)) e (c i .snd)))
  eq : (Σ[ o ∈ O i ] Meet (s i o) (k o) λ p → graph (turn I O s) c (i , o , p)) ≃ G o₀ refl
  eq = compEquiv (Σ-cong-equiv-snd λ o → Meet-Σ (s i o) (k o) λ e → graph (s i o) _)
    (compEquiv (isoToEquiv (iso (λ (o , e , m) → (o , e) , m) (λ ((o , e) , m) → o , e , m)
        (λ _ → refl) (λ _ → refl)))
      (Σ-contractFst {B = λ (o , e) → G o e} (isContrSingl o₀)))

-- 返す値の等しさが決定でき、やりとりのどの途中からも、呼び出し側が少なくとも一人いる。
Decided : Signature → Type
Decided end = Unit
Decided (turn I O s) =
  (i : I) → Discrete (O i) × ((o : O i) → Caller (s i o) × Decided (s i o))

private
  -- 族 `k₀` を、`o` のところだけ `x` に取り替える。
  module Override {O : Type} (d : Discrete O) {C : O → Type} (k₀ : (o : O) → C o) where

    but : (o : O) → C o → (o' : O) → C o'
    but o x o' with d o o'
    ... | yes e = subst C e x
    ... | no _ = k₀ o'

    but-here : (o : O) (x : C o) → but o x o ≡ x
    but-here o x with d o o
    ... | yes e = cong (λ e → subst C e x) (Discrete→isSet d o o e refl) ∙ substRefl {B = C} x
    ... | no n = ⊥.rec (n refl)

    but-there : ∀ {o o'} (x : C o) → ¬ (o ≡ o') → but o x o' ≡ k₀ o'
    but-there {o} {o'} x n with d o o'
    ... | yes e = ⊥.rec (n e)
    ... | no _ = refl

  -- 記録 `p` のとおりに進む呼び出し側。
  along : (s : Signature) → Decided s → Play s → Caller s
  along end _ _ = tt
  along (turn I O s) dec (i , o , p) =
    i , Override.but (dec i .fst) (λ o → dec i .snd o .fst) o (along (s i o) (dec i .snd o .snd) p)

  hit : (s : Signature) (dec : Decided s) (p : Play s) {R : Play s → Type} →
    R p → Meet s (along s dec p) R
  hit end _ _ r = r
  hit (turn I O s) dec (i , o , p) r =
    o , subst (λ k → Meet (s i o) k _)
      (sym (Override.but-here (dec i .fst) _ o _)) (hit (s i o) (dec i .snd o .snd) p r)

  -- 集合の上の族の全空間が命題なら、族の値も命題である。
  fibre-prop : {A : Type} → isSet A → {P : A → Type} → isProp (Σ A P) → (a : A) → isProp (P a)
  fibre-prop sA {P} h a p q =
    subst (λ r → PathP (λ i → P (r i)) p q) (sA _ _ _ refl) (cong snd (h (a , p) (a , q)))

-- どの呼び出し側とも矛盾しない条件は、ちょうど一つの関数のグラフである。
consistent-callee : (s : Signature) → Decided s → {R : Play s → Type} → Consistent s R →
  Σ[ c ∈ Callee s ] ((p : Play s) → R p ≃ graph s c p)
consistent-callee end _ c = tt , λ _ → isContr→Equiv (c tt) isContrUnit
consistent-callee (turn I O s) dec {R} c =
  (λ i → o₀ i , next i .fst) , λ (i , o , p) → compEquiv
    (isoToEquiv (iso
      (λ r → now i (along _ (dec i .snd o .snd) p) (hit _ (dec i .snd o .snd) p r) , r)
      snd (λ (e , r) → cong (_, r) (sO i _ _ _ e)) (λ _ → refl)))
    (Σ-cong-equiv-snd λ e → same i e p)
  where
  module _ (i : I) where
    open Override (dec i .fst) (λ o → dec i .snd o .fst)
    sO = Discrete→isSet (dec i .fst)

    R' : (o : O i) → Play (s i o) → Type
    R' o p = R (i , o , p)

    first : Meet (turn I O s) (i , λ o → dec i .snd o .fst) R
    first = c _ .fst

    o₀ : O i
    o₀ = first .fst

    now : ∀ {o} (k : Caller (s i o)) → Meet (s i o) k (R' o) → o₀ ≡ o
    now {o} k m with dec i .fst o o₀
    ... | yes e = sym e
    ... | no n = cong fst (isContr→isProp (c (i , but o k))
      (o₀ , subst (λ k → Meet _ k (R' o₀)) (sym (but-there k n)) (first .snd))
      (o , subst (λ k → Meet _ k (R' o)) (sym (but-here o k)) m))

    rest : Consistent (s i o₀) (R' o₀)
    rest k = subst (λ k → isContr (Meet _ k (R' o₀))) (but-here o₀ k)
      (subst (λ o → Meet (s i o) (but o₀ k o) (R' o)) (sym (now _ (C .fst .snd))) (C .fst .snd) ,
       fibre-prop sO (isContr→isProp C) o₀ _)
      where C = c (i , but o₀ k)

    next : Σ[ c' ∈ Callee (s i o₀) ] ((p : Play (s i o₀)) → R' o₀ p ≃ graph (s i o₀) c' p)
    next = consistent-callee (s i o₀) (dec i .snd o₀ .snd) rest

    same : ∀ {o} (e : o₀ ≡ o) (p : Play (s i o)) →
      R' o p ≃ graph (s i o) (subst (λ o → Callee (s i o)) e (next .fst)) p
    same = J (λ o e → (p : Play (s i o)) →
        R' o p ≃ graph (s i o) (subst (λ o → Callee (s i o)) e (next .fst)) p)
      λ p → subst (λ c → R' o₀ p ≃ graph (s i o₀) c p)
        (sym (substRefl {B = λ o → Callee (s i o)} _)) (next .snd p)

-- `A` の値への可変参照を受け取り、`B` の値への可変参照を返す関数の型。
reference : (A B : Type) → Signature
reference A B = turn A (λ _ → B) λ _ _ → turn B (λ _ → A) λ _ _ → end

-- `A` の値への可変参照を受け取り、`B` の値への可変参照を返すか、何も返さない関数の型。
-- 何も返さないときは、受け取った参照の最後の中身だけを返す。
optional : (A B : Type) → Signature
optional A B = turn A (λ _ → B ⊎ Unit) λ _ →
  ⊎.rec (λ _ → turn B (λ _ → A) λ _ _ → end) (λ _ → turn Unit (λ _ → A) λ _ _ → end)

-- 中身の等しさが決定でき、`B` に値があれば、`consistent-callee` を使える。
optional-decided : {A B : Type} → Discrete A → Discrete B → B → Decided (optional A B)
optional-decided dA dB b _ = discrete⊎ dB (λ _ _ → yes refl) , λ where
  (inl _) → (b , λ _ → tt) , λ _ → dA , λ _ → tt , tt
  (inr _) → (tt , λ _ → tt) , λ _ → dA , λ _ → tt , tt

-- 参照を返す関数の後方関数の組は、レンズである。
reference-lens : (A B : Type) → Callee (reference A B) ≃ (A → B × (B → A))
reference-lens A B = isoToEquiv (iso
  (λ c a → c a .fst , λ b → c a .snd b .fst) (λ l a → l a .fst , λ b → l a .snd b , tt)
  (λ _ → refl) (λ _ → refl))

-- 参照を返すとは限らない関数の後方関数の組は、部分的なレンズである。
optional-lens : (A B : Type) → Callee (optional A B) ≃ (A → (B × (B → A)) ⊎ A)
optional-lens A B = isoToEquiv (iso (λ c a → to (c a)) (λ l a → from (l a))
  (λ l → funExt λ a → to-from (l a)) (λ c → funExt λ a → from-to (c a)))
  where
  X = Σ[ o ∈ B ⊎ Unit ] Callee (⊎.rec _ _ o)
  Y = (B × (B → A)) ⊎ A
  to : X → Y
  to (inl b , k) = inl (b , λ b' → k b' .fst)
  to (inr _ , k) = inr (k tt .fst)
  from : Y → X
  from (inl (b , k)) = inl b , λ b' → k b' , tt
  from (inr a) = inr tt , λ _ → a , tt
  to-from : ∀ y → to (from y) ≡ y
  to-from (inl _) = refl
  to-from (inr _) = refl
  from-to : ∀ x → from (to x) ≡ x
  from-to (inl _ , _) = refl
  from-to (inr _ , _) = refl
