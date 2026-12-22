-- 値の組が一つに決まることと、順に動かせること
--
-- `Lifetimes` の `Caller` は、どの値をどれに使うかを、値を見ずに決めておく呼び出し側である。
-- ここでは、返された値の全体から渡す値の全体を決めるものを、すべて呼び出し側と呼び、
-- 次の三つを比べる。
--
-- - `Caller`。ライフタイムを終える順は、返された値によらない。
-- - `Ordered`。ライフタイムを終える順を、返された値を見て選んでよい。
-- - `Partner`。順には触れない。どの関数と合わせても、値の組がちょうど一つに決まる。
--
-- 下に行くほど広い (`fixed`、`ordered-partner`)。
-- どちらの段にも、本当に広くなる例がある (`dynamic-not-fixed`、`loop-not-ordered`)。
-- それでも、三つのうちのどれを使っても、どの呼び出し側とも矛盾しない関係は、
-- ちょうど関数のグラフである (`determined↔graph`)。
--
-- 借用については、次のことが分かる。
-- プログラムが動くとき、ライフタイムは一つずつ終わる。
-- だから、はじめに終わるライフタイムに渡す値は、これから返される値によらない。
-- `dynamic` は、二つのライフタイムのどちらを先に終えるかを、返された値を見て選ぶ。
-- 順に動かせるので、どの関数と合わせても、値の組が一つに決まる (`dynamic-partner`)。
-- `loop` も、どの関数と合わせても、値の組が一つに決まる (`loop-partner`)。
-- しかし、三つあるライフタイムのどれに渡す値も、返される値によって変わる (`loop-stuck`)。
-- つまり、どの関数と合わせても値が決まるからといって、プログラムを順に動かせるとは限らない。
-- ライフタイムが二つだけなら、`loop` のようなことは起こらない (`two-not-stuck`)。
-- その二つに前後の関係がなく、返される値が真偽値なら、`Partner` はどれも順に動かせる
-- (`two-ordered`)。
--
-- 前後の関係がない場合の `Partner` は、物理で process function と呼ばれている。
-- `loop` は、その例として知られている (Baumeler と Wolf)。
module SankhataTheory.Partner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelRespectEquiv)
open import Cubical.Functions.FunExtEquiv using (funExt₂)
open import Cubical.Data.Bool using
  (Bool; true; false; not; _and_; if_then_else_; isSetBool; true≢false; and-zeroʳ; dichotomyBool)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; Σ-cong-equiv-snd)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Induction.WellFounded using (Acc; acc)
open import Cubical.Relation.Nullary
  using (¬_; Dec; Discrete; yes; no; decRec; Discrete→isSet)
open import SankhataTheory.Lifetimes

-- 呼び出し側。返された値の全体から、渡す値の全体を決める。条件はまだ付けない。
AnyCaller : {L : Type} → (L → Type) → (L → Type) → Type
AnyCaller {L} I O = ((α : L) → O α) → (β : L) → I β

module _ {L : Type} {I O : L → Type} where

  -- 関係 `R` と呼び出し側 `g` の、両方の言うとおりになる値の組が、ちょうど一つある。
  Determined : (((β : L) → I β) → ((α : L) → O α) → Type) → AnyCaller I O → Type
  Determined R g = isContr (Σ[ o ∈ ((α : L) → O α) ] R (g o) o)

  -- どのライフタイムに渡す値も、返される値によって変わる。
  -- `o` を返す関数と `o'` を返す関数とで、渡す値を変えなければならない。
  -- だから、どのライフタイムも、はじめに終えることができない。
  Stuck : AnyCaller I O → Type
  Stuck g = (β : L) → Σ[ o ∈ ((α : L) → O α) ] Σ[ o' ∈ ((α : L) → O α) ] ¬ (g o β ≡ g o' β)

  -- `S` のどのライフタイムに渡す値も、`S` に返される値によって変わる。
  StuckIn : (L → Type) → AnyCaller I O → Type
  StuckIn S g = (β : L) → S β → Σ[ o ∈ ((α : L) → O α) ] Σ[ o' ∈ ((α : L) → O α) ]
    ((α : L) → ¬ S α → o α ≡ o' α) × (¬ (g o β ≡ g o' β))

module _ {L : Type} (_≤_ : L → L → Type) {I O : L → Type} where

  -- `Caller` を、返された値の全体から渡す値の全体を決めるものと見る。
  giveAll : Caller _≤_ I O → AnyCaller I O
  giveAll k o β = k .Caller.give β λ α _ → o α

  -- いちばん広い呼び出し側。どの関数と合わせても、値の組がちょうど一つに決まる。
  Partner : AnyCaller I O → Type
  Partner g = (f : Callee _≤_ I O) → Determined (graph _≤_ I O f) g

  -- 関係 `R` は、ある関数のグラフである。
  IsGraph : (((β : L) → I β) → ((α : L) → O α) → Type) → Type
  IsGraph R = Σ[ f ∈ Callee _≤_ I O ] (∀ i o → R i o ≃ graph _≤_ I O f i o)

  -- 順に動かせる呼び出し側。ライフタイムを終える順を、返された値を見て選んでよい。
  -- 見て選ぶのは有限回で、その先は `Caller` である。
  data Ordered : AnyCaller I O → Type₁ where
    -- 順が、返された値によらない。
    fixed : (k : Caller _≤_ I O) → Ordered (giveAll k)
    -- `α` までに渡す値 `i` を決めて、`α` を終える。
    -- `α` に返された値 `v` を見て、`α` までに `i` を渡す呼び出し側 `h v` を選び、続ける。
    look : (α : L) (i : (β : L) → β ≤ α → I β) {h : O α → AnyCaller I O} →
      (∀ v o β (p : β ≤ α) → h v o β ≡ i β p) → (∀ v → Ordered (h v)) → Ordered λ o → h (o α) o

  -- 返された値を見ない呼び出し側は、順に動かせる。
  constant : (i : (β : L) → I β) → Ordered λ _ → i
  constant i =
    fixed record { use = λ _ _ → ⊥ ; give = λ β _ → i β ; wellFounded = λ _ → acc λ _ () }

  module _ (sO : (α : L) → isSet (O α)) where

    -- `f` の言うとおりになる値の組の上で、`g` と `g'` の渡す値が同じなら、取り替えてよい。
    exchange : (f : Callee _≤_ I O) {g g' : AnyCaller I O} →
      (∀ o → graph _≤_ I O f (g o) o → g o ≡ g' o) →
      (∀ o → graph _≤_ I O f (g' o) o → g o ≡ g' o) →
      Determined (graph _≤_ I O f) g' → Determined (graph _≤_ I O f) g
    exchange f to from = isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd λ o → propBiimpl→Equiv
      (isPropΠ λ α → sO α _ _) (isPropΠ λ α → sO α _ _)
      (λ r → subst (λ i → graph _≤_ I O f i o) (sym (from o r)) r)
      (λ r → subst (λ i → graph _≤_ I O f i o) (to o r) r))

    -- `Caller` は、`Partner` である。
    caller-partner : (k : Caller _≤_ I O) → Partner (giveAll k)
    caller-partner k f = callee-consistent _≤_ I O sO f k

    -- 一つの値を見て、その値によって選んだ `Partner` を続けたものは、`Partner` である。
    look-partner : (α : L) (i : (β : L) → β ≤ α → I β) {h : O α → AnyCaller I O} →
      (∀ v o β (p : β ≤ α) → h v o β ≡ i β p) → (∀ v → Partner (h v)) → Partner λ o → h (o α) o
    look-partner α i {h} early later f =
      exchange f (λ o → same (o α) o) (same (f α i)) (later (f α i) f)
      where
      same : ∀ v o → graph _≤_ I O f (h v o) o → h (o α) o ≡ h (f α i) o
      same v o r = cong (λ v → h v o) (r α ∙ cong (f α) (funExt₂ (early v o)))

    -- 順に動かせる呼び出し側は、`Partner` である。
    ordered-partner : {g : AnyCaller I O} → Ordered g → Partner g
    ordered-partner (fixed k) = caller-partner k
    ordered-partner (look α i early later) =
      look-partner α i early λ v → ordered-partner (later v)

  module _ (_≤?_ : (β α : L) → Dec (β ≤ α)) (dO : (α : L) → Discrete (O α)) (i₀ : (β : L) → I β)
    {R : ((β : L) → I β) → ((α : L) → O α) → Type} where

    -- `Caller` をすべて含み、`Partner` に含まれる呼び出し側の集まり `K` を、どう選んでもよい。
    -- `K` のどれと合わせても値の組がちょうど一つに決まる関係は、ちょうど、関数のグラフである。
    -- `K` を `Ordered` にとるときは、`fixed` と `ordered-partner` を渡す。
    determined↔graph : ∀ {ℓ} (K : AnyCaller I O → Type ℓ) →
      (∀ k → K (giveAll k)) → (∀ {g} → K g → Partner g) →
      ((∀ g → K g → Determined R g) → IsGraph R) × (IsGraph R → ∀ g → K g → Determined R g)
    determined↔graph K lower upper =
      (λ c → consistent-callee _≤_ I O _≤?_ dO i₀ λ k → c _ (lower k)) ,
      λ (f , e) g p → isOfHLevelRespectEquiv 0
        (Σ-cong-equiv-snd λ o → invEquiv (e (g o) o)) (upper p f)

    -- 値の組がちょうど一つに決まることを、関係と呼び出し側が直交することと読む。
    -- `Partner` は、どの関数とも直交する呼び出し側である。
    -- どの `Partner` とも直交する関係は、ちょうど関数のグラフである。
    -- つまり、関数の全体は、自分の二重直交である。
    double-orthogonal :
      ((∀ g → Partner g → Determined R g) → IsGraph R) ×
      (IsGraph R → ∀ g → Partner g → Determined R g)
    double-orthogonal =
      determined↔graph Partner (caller-partner λ α → Discrete→isSet (dO α)) λ p → p

  module _ (≤-refl : (α : L) → α ≤ α) where

    -- `Caller` では、`S` のどのライフタイムに渡す値も `S` に返される値によって変わるなら、
    -- `S` は空である。
    fixed-not-stuck : (k : Caller _≤_ I O) {S : L → Type} → StuckIn S (giveAll k) → ∀ β → ¬ S β
    fixed-not-stuck k {S} stuck β = go (k .Caller.wellFounded β)
      where
      go : ∀ {β} → Acc _ β → ¬ S β
      go {β} (acc r) s = let _ , _ , same , differ = stuck β s in
        differ (cong (k .Caller.give β) (funExt₂ λ α u → same α (go (r α (β , u , ≤-refl β)))))

    -- 順に動かせるなら、どのライフタイムもはじめに終えられない、ということはない。
    ordered-not-stuck : L → {g : AnyCaller I O} → Ordered g → ¬ Stuck g
    ordered-not-stuck β (fixed k) stuck = fixed-not-stuck k {λ _ → Unit}
      (λ β _ → let o , o' , differ = stuck β in o , o' , (λ _ n → ⊥.rec (n tt)) , differ) β tt
    ordered-not-stuck _ (look α i early _) stuck = let o , o' , differ = stuck α in
      differ (early _ o α (≤-refl α) ∙ sym (early _ o' α (≤-refl α)))

-- 呼び出した時点 `now` と、前後の関係のない二つのライフタイム `a` と `b`。
data Point : Type where
  now a b : Point

-- `now` は、どれよりも前にある。
data _⊑_ : Point → Point → Type where
  called : ∀ {α} → now ⊑ α
  itself : ∀ {α} → α ⊑ α

private
  -- `v` が `true` なら `a` が先、`false` なら `b` が先である。
  -- 先の方には `true` を渡し、後の方には、先の方に返された値 `w` を渡す。
  step : Bool → Bool → Point → Bool
  step v w now = true
  step v w a = if v then true else w
  step v w b = if v then w else true

-- `now` に返された値を見て、`a` と `b` のどちらを先に終えるかを選ぶプログラム。
dynamic : (Point → Bool) → Point → Bool
dynamic o = step (o now) (if o now then o a else o b)

-- `dynamic` は、順に動かせる。
dynamic-ordered : Ordered _⊑_ dynamic
dynamic-ordered = look now (λ _ _ → true) {λ v o → step v (if v then o a else o b)}
  (λ { _ _ _ called → refl ; _ _ _ itself → refl }) λ where
    true → look a (λ _ _ → true) {λ w _ → step true w}
      (λ { _ _ _ called → refl ; _ _ _ itself → refl }) λ w → constant _⊑_ (step true w)
    false → look b (λ _ _ → true) {λ w _ → step false w}
      (λ { _ _ _ called → refl ; _ _ _ itself → refl }) λ w → constant _⊑_ (step false w)

-- だから、どの関数と合わせても、値の組がちょうど一つに決まる。
dynamic-partner : Partner _⊑_ dynamic
dynamic-partner = ordered-partner _⊑_ (λ _ → isSetBool) dynamic-ordered

-- `dynamic` は、`Caller` ではない。`a` と `b` の順を、値を見ずに決めておくことはできない。
dynamic-not-fixed : (k : Caller _⊑_ (λ _ → Bool) (λ _ → Bool)) → ¬ (giveAll _⊑_ k ≡ dynamic)
dynamic-not-fixed k e = fixed-not-stuck _⊑_ (λ _ → itself) k (subst (StuckIn S) (sym e) stuck) a tt
  where
  S : Point → Type
  S now = ⊥
  S _ = Unit
  returned : Bool → Bool → Point → Bool
  returned v w now = v
  returned v w _ = w
  same : ∀ v α → ¬ S α → returned v true α ≡ returned v false α
  same v now _ = refl
  same v a n = ⊥.rec (n tt)
  same v b n = ⊥.rec (n tt)
  stuck : StuckIn S dynamic
  stuck a _ = returned false true , returned false false , same false , true≢false
  stuck b _ = returned true true , returned true false , same true , true≢false

-- 三つのライフタイム。前後の関係はないものとし、順には `_≡_` を使う。
data Three : Type where
  one two three : Three

private
  -- `one`、`two`、`three` に返された値が `u`、`v`、`w` のときに渡す値。
  turn : Bool → Bool → Bool → Three → Bool
  turn u v w one = not v and w
  turn u v w two = not w and u
  turn u v w three = not u and v

-- どのライフタイムに渡す値も、ほかの二つに返された値から決める呼び出し側。
loop : (Three → Bool) → Three → Bool
loop o = turn (o one) (o two) (o three)

-- `loop` では、どのライフタイムも、はじめに終えることができない。
loop-stuck : Stuck loop
loop-stuck one = (λ { three → true ; _ → false }) , (λ _ → false) , true≢false
loop-stuck two = (λ { one → true ; _ → false }) , (λ _ → false) , true≢false
loop-stuck three = (λ { two → true ; _ → false }) , (λ _ → false) , true≢false

-- だから、順に動かせない。
loop-not-ordered : ¬ Ordered _≡_ loop
loop-not-ordered ordered = ordered-not-stuck _≡_ (λ _ → refl) one ordered loop-stuck

private
  -- `u` が先に分かっていれば、順に動かせる。
  -- `u` が `false` なら `two` を、`true` なら `three` を先に終える。
  turn-ordered : ∀ u → Ordered _≡_ λ (o : Three → Bool) → turn u (o two) (o three)
  turn-ordered false = look two (λ _ _ → false) {λ v o → turn false v (o three)}
    (λ v o _ p → cong (turn false v (o three)) p ∙ and-zeroʳ _)
    λ v → look three (λ _ _ → v) {λ w _ → turn false v w} (λ w _ _ → cong (turn false v w))
      λ w → constant _≡_ (turn false v w)
  turn-ordered true = look three (λ _ _ → false) {λ w o → turn true (o two) w}
    (λ w o _ → cong (turn true (o two) w))
    λ w → look two (λ _ _ → not w and true) {λ v _ → turn true v w} (λ v _ _ → cong (turn true v w))
      λ v → constant _≡_ (turn true v w)

  -- `one` に渡す値が `true` なら、ほかの二つに渡す値は、`u` によらない。
  unused : ∀ {u u'} v w → (turn u v w one ≡ false → u ≡ u') → turn u v w ≡ turn u' v w
  unused true w e = cong (λ u → turn u true w) (e refl)
  unused false false e = cong (λ u → turn u false false) (e refl)
  unused false true _ =
    funExt λ { one → refl ; two → refl ; three → and-zeroʳ _ ∙ sym (and-zeroʳ _) }

-- `loop` も、どの関数と合わせても、値の組がちょうど一つに決まる。
-- ほかの二つに渡す値を決めるときには、`one` に返された値の代わりに、
-- `one` に `false` を渡せば返されるはずの値 `first` を使ってよい。
-- `first` は関数で決まるので、関数を決めれば、順に動かせる呼び出し側と同じになる。
-- プログラムは、関数の中身を見られないので、`first` を先に知ることができない。
loop-partner : Partner _≡_ loop
loop-partner f = exchange _≡_ (λ _ → isSetBool) f (λ o → same (o one) o) (same first)
  (ordered-partner _≡_ (λ _ → isSetBool) (turn-ordered first) f)
  where
  first = f one λ _ _ → false
  same : ∀ u o → graph _≡_ _ _ f (turn u (o two) (o three)) o →
    loop o ≡ turn first (o two) (o three)
  same u o r = unused (o two) (o three) λ e →
    r one ∙ cong (f one) (funExt₂ λ _ p → cong (turn u (o two) (o three)) p ∙ e)

module _ {L : Type} (_≤_ : L → L → Type) (≤-refl : (α : L) → α ≤ α) {I O : L → Type}
  (dI : (β : L) → Discrete (I β)) {g : AnyCaller I O} (partner : Partner _≤_ g) where

  -- `t α` を渡されたら `y α` を、そうでなければ `n α` を返す関数と合わせたときの、値の組。
  switch : (t : (β : L) → I β) (y n : (α : L) → O α) → Σ[ o ∈ ((α : L) → O α) ]
    ((α : L) → Σ[ d ∈ Dec (g o α ≡ t α) ] (o α ≡ decRec (λ _ → y α) (λ _ → n α) d))
  switch t y n = let o , says = solution in o , λ α → dI α (g o α) (t α) , says α
    where
    solution = partner (λ α i → decRec (λ _ → y α) (λ _ → n α) (dI α (i α (≤-refl α)) (t α))) .fst

  -- どの `Partner` も、`α` に渡す値を、`α` に返される値によらずに決める。
  own-unused : (α : L) (o o' : (α : L) → O α) →
    ((α' : L) → ¬ (α' ≡ α) → o α' ≡ o' α') → g o α ≡ g o' α
  own-unused α o o' same with switch (g o) o' o
  ... | s , says = go (says α)
    where
    go : _ → g o α ≡ g o' α
    go (yes p , _) = sym p ∙ cong (λ o → g o α) (funExt λ α' → at (says α'))
      where
      at : ∀ {α'} → _ → s α' ≡ o' α'
      at (yes _ , q) = q
      at (no n , q) = q ∙ same _ λ e → n (subst (λ α → g s α ≡ g o α) (sym e) p)
    go (no n , _) = ⊥.rec (n (cong (λ o → g o α) (funExt λ α' → at (says α'))))
      where
      at : ∀ {α'} → _ → s α' ≡ o α'
      at (yes p , q) = q ∙ sym (same _ λ e → n (subst (λ α → g s α ≡ g o α) e p))
      at (no _ , q) = q

-- ライフタイムが二つの場合。
module _ (_≤_ : Bool → Bool → Type) (≤-refl : (α : Bool) → α ≤ α) {I O : Bool → Type}
  (dI : (β : Bool) → Discrete (I β)) {g : AnyCaller I O} (partner : Partner _≤_ g) where

  -- 一方に渡す値は、もう一方に返される値だけで決まる。
  by-other : (α : Bool) {o o' : (α : Bool) → O α} → o (not α) ≡ o' (not α) → g o α ≡ g o' α
  by-other true e = own-unused _≤_ ≤-refl dI partner true _ _
    λ { true n → ⊥.rec (n refl) ; false _ → e }
  by-other false e = own-unused _≤_ ≤-refl dI partner false _ _
    λ { true _ → e ; false n → ⊥.rec (n refl) }

  -- どちらのライフタイムもはじめに終えることができない `Partner` はない。
  -- 渡す値がどちらも変わるなら、合わせたときに値の組が一つもない関数を作れるからである。
  two-not-stuck : ¬ Stuck g
  two-not-stuck stuck with stuck true | stuck false
  ... | p , p' , m | q , q' , n with switch _≤_ ≤-refl dI partner
      (λ { true → g p true ; false → g q false })
      (λ { true → q' true ; false → p false }) (λ { true → q true ; false → p' false })
  ... | s , says = go (says true) (says false)
    where
    go : _ → _ → ⊥
    go (yes _ , x) (yes e , _) = n (sym e ∙ by-other false x)
    go (yes e , _) (no _ , y) = m (sym e ∙ by-other true y)
    go (no e , _) (yes _ , y) = e (by-other true y)
    go (no _ , x) (no e , _) = e (by-other false x)

-- 二つのライフタイムに前後の関係がなく、返される値が真偽値なら、`Partner` は順に動かせる。
-- 渡す値がいつも同じである方をはじめに終え、返された値から、もう一方に渡す値を決める。
two-ordered : {I : Bool → Type} → ((β : Bool) → Discrete (I β)) →
  {g : AnyCaller I (λ _ → Bool)} → Partner _≡_ g → Ordered _≡_ g
two-ordered dI {g} partner = go (dI true _ _) (dI false _ _)
  where
  only : (α : Bool) {o o' : Bool → Bool} → o (not α) ≡ o' (not α) → g o α ≡ g o' α
  only = by-other _≡_ (λ _ → refl) dI partner
  Same : Bool → Type
  Same α = g (λ _ → true) α ≡ g (λ _ → false) α
  always : ∀ {α} → Same α → ∀ o → g (λ _ → true) α ≡ g o α
  always {α} e o with dichotomyBool (o (not α))
  ... | inl p = only α (sym p)
  ... | inr p = e ∙ only α (sym p)
  rest : ∀ α → Same α → ∀ o β → g (λ _ → o α) β ≡ g o β
  rest true e o true = sym (always e _) ∙ always e o
  rest true _ _ false = only false refl
  rest false _ _ true = only true refl
  rest false e o false = sym (always e _) ∙ always e o
  first : ∀ α → Same α → Ordered _≡_ g
  first α e = subst (Ordered _≡_) (funExt₂ (rest α e))
    (look α (λ β _ → g (λ _ → true) β) {λ v _ → g λ _ → v}
      (λ v _ β p → subst (λ β → g (λ _ → v) β ≡ g (λ _ → true) β) (sym p) (sym (always e _)))
      λ v → constant _≡_ (g λ _ → v))
  go : Dec (Same true) → Dec (Same false) → Ordered _≡_ g
  go (yes e) _ = first true e
  go _ (yes e) = first false e
  go (no m) (no n) = ⊥.rec (two-not-stuck _≡_ (λ _ → refl) dI partner
    λ { true → _ , _ , m ; false → _ , _ , n })
