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
-- ちょうど関数のグラフである (`determined↔graph`)。仮定は `Lifetimes.consistent-callee` と同じである。
--
-- 借用については、次のことが分かる。
-- プログラムが動くとき、呼び出したあと、ライフタイムは一つずつ終わる。
-- だから、次に終わるライフタイムに渡す値は、まだ返されていない値によらない。
-- `dynamic` は、二つのライフタイムのどちらを先に終えるかを、呼び出しで返された値を見て選ぶ。
-- 順に動かせるので、どの関数と合わせても、値の組が一つに決まる (`dynamic-partner`)。
-- `loop` も、どの関数と合わせても、値の組が一つに決まる (`loop-partner`)。
-- しかし、呼び出しのあとの三つのライフタイムのどれに渡す値も、ほかの二つに返される値によって変わる
-- (`loop-stuck`)。
-- つまり、どの関数と合わせても値が決まるからといって、プログラムを順に動かせるとは限らない。
-- 呼び出しのあとのライフタイムが二つで、前後の関係がなく、渡す値の等しさが決定できるなら、
-- `loop` のようなことは起こらない (`two-not-stuck`)。
-- さらに、返される値が真偽値なら、`Partner` はどれも順に動かせる (`two-ordered`)。
--
-- ライフタイムに前後の関係がないときの `Partner` は、物理で process function と呼ばれている。
-- その場合の `later-unused` と、二つのときの結果も知られている (Baumeler ほか 2019)。
-- `loop` から呼び出した時点を除いたものは、Araújo と Feix が見つけた例である (Baumeler と Wolf 2016)。
module SankhataTheory.Partner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelRespectEquiv)
open import Cubical.Functions.FunExtEquiv using (funExt₂)
open import Cubical.Data.Bool using
  (Bool; true; false; not; _and_; isSetBool; true≢false; and-zeroʳ; notnot; _≟_)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; Σ-cong-equiv-snd)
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

  -- `S` のどのライフタイムに渡す値も、`S` に返される値によって変わる。
  StuckIn : (L → Type) → AnyCaller I O → Type
  StuckIn S g = (β : L) → S β → Σ[ o ∈ ((α : L) → O α) ] Σ[ o' ∈ ((α : L) → O α) ]
    ((α : L) → ¬ S α → o α ≡ o' α) × (¬ (g o β ≡ g o' β))

  -- `S` の外に返された値を `c` に決めても、`S` のどのライフタイムに渡す値も、
  -- `S` に返される値によって変わる。
  -- だから、`S` のほかをすべて終えて `c` を返されたあと、`S` のどれも、次に終えることができない。
  Stuck : (L → Type) → ((α : L) → O α) → AnyCaller I O → Type
  Stuck S c g = (β : L) → S β → Σ[ o ∈ ((α : L) → O α) ] Σ[ o' ∈ ((α : L) → O α) ]
    ((α : L) → ¬ S α → (o α ≡ c α) × (o' α ≡ c α)) × (¬ (g o β ≡ g o' β))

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

    -- `α` までに渡す値を先に決めておき、`α` に返された値によって選んだ `Partner` を続けたものは、
    -- `Partner` である。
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

  -- 関数のグラフは、どの `Partner` と合わせても、値の組をちょうど一つに決める。
  graph→determined : {R : ((β : L) → I β) → ((α : L) → O α) → Type} →
    IsGraph R → ∀ g → Partner g → Determined R g
  graph→determined (f , e) g p =
    isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd λ o → invEquiv (e (g o) o)) (p f)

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
      λ graph g p → graph→determined graph g (upper p)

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

    -- 順に動かせるなら、`S` のほかをすべて終えたところで止まることはない。止まるなら、`S` は空である。
    ordered-not-stuck : {S : L → Type} → ((α : L) → Dec (S α)) → (c : (α : L) → O α) →
      {g : AnyCaller I O} → Ordered g → Stuck S c g → ∀ β → ¬ S β
    ordered-not-stuck _ _ (fixed k) stuck = fixed-not-stuck k λ β s →
      let o , o' , out , differ = stuck β s
      in o , o' , (λ α n → out α n .fst ∙ sym (out α n .snd)) , differ
    ordered-not-stuck dS c (look α i {h} early later) stuck with dS α
    ... | yes s = let o , o' , _ , differ = stuck α s in
      ⊥.rec (differ (early _ o α (≤-refl α) ∙ sym (early _ o' α (≤-refl α))))
    ... | no n = ordered-not-stuck dS c (later (c α)) λ β s →
      let o , o' , out , differ = stuck β s
      in o , o' , out , λ e → differ (cong (λ v → h v o β) (out α n .fst) ∙ e ∙
        cong (λ v → h v o' β) (sym (out α n .snd)))

  module _ (_≤?_ : (β α : L) → Dec (β ≤ α)) {g : AnyCaller I O} (partner : Partner g) where

    -- どの `Partner` も、`β` に渡す値を、`β` 以後のどのライフタイムに返される値にもよらずに決める。
    later-unused : (β : L) → Discrete (I β) → (o o' : (α : L) → O α) →
      ((α : L) → ¬ (β ≤ α) → o α ≡ o' α) → g o β ≡ g o' β
    later-unused β dI o o' same =
      go given (funExt λ α → partner f .fst .snd α ∙ agree α given (β ≤? α))
      where
      pick : {A : Type} → Dec A → (α : L) → O α
      pick = decRec (λ _ → o') (λ _ → o)
      -- `β` に `g o β` を渡されたら `o'` を、そうでなければ `o` を返す。
      f : Callee _≤_ I O
      f α i = decRec (λ p → pick (dI (i β p) (g o β)) α) (λ _ → o α) (β ≤? α)
      s = partner f .fst .fst
      given = dI (g s β) (g o β)
      agree : {A : Type} (α : L) (d : Dec A) (e : Dec (β ≤ α)) →
        decRec (λ _ → pick d α) (λ _ → o α) e ≡ pick d α
      agree _ _ (yes _) = refl
      agree α (yes _) (no n) = same α n
      agree _ (no _) (no _) = refl
      go : (d : Dec (g s β ≡ g o β)) → s ≡ pick d → g o β ≡ g o' β
      go (yes e) q = sym e ∙ cong (λ o → g o β) q
      go (no n) q = ⊥.rec (n (cong (λ o → g o β) q))

-- 呼び出した時点 `now` と、そのあとに終わるライフタイム `at l`。
data Call (L : Type) : Type where
  now : Call L
  at : L → Call L

-- `now` は、どれよりも前にある。ほかに前後の関係はない。
data _⊑_ {L : Type} : Call L → Call L → Type where
  called : ∀ {α} → now ⊑ α
  itself : ∀ {α} → α ⊑ α

module _ {L : Type} where

  -- 呼び出しのあとに終わるライフタイムの全体。
  Later : Call L → Type
  Later now = ⊥
  Later (at _) = Unit

  later? : (α : Call L) → Dec (Later α)
  later? now = no λ x → x
  later? (at _) = yes tt

  -- 呼び出しで `c` を、そのあとに `r` を返す。
  returned : Bool → (L → Bool) → Call L → Bool
  returned c r now = c
  returned c r (at l) = r l

  -- 呼び出しで返された値は、どちらの組でも `c` と同じである。
  outside : {c : Call L → Bool} (r r' : L → Bool) →
    ∀ α → ¬ Later α → (returned (c now) r α ≡ c α) × (returned (c now) r' α ≡ c α)
  outside _ _ now _ = refl , refl
  outside _ _ (at _) n = ⊥.rec (n tt)

private
  -- `at v` に渡す値は `true` で、もう一方に渡す値は `w` である。
  step : Bool → Bool → Call Bool → Bool
  step _ _ now = true
  step true w (at true) = true
  step true w (at false) = w
  step false w (at true) = w
  step false w (at false) = true

  step-first : ∀ v w → step v w (at v) ≡ true
  step-first true _ = refl
  step-first false _ = refl

-- 呼び出しで返された値 `v` を見て、`at v` を先に終えるプログラム。
-- 先の方には `true` を渡し、後の方には、先の方に返された値を渡す。
dynamic : (Call Bool → Bool) → Call Bool → Bool
dynamic o = step (o now) (o (at (o now)))

-- `dynamic` は、順に動かせる。
dynamic-ordered : Ordered _⊑_ dynamic
dynamic-ordered = look now (λ _ _ → true) {λ v o → step v (o (at v))}
  (λ { _ _ _ called → refl ; _ _ _ itself → refl }) λ v →
    look (at v) (λ _ _ → true) {λ w _ → step v w}
      (λ { _ _ _ called → refl ; w _ _ itself → step-first v w }) λ w → constant _⊑_ (step v w)

-- だから、どの関数と合わせても、値の組がちょうど一つに決まる。
dynamic-partner : Partner _⊑_ dynamic
dynamic-partner = ordered-partner _⊑_ (λ _ → isSetBool) dynamic-ordered

-- `dynamic` は、`Caller` ではない。二つの順を、値を見ずに決めておくことはできない。
dynamic-not-fixed : (k : Caller _⊑_ (λ _ → Bool) (λ _ → Bool)) → ¬ (giveAll _⊑_ k ≡ dynamic)
dynamic-not-fixed k e =
  fixed-not-stuck _⊑_ (λ _ → itself) k (subst (StuckIn Later) (sym e) stuck) (at true) tt
  where
  same : (v : Bool) (α : Call Bool) → ¬ Later α →
    returned v (λ _ → true) α ≡ returned v (λ _ → false) α
  same v now _ = refl
  same v (at _) n = ⊥.rec (n tt)
  stuck : StuckIn Later dynamic
  stuck (at true) _ = _ , _ , same false , true≢false
  stuck (at false) _ = _ , _ , same true , true≢false

-- 呼び出しのあとに終わる三つのライフタイム。
data Three : Type where
  one two three : Three

private
  -- `one`、`two`、`three` に返された値が `u`、`v`、`w` のときに渡す値。
  turn : Bool → Bool → Bool → Call Three → Bool
  turn u v w now = true
  turn u v w (at one) = not v and w
  turn u v w (at two) = not w and u
  turn u v w (at three) = not u and v

-- 呼び出しのあとのどのライフタイムに渡す値も、ほかの二つに返された値から決める呼び出し側。
loop : (Call Three → Bool) → Call Three → Bool
loop o = turn (o (at one)) (o (at two)) (o (at three))

-- `loop` では、呼び出しで何を返されても、次に終えることのできるライフタイムがない。
loop-stuck : ∀ c → Stuck Later c loop
loop-stuck c = λ where
    (at one) _ → _ , _ , outside (only three) (λ _ → false) , true≢false
    (at two) _ → _ , _ , outside (only one) (λ _ → false) , true≢false
    (at three) _ → _ , _ , outside (only two) (λ _ → false) , true≢false
  where
  only : Three → Three → Bool
  only one one = true
  only two two = true
  only three three = true
  only _ _ = false

-- だから、順に動かせない。
loop-not-ordered : ¬ Ordered _⊑_ loop
loop-not-ordered ordered =
  ordered-not-stuck _⊑_ (λ _ → itself) later? (λ _ → false) ordered (loop-stuck _) (at one) tt

private
  -- 呼び出しでは `true` を、そのあとに終えるライフタイムには `x` を渡す。
  given : Bool → {α : Call Three} (β : Call Three) → β ⊑ α → Bool
  given _ now _ = true
  given x (at _) _ = x

  -- `u` が先に分かっていれば、順に動かせる。
  -- `u` が `false` なら `two` を、`true` なら `three` を先に終える。
  turn-ordered : ∀ u → Ordered _⊑_ λ (o : Call Three → Bool) → turn u (o (at two)) (o (at three))
  turn-ordered false = look (at two) (given false) {λ v o → turn false v (o (at three))}
    (λ { _ _ now _ → refl ; _ _ _ itself → and-zeroʳ _ })
    λ v → look (at three) (given v) {λ w _ → turn false v w}
      (λ { _ _ now _ → refl ; _ _ _ itself → refl }) λ w → constant _⊑_ (turn false v w)
  turn-ordered true = look (at three) (given false) {λ w o → turn true (o (at two)) w}
    (λ { _ _ now _ → refl ; _ _ _ itself → refl })
    λ w → look (at two) (given (not w and true)) {λ v _ → turn true v w}
      (λ { _ _ now _ → refl ; _ _ _ itself → refl }) λ v → constant _⊑_ (turn true v w)

  -- `one` に渡す値が `true` なら、ほかに渡す値は、`u` によらない。
  unused : ∀ {u u'} v w → (turn u v w (at one) ≡ false → u ≡ u') → turn u v w ≡ turn u' v w
  unused true w e = cong (λ u → turn u true w) (e refl)
  unused false false e = cong (λ u → turn u false false) (e refl)
  unused false true _ = funExt λ where
    now → refl
    (at one) → refl
    (at two) → refl
    (at three) → and-zeroʳ _ ∙ sym (and-zeroʳ _)

-- `loop` も、どの関数と合わせても、値の組がちょうど一つに決まる。
-- ほかの二つに渡す値を決めるときには、`one` に返された値の代わりに、
-- `one` に `false` を渡せば返されるはずの値 `first` を使ってよい。
-- `first` は関数で決まるので、関数を決めれば、順に動かせる呼び出し側と同じになる。
-- プログラムは、関数の中身を見られないので、`first` を先に知ることができない。
loop-partner : Partner _⊑_ loop
loop-partner f = exchange _⊑_ (λ _ → isSetBool) f (λ o → same (o (at one)) o) (same first)
  (ordered-partner _⊑_ (λ _ → isSetBool) (turn-ordered first) f)
  where
  first = f (at one) (given false)
  same : ∀ u o → graph _⊑_ _ _ f (turn u (o (at two)) (o (at three))) o →
    loop o ≡ turn first (o (at two)) (o (at three))
  same u o r = unused (o (at two)) (o (at three)) λ e →
    r (at one) ∙ cong (f (at one)) (funExt₂ λ { now _ → refl ; _ itself → e })

-- 呼び出しのあとのライフタイムが二つの場合。
private
  -- 二つのうちの `l` と、もう一方 `not l` とについて言えばよい。
  both : (P : Bool → Type) (l : Bool) → P l → P (not l) → ∀ l' → P l'
  both _ true p _ true = p
  both _ true _ q false = q
  both _ false _ q true = q
  both _ false p _ false = p

  _⊑?_ : (β α : Call Bool) → Dec (β ⊑ α)
  now ⊑? _ = yes called
  at _ ⊑? now = no λ ()
  at l ⊑? at l' with l ≟ l'
  ... | yes e = yes (subst (λ l' → at l ⊑ at l') e itself)
  ... | no n = no λ { itself → n refl }

module _ {I O : Call Bool → Type} (dI : (β : Call Bool) → Discrete (I β)) {g : AnyCaller I O}
  (partner : Partner _⊑_ g) where

  -- `l` に渡す値は、呼び出しと、もう一方とに返される値だけで決まる。
  by-other : (l : Bool) {o o' : (α : Call Bool) → O α} → o now ≡ o' now →
    o (at (not l)) ≡ o' (at (not l)) → g o (at l) ≡ g o' (at l)
  by-other l {o} {o'} e e' = later-unused _⊑_ _⊑?_ partner (at l) (dI (at l)) o o' λ where
    now _ → e
    (at l') → both (λ l' → ¬ (at l ⊑ at l') → o (at l') ≡ o' (at l')) l
      (λ n → ⊥.rec (n itself)) (λ _ → e') l'

  -- 呼び出しで何を返されても、二つのどちらかは、次に終えることができる。
  -- どちらに渡す値も変わるなら、合わせたときに値の組が一つもない関数を作れるからである。
  two-not-stuck : ∀ c → ¬ Stuck Later c g
  two-not-stuck c stuck with stuck (at true) tt | stuck (at false) tt
  ... | p , p' , out , m | q , q' , out' , n =
    go (dI _ _ _) (dI _ _ _) (says (at true)) (says (at false))
    where
    f : Callee _⊑_ I O
    f now _ = c now
    f (at true) i =
      decRec (λ _ → q' (at true)) (λ _ → q (at true)) (dI _ (i _ itself) (g p (at true)))
    f (at false) i =
      decRec (λ _ → p (at false)) (λ _ → p' (at false)) (dI _ (i _ itself) (g q (at false)))
    s = partner f .fst .fst
    says = partner f .fst .snd
    go : (d : Dec (g s (at true) ≡ g p (at true))) (d' : Dec (g s (at false) ≡ g q (at false))) →
      s (at true) ≡ decRec (λ _ → q' (at true)) (λ _ → q (at true)) d →
      s (at false) ≡ decRec (λ _ → p (at false)) (λ _ → p' (at false)) d' → ⊥
    go (yes _) (yes e) x _ =
      n (sym e ∙ by-other false {s} {q'} (says now ∙ sym (out' now (λ x → x) .snd)) x)
    go (yes e) (no _) _ y =
      m (sym e ∙ by-other true {s} {p'} (says now ∙ sym (out now (λ x → x) .snd)) y)
    go (no k) (yes _) _ y = k (by-other true {s} {p} (says now ∙ sym (out now (λ x → x) .fst)) y)
    go (no _) (no k) x _ = k (by-other false {s} {q} (says now ∙ sym (out' now (λ x → x) .fst)) x)

-- 返される値が真偽値なら、`Partner` は順に動かせる。
-- 呼び出しで返された値ごとに、渡す値がいつも同じである方を先に終え、
-- そこで返された値から、もう一方に渡す値を決める。
two-ordered : {I : Call Bool → Type} → ((β : Call Bool) → Discrete (I β)) →
  {g : AnyCaller I (λ _ → Bool)} → Partner _⊑_ g → Ordered _⊑_ g
two-ordered dI {g} partner = subst (Ordered _⊑_) (funExt₂ whole)
  (look now (λ β _ → g (always true true) β) {λ c o → g (always c (o (at (first c))))}
    (λ { _ _ _ called → call _ _ ; _ _ _ itself → call _ _ })
    λ c → look (at (first c)) (λ β _ → g (always c true) β) {λ v _ → g (always c v)}
      (λ { _ _ _ called → call _ _ ; v _ _ itself → same c v })
      λ v → constant _⊑_ (g (always c v)))
  where
  always : Bool → Bool → Call Bool → Bool
  always c v = returned c λ _ → v
  call : ∀ o o' → g o now ≡ g o' now
  call o o' = later-unused _⊑_ _⊑?_ partner now (dI now) o o' λ _ n → ⊥.rec (n called)
  Same : Bool → Bool → Type
  Same c l = g (always c true) (at l) ≡ g (always c false) (at l)
  choose : ∀ c → Σ[ l ∈ Bool ] Same c l
  choose c = go (dI _ _ _) (dI _ _ _)
    where
    go : Dec (Same c true) → Dec (Same c false) → Σ[ l ∈ Bool ] Same c l
    go (yes e) _ = true , e
    go _ (yes e) = false , e
    go (no m) (no n) = ⊥.rec (two-not-stuck dI partner (λ _ → c) λ where
      (at true) _ → always c true , always c false , outside _ _ , m
      (at false) _ → always c true , always c false , outside _ _ , n)
  -- 呼び出しで `c` を返されたとき、先に終える方。
  first : Bool → Bool
  first c = choose c .fst
  same : ∀ c v → g (always c v) (at (first c)) ≡ g (always c true) (at (first c))
  same _ true = refl
  same c false = sym (choose c .snd)
  whole : ∀ o β → g (always (o now) (o (at (first (o now))))) β ≡ g o β
  whole o now = call _ _
  whole o (at l) = both (λ l → g (always (o now) (o (at k))) (at l) ≡ g o (at l)) k
    (same _ _ ∙ sym (same _ _) ∙
      by-other dI partner k {always (o now) (o (at (not k)))} {o} refl refl)
    (by-other dI partner (not k) {always (o now) (o (at k))} {o} refl
      (cong (λ l → o (at l)) (sym (notnot k)))) l
    where
    k = first (o now)
