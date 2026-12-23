-- ヒープの断片
--
-- ヒープの断片は、アドレスから領域の中身への部分写像である。
-- 領域の中身の型 `A` を引数にとるので、ここの定義と補題は、対象言語にも機械の値の形にも依存しない。
-- 断片は関数なので、断片どうしの等しさは、道の型の関数外延性 `funExt` で示す。
module SankhataTheory.Heap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Maybe using (Maybe; nothing; just; ¬just≡nothing; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; <≤-trans; <→≢; splitℕ-<)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no; decRec)

private variable
  A : Type

-- 左を優先する合併。
orElse : Maybe A → Maybe A → Maybe A
orElse (just w) _ = just w
orElse nothing y = y

orElse-nothing : (x : Maybe A) → orElse x nothing ≡ x
orElse-nothing nothing = refl
orElse-nothing (just _) = refl

orElse-assoc : (x y z : Maybe A) → orElse (orElse x y) z ≡ orElse x (orElse y z)
orElse-assoc nothing _ _ = refl
orElse-assoc (just _) _ _ = refl

orElse-comm : (x y : Maybe A) → (x ≡ nothing) ⊎ (y ≡ nothing) → orElse x y ≡ orElse y x
orElse-comm nothing y _ = sym (orElse-nothing y)
orElse-comm (just _) nothing _ = refl
orElse-comm (just _) (just _) (inl e) = ⊥.rec (¬just≡nothing e)
orElse-comm (just _) (just _) (inr e) = ⊥.rec (¬just≡nothing e)

-- 左が同じ合併は、右が左と重ならなければ、右どうしが等しい。
orElse-cancel : (o : Maybe A) {x y : Maybe A} → (o ≡ nothing) ⊎ (x ≡ nothing) →
  (o ≡ nothing) ⊎ (y ≡ nothing) → orElse o x ≡ orElse o y → x ≡ y
orElse-cancel nothing _ _ e = e
orElse-cancel (just _) (inr e₁) (inr e₂) _ = e₁ ∙ sym e₂
orElse-cancel (just _) (inl e₁) _ _ = ⊥.rec (¬just≡nothing e₁)
orElse-cancel (just _) (inr _) (inl e₂) _ = ⊥.rec (¬just≡nothing e₂)

orElse≡nothing : (x y : Maybe A) → orElse x y ≡ nothing → (x ≡ nothing) × (y ≡ nothing)
orElse≡nothing nothing _ e = refl , e
orElse≡nothing (just _) _ e = ⊥.rec (¬just≡nothing e)

orElse≡just : (x y : Maybe A) {w : A} → orElse x y ≡ just w → (x ≡ just w) ⊎ (y ≡ just w)
orElse≡just nothing _ e = inr e
orElse≡just (just _) _ e = inl e

-- ヒープ上の領域のアドレス。
Addr : Type
Addr = ℕ

-- ヒープ、またはその断片。
-- `h a ≡ just w` は、`h` がアドレス `a` の領域を持ち、その中身が `w` であることを表す。
Heap : Type → Type
Heap A = Addr → Maybe A

private variable
  h h₁ h₂ f f₁ f₂ H : Heap A
  a n m : Addr
  w w₁ w₂ : A

-- 空の断片。
∅ : Heap A
∅ _ = nothing

infixl 6 _∪_

-- 断片の合併。交わらない断片に使う。交わるときは左を優先する。
_∪_ : Heap A → Heap A → Heap A
(h₁ ∪ h₂) a = orElse (h₁ a) (h₂ a)

-- アドレス `a` の領域の中身を `w` にする。
insert : Heap A → Addr → A → Heap A
insert h a w b = decRec (λ _ → just w) (λ _ → h b) (discreteℕ a b)

-- アドレス `a` の領域を取り除く。
erase : Heap A → Addr → Heap A
erase h a b = decRec (λ _ → nothing) (λ _ → h b) (discreteℕ a b)

-- 領域を一つだけ持つ断片。
single : Addr → A → Heap A
single a w = insert ∅ a w

-- 二つの断片が交わらない。同じアドレスの領域を両方が持つことはない。
Disjoint : Heap A → Heap A → Type
Disjoint h₁ h₂ = ∀ a → (h₁ a ≡ nothing) ⊎ (h₂ a ≡ nothing)

-- `h` は、`n` 以上のアドレスの領域を持たない。
Fresh : Heap A → Addr → Type
Fresh h n = ∀ a → n ≤ a → h a ≡ nothing

infix 4 _⊆_

-- 断片 `h₁` は `h₂` の一部である。`h₁` の領域はどれも、同じ中身で `h₂` にある。
_⊆_ : Heap A → Heap A → Type
h₁ ⊆ h₂ = ∀ a w → h₁ a ≡ just w → h₂ a ≡ just w

insert-same : (h : Heap A) (a : Addr) (w : A) → insert h a w a ≡ just w
insert-same h a w with discreteℕ a a
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)

insert-diff : {a b : Addr} (h : Heap A) (w : A) → ¬ a ≡ b → insert h a w b ≡ h b
insert-diff {a = a} {b} h w ne with discreteℕ a b
... | yes e = ⊥.rec (ne e)
... | no _ = refl

erase-same : (h : Heap A) (a : Addr) → erase h a a ≡ nothing
erase-same h a with discreteℕ a a
... | yes _ = refl
... | no ne = ⊥.rec (ne refl)

erase-diff : {a b : Addr} (h : Heap A) → ¬ a ≡ b → erase h a b ≡ h b
erase-diff {a = a} {b} h ne with discreteℕ a b
... | yes e = ⊥.rec (ne e)
... | no _ = refl

-- アドレス `a` に領域がある断片は、その領域と残りとの合併である。
-- 残り `k` は、`a` のほかのアドレスで `h` に等しければよい。
take-cell : {h k : Heap A} → h a ≡ just w → (∀ b → ¬ a ≡ b → k b ≡ h b) → h ≡ single a w ∪ k
take-cell {a = a} {w = w} {h} {k} e hk = funExt go
  where
  go : ∀ b → h b ≡ (single a w ∪ k) b
  go b with discreteℕ a b
  ... | yes q = cong h (sym q) ∙ e
  ... | no ne = sym (hk b ne)

single-same : (a : Addr) (w : A) → single a w a ≡ just w
single-same = insert-same ∅

single-diff : {a b : Addr} (w : A) → ¬ a ≡ b → single a w b ≡ nothing
single-diff = insert-diff ∅

disjoint-sym : Disjoint h₁ h₂ → Disjoint h₂ h₁
disjoint-sym d a with d a
... | inl e = inr e
... | inr e = inl e

-- 交わらない二つの断片が、同じアドレスに領域を持つことはない。
disjoint-absurd : Disjoint h₁ h₂ → h₁ a ≡ just w₁ → h₂ a ≡ just w₂ → ⊥
disjoint-absurd {a = a} d e₁ e₂ with d a
... | inl e = ¬nothing≡just (sym e ∙ e₁)
... | inr e = ¬nothing≡just (sym e ∙ e₂)

disjoint-empty-left : (h : Heap A) → Disjoint ∅ h
disjoint-empty-left _ _ = inl refl

disjoint-empty-right : (h : Heap A) → Disjoint h ∅
disjoint-empty-right _ _ = inr refl

disjoint-union-left : Disjoint h₁ f → Disjoint h₂ f → Disjoint (h₁ ∪ h₂) f
disjoint-union-left d₁ d₂ a with d₁ a | d₂ a
... | inl e₁ | inl e₂ = inl (cong₂ orElse e₁ e₂)
... | inl _ | inr e = inr e
... | inr e | _ = inr e

disjoint-union-left-inv : Disjoint (h₁ ∪ h₂) f → Disjoint h₁ f × Disjoint h₂ f
disjoint-union-left-inv {h₁ = h₁} {h₂} d = (λ a → go₁ a (d a)) , (λ a → go₂ a (d a))
  where
  go₁ : ∀ a → ((h₁ ∪ h₂) a ≡ nothing) ⊎ (_ ≡ nothing) → (h₁ a ≡ nothing) ⊎ (_ ≡ nothing)
  go₁ a (inl e) = inl (orElse≡nothing (h₁ a) (h₂ a) e .fst)
  go₁ a (inr e) = inr e
  go₂ : ∀ a → ((h₁ ∪ h₂) a ≡ nothing) ⊎ (_ ≡ nothing) → (h₂ a ≡ nothing) ⊎ (_ ≡ nothing)
  go₂ a (inl e) = inl (orElse≡nothing (h₁ a) (h₂ a) e .snd)
  go₂ a (inr e) = inr e

disjoint-union-right : Disjoint h f₁ → Disjoint h f₂ → Disjoint h (f₁ ∪ f₂)
disjoint-union-right d₁ d₂ = disjoint-sym (disjoint-union-left (disjoint-sym d₁) (disjoint-sym d₂))

disjoint-union-right-inv : Disjoint h (f₁ ∪ f₂) → Disjoint h f₁ × Disjoint h f₂
disjoint-union-right-inv d =
  let d' = disjoint-union-left-inv (disjoint-sym d) in disjoint-sym (d' .fst) , disjoint-sym (d' .snd)

disjoint-single-left : h a ≡ nothing → Disjoint (single a w) h
disjoint-single-left {h = h} {a = a} e b with discreteℕ a b
... | yes ab = inr (cong h (sym ab) ∙ e)
... | no _ = inl refl

disjoint-single-left-inv : Disjoint (single a w) h → h a ≡ nothing
disjoint-single-left-inv {a = a} {w = w} d with d a
... | inl e = ⊥.rec (¬just≡nothing (sym (single-same a w) ∙ e))
... | inr e = e

-- `∅ ∪ h` は、定義を開くと `h` になる。
empty-union : (h : Heap A) → ∅ ∪ h ≡ h
empty-union _ = refl

union-empty : (h : Heap A) → h ∪ ∅ ≡ h
union-empty h = funExt λ a → orElse-nothing (h a)

union-assoc : (h₁ h₂ h₃ : Heap A) → (h₁ ∪ h₂) ∪ h₃ ≡ h₁ ∪ (h₂ ∪ h₃)
union-assoc h₁ h₂ h₃ = funExt λ a → orElse-assoc (h₁ a) (h₂ a) (h₃ a)

union-comm : Disjoint h₁ h₂ → h₁ ∪ h₂ ≡ h₂ ∪ h₁
union-comm {h₁ = h₁} {h₂} d = funExt λ a → orElse-comm (h₁ a) (h₂ a) (d a)

-- 交わらない断片の合併は、打ち消せる。
union-cancel : Disjoint h h₁ → Disjoint h h₂ → h ∪ h₁ ≡ h ∪ h₂ → h₁ ≡ h₂
union-cancel {h = h} d₁ d₂ e = funExt λ a → orElse-cancel (h a) (d₁ a) (d₂ a) λ i → e i a

union-cancel-right : Disjoint h₁ h → Disjoint h₂ h → h₁ ∪ h ≡ h₂ ∪ h → h₁ ≡ h₂
union-cancel-right d₁ d₂ e =
  union-cancel (disjoint-sym d₁) (disjoint-sym d₂) (sym (union-comm d₁) ∙ e ∙ union-comm d₂)

-- 確保は、領域を一つだけ持つ断片との合併である。
insert≡single-union : (h : Heap A) (a : Addr) (w : A) → insert h a w ≡ single a w ∪ h
insert≡single-union h a w = funExt go
  where
  go : ∀ b → insert h a w b ≡ (single a w ∪ h) b
  go b with discreteℕ a b
  ... | yes _ = refl
  ... | no _ = refl

-- 解放は、領域を一つだけ持つ断片を取り除く。
erase-single-union : Disjoint (single a w) h → erase (single a w ∪ h) a ≡ h
erase-single-union {a = a} {w = w} {h = h} d = funExt go
  where
  go : ∀ b → erase (single a w ∪ h) a b ≡ h b
  go b with discreteℕ a b
  ... | yes ab = sym (cong h (sym ab) ∙ disjoint-single-left-inv d)
  ... | no _ = refl

-- その場での書き換えは、領域を一つだけ持つ断片の中身を取り替える。
insert-single-union : (a : Addr) (w w' : A) (h : Heap A) →
  insert (single a w ∪ h) a w' ≡ single a w' ∪ h
insert-single-union a w w' h = funExt go
  where
  go : ∀ b → insert (single a w ∪ h) a w' b ≡ (single a w' ∪ h) b
  go b with discreteℕ a b
  ... | yes _ = refl
  ... | no _ = refl

fresh-empty : (n : Addr) → Fresh (∅ {A = A}) n
fresh-empty _ _ _ = refl

fresh-union : Fresh h₁ n → Fresh h₂ n → Fresh (h₁ ∪ h₂) n
fresh-union F₁ F₂ a le = cong₂ orElse (F₁ a le) (F₂ a le)

fresh-union-inv : Fresh (h₁ ∪ h₂) n → Fresh h₁ n × Fresh h₂ n
fresh-union-inv {h₁ = h₁} {h₂} F =
  (λ a le → orElse≡nothing (h₁ a) (h₂ a) (F a le) .fst) ,
  (λ a le → orElse≡nothing (h₁ a) (h₂ a) (F a le) .snd)

fresh-single : a < n → Fresh (single a w) n
fresh-single lt b le = single-diff _ (<→≢ (<≤-trans lt le))

fresh-single-inv : Fresh (single a w) n → a < n
fresh-single-inv {a = a} {w = w} {n = n} F with splitℕ-< a n
... | inl lt = lt
... | inr le = ⊥.rec (¬just≡nothing (sym (single-same a w) ∙ F a le))

fresh-mono : Fresh h n → n ≤ m → Fresh h m
fresh-mono F le a le' = F a (≤-trans le le')

-- `n` 以上のアドレスを使わない断片の領域は、どれも `n` より前にある。
fresh-lt : Fresh h n → h a ≡ just w → a < n
fresh-lt {n = n} {a = a} F e with splitℕ-< a n
... | inl lt = lt
... | inr le = ⊥.rec (¬nothing≡just (sym (F a le) ∙ e))

subset-refl : (h : Heap A) → h ⊆ h
subset-refl _ _ _ e = e

subset-trans : h₁ ⊆ h₂ → h₂ ⊆ H → h₁ ⊆ H
subset-trans s₁ s₂ a w e = s₂ a w (s₁ a w e)

-- 空の断片は、どの断片の部分でもある。
empty-subset : (h : Heap A) → ∅ ⊆ h
empty-subset _ _ _ e = ⊥.rec (¬nothing≡just e)

-- 交わらない断片の部分は、交わらない。
disjoint-subset : h₁ ⊆ h₂ → Disjoint h₂ f → Disjoint h₁ f
disjoint-subset {h₁ = h₁} {h₂ = h₂} {f = f} s d a = go (h₁ a) refl (d a)
  where
  go : (m : Maybe _) → h₁ a ≡ m → (h₂ a ≡ nothing) ⊎ (f a ≡ nothing) →
    (h₁ a ≡ nothing) ⊎ (f a ≡ nothing)
  go nothing e _ = inl e
  go (just w) e (inl n) = ⊥.rec (¬just≡nothing (sym (s a w e) ∙ n))
  go (just _) _ (inr n) = inr n

disjoint-subsets : h₁ ⊆ h₂ → f₁ ⊆ f₂ → Disjoint h₂ f₂ → Disjoint h₁ f₁
disjoint-subsets s s' d = disjoint-subset s (disjoint-sym (disjoint-subset s' (disjoint-sym d)))

subset-union-left : (h₁ h₂ : Heap A) → h₁ ⊆ h₁ ∪ h₂
subset-union-left h₁ h₂ a w e = cong (λ x → orElse x (h₂ a)) e

subset-union-right : Disjoint h₁ h₂ → h₂ ⊆ h₁ ∪ h₂
subset-union-right {h₂ = h₂} d a w e with d a
... | inl e₁ = cong (λ x → orElse x (h₂ a)) e₁ ∙ e
... | inr e₂ = ⊥.rec (¬nothing≡just (sym e₂ ∙ e))

union-subset : h₁ ⊆ H → h₂ ⊆ H → h₁ ∪ h₂ ⊆ H
union-subset {h₁ = h₁} {h₂ = h₂} s₁ s₂ a w e with orElse≡just (h₁ a) (h₂ a) e
... | inl e₁ = s₁ a w e₁
... | inr e₂ = s₂ a w e₂

union-subset-inv : Disjoint h₁ h₂ → h₁ ∪ h₂ ⊆ H → (h₁ ⊆ H) × (h₂ ⊆ H)
union-subset-inv {h₁ = h₁} {h₂} d s =
  (λ a w e → s a w (subset-union-left h₁ h₂ a w e)) ,
  (λ a w e → s a w (subset-union-right d a w e))

single-subset : H a ≡ just w → single a w ⊆ H
single-subset {H = H} {a = a} {w = w} e b w' e' with discreteℕ a b
... | yes ab = cong H (sym ab) ∙ e ∙ e'
... | no _ = ⊥.rec (¬nothing≡just e')

single-subset-inv : single a w ⊆ H → H a ≡ just w
single-subset-inv {a = a} {w = w} s = s a w (single-same a w)
