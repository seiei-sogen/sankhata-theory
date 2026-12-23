-- アドレスの付け替え
--
-- 付け替えは、二つのメモリのアドレスの間の関係 `β` である。
-- 機械の値とヒープの断片を付け替えで結び、表現関係について二つのことを示す。
-- 一つの純粋な値の二つの表現は、付け替えで移り合う (`R-iso`)。
-- 表現関係は、付け替えで保たれる (`R-transport`)。
-- ここでは機械を使わない。
--
-- 割り当て器が付け替えについて不変であること (`Renamable`) も、ここで定義する。
-- `bump` は、これを満たす (`bump-renamable`)。
-- 解放したアドレスを使い直す割り当て器には、満たすものと、満たさないものがある (`Reuse`)。
module SankhataTheory.Renaming where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just)
open import Cubical.Data.Nat using (zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; ¬m<m)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Allocator

-- アドレスの付け替え。
-- `β a b` は、一方のメモリのアドレス `a` が他方のメモリのアドレス `b` に当たることを表す。
Ren : Type₁
Ren = Addr → Addr → Type

private variable
  A B : Type
  β β' β'' β₁ β₂ : Ren
  w w' w₁ w₁' w₂ w₂' : Val
  h₁ h₂ H₁ H₂ j₁ j₂ l₁ l₂ : Heap Val
  a b p q : Addr
  τ : Ty

-- 付け替え `β'` は `β` を広げたものである。
Le : Ren → Ren → Type
Le β β' = ∀ a b → β a b → β' a b

le-refl : (β : Ren) → Le β β
le-refl _ _ _ x = x

le-trans : Le β β' → Le β' β'' → Le β β''
le-trans l l' a b x = l' a b (l a b x)

-- 付け替え `β` は部分全単射である。
-- 一つのアドレスに当たるアドレスは、どちらの向きにも高々一つである。
record Bij (β : Ren) : Type where
  field
    func : ∀ {a b b'} → β a b → β a b' → b ≡ b'
    inj : ∀ {a a' b} → β a b → β a' b → a ≡ a'

open Bij

-- 定義域も値域も交わらない二つの部分全単射の合併は、部分全単射である。
bij-or : Bij β₁ → Bij β₂ → (∀ {a b b'} → β₁ a b → β₂ a b' → ⊥) →
  (∀ {a a' b} → β₁ a b → β₂ a' b → ⊥) → Bij (λ a b → β₁ a b ⊎ β₂ a b)
bij-or b₁ b₂ hdom hran .func (inl x) (inl y) = b₁ .func x y
bij-or b₁ b₂ hdom hran .func (inl x) (inr y) = ⊥.rec (hdom x y)
bij-or b₁ b₂ hdom hran .func (inr x) (inl y) = ⊥.rec (hdom y x)
bij-or b₁ b₂ hdom hran .func (inr x) (inr y) = b₂ .func x y
bij-or b₁ b₂ hdom hran .inj (inl x) (inl y) = b₁ .inj x y
bij-or b₁ b₂ hdom hran .inj (inl x) (inr y) = ⊥.rec (hran x y)
bij-or b₁ b₂ hdom hran .inj (inr x) (inl y) = ⊥.rec (hran y x)
bij-or b₁ b₂ hdom hran .inj (inr x) (inr y) = b₂ .inj x y

-- アドレスを一つずつ結ぶ付け替えは、部分全単射である。
bij-single : (p q : Addr) → Bij (λ a b → (a ≡ p) × (b ≡ q))
bij-single p q .func x y = x .snd ∙ sym (y .snd)
bij-single p q .inj x y = x .fst ∙ sym (y .fst)

-- 付け替え `β` に、アドレス `p` と `q` の組を足す。
link : Ren → Addr → Addr → Ren
link β p q a b = β a b ⊎ ((a ≡ p) × (b ≡ q))

-- `p` も `q` も `β` に現れなければ、組を足しても部分全単射のままである。
bij-link : Bij β → (∀ {b} → ¬ β p b) → (∀ {a} → ¬ β a q) → Bij (link β p q)
bij-link {β = β} {p = p} {q = q} hb hp hq =
  bij-or hb (bij-single p q) (λ h e → hp (subst (λ a → β a _) (e .fst) h))
    (λ h e → hq (subst (β _) (e .snd) h))

-- 機械の値 `w₁` と `w₂` は、アドレスを `β` で付け替えると移り合う。機械整数は等しい。
data ValRel (β : Ren) : Val → Val → Type where
  int : ∀ {n} → ValRel β (int n) (int n)
  pair : ValRel β w₁ w₁' → ValRel β w₂ w₂' → ValRel β (pair w₁ w₂) (pair w₁' w₂')
  inl : ValRel β w w' → ValRel β (inl w) (inl w')
  inr : ValRel β w w' → ValRel β (inr w) (inr w')
  addr : ∀ {a b} → β a b → ValRel β (addr a) (addr b)

ValRel-mono : ValRel β w w' → Le β β' → ValRel β' w w'
ValRel-mono int _ = int
ValRel-mono (pair h₁ h₂) l = pair (ValRel-mono h₁ l) (ValRel-mono h₂ l)
ValRel-mono (inl h) l = inl (ValRel-mono h l)
ValRel-mono (inr h) l = inr (ValRel-mono h l)
ValRel-mono (addr h) l = addr (l _ _ h)

-- どのアドレスも自分自身に結ぶ付け替えでは、どの値も自分自身に移る。
ValRel-refl : (∀ a → β a a) → (w : Val) → ValRel β w w
ValRel-refl r (int _) = int
ValRel-refl r (pair w₁ w₂) = pair (ValRel-refl r w₁) (ValRel-refl r w₂)
ValRel-refl r (inl w) = inl (ValRel-refl r w)
ValRel-refl r (inr w) = inr (ValRel-refl r w)
ValRel-refl r (addr a) = addr (r a)

-- 二つの部分的な値は、ともに無いか、ともにあって `r` で対応する。
MaybeRel : (A → B → Type) → Maybe A → Maybe B → Type
MaybeRel r (just a) (just b) = r a b
MaybeRel r nothing nothing = Unit
MaybeRel r (just _) nothing = ⊥
MaybeRel r nothing (just _) = ⊥

MaybeRel-mono : {r s : A → B → Type} (o₁ : Maybe A) (o₂ : Maybe B) → (∀ {a b} → r a b → s a b) →
  MaybeRel r o₁ o₂ → MaybeRel s o₁ o₂
MaybeRel-mono (just _) (just _) f x = f x
MaybeRel-mono nothing nothing _ _ = tt
MaybeRel-mono (just _) nothing _ ()
MaybeRel-mono nothing (just _) _ ()

-- 左にある値には、右にも対応する値がある。
MaybeRel-just : {r : A → B → Type} (o₁ : Maybe A) (o₂ : Maybe B) {a : A} → o₁ ≡ just a →
  MaybeRel r o₁ o₂ → Σ[ b ∈ B ] (o₂ ≡ just b) × r a b
MaybeRel-just {r = r} (just _) (just b) e x = b , refl , subst (λ a → r a b) (just-inj _ _ e) x
MaybeRel-just nothing nothing e _ = ⊥.rec (¬nothing≡just e)
MaybeRel-just (just _) nothing _ ()
MaybeRel-just nothing (just _) _ ()

-- 移り合う二つの値では、同じ成分どうしが移り合い、成分を移り合う値に取り替えても移り合う。
FocusRel : Ren → (Val × (Val → Val)) → (Val × (Val → Val)) → Type
FocusRel β (w , k) (w' , k') = ValRel β w w' × (∀ {x x'} → ValRel β x x' → ValRel β (k x) (k' x'))

focus-rel : (δ : Dir) → ValRel β w w' → MaybeRel (FocusRel β) (focus w δ) (focus w' δ)
focus-rel π₁ (pair h₁ h₂) = h₁ , λ h → pair h h₂
focus-rel π₂ (pair h₁ h₂) = h₂ , pair h₁
focus-rel ι₁ (inl h) = h , inl
focus-rel ι₂ (inr h) = h , inr
focus-rel ι₁ (pair _ _) = tt
focus-rel ι₂ (pair _ _) = tt
focus-rel π₁ (inl _) = tt
focus-rel π₂ (inl _) = tt
focus-rel ι₂ (inl _) = tt
focus-rel π₁ (inr _) = tt
focus-rel π₂ (inr _) = tt
focus-rel ι₁ (inr _) = tt
focus-rel _ int = tt
focus-rel _ (addr _) = tt

focusAt-rel : (o : Offset) → ValRel β w w' → MaybeRel (FocusRel β) (focusAt o w) (focusAt o w')
focusAt-rel [] h = h , λ hx → hx
focusAt-rel {w = w} {w' = w'} (δ ∷ o) h with focusAt o w | focusAt o w' | focusAt-rel o h
... | nothing | nothing | _ = tt
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just (v , k) | just (v' , k') | hv , hk with focus v δ | focus v' δ | focus-rel δ hv
... | nothing | nothing | _ = tt
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just _ | just _ | hx , hk' = hx , λ h → hk (hk' h)

-- 機械の値の並び `ρ₁` と `ρ₂` は、長さが等しく、成分ごとに `β` で移り合う。
ValRels : Ren → List Val → List Val → Type
ValRels β [] [] = Unit
ValRels β (w₁ ∷ ρ₁) (w₂ ∷ ρ₂) = ValRel β w₁ w₂ × ValRels β ρ₁ ρ₂
ValRels β [] (_ ∷ _) = ⊥
ValRels β (_ ∷ _) [] = ⊥

ValRels-mono : Le β β' → (ρ₁ ρ₂ : List Val) → ValRels β ρ₁ ρ₂ → ValRels β' ρ₁ ρ₂
ValRels-mono l [] [] _ = tt
ValRels-mono l (_ ∷ ρ₁) (_ ∷ ρ₂) (hw , hρ) = ValRel-mono hw l , ValRels-mono l ρ₁ ρ₂ hρ
ValRels-mono l [] (_ ∷ _) ()
ValRels-mono l (_ ∷ _) [] ()

ValRels-refl : (∀ a → β a a) → (ρ : List Val) → ValRels β ρ ρ
ValRels-refl r [] = tt
ValRels-refl r (w ∷ ρ) = ValRel-refl r w , ValRels-refl r ρ

ValRels-lookup : (ρ₁ ρ₂ : List Val) (i : _) → ValRels β ρ₁ ρ₂ →
  MaybeRel (ValRel β) (lookup ρ₁ i) (lookup ρ₂ i)
ValRels-lookup [] [] _ _ = tt
ValRels-lookup (_ ∷ _) (_ ∷ _) zero (hw , _) = hw
ValRels-lookup (_ ∷ ρ₁) (_ ∷ ρ₂) (suc i) (_ , hρ) = ValRels-lookup ρ₁ ρ₂ i hρ
ValRels-lookup [] (_ ∷ _) _ ()
ValRels-lookup (_ ∷ _) [] _ ()

-- 二つのヒープは、`β` で付け替えると対応する。
-- 結ばれた二つのアドレスには、ともに領域がないか、ともにあって中身が `β` で移り合う。
-- `β` が結ばないアドレスの領域には、何も課さない。
HeapRel : Ren → Heap Val → Heap Val → Type
HeapRel β H₁ H₂ = ∀ {a b} → β a b → MaybeRel (ValRel β) (H₁ a) (H₂ b)

-- 結ばれた二つのアドレス `p` と `q` の領域だけを、対応するものに取り替えても、ヒープは対応する。
-- もとの領域の対応は、`p` と `q` のほかでだけ使う。
HeapRel-update : ∀ {H₁' H₂'} → Bij β → β p q →
  (∀ {a b} → ¬ p ≡ a → β a b → MaybeRel (ValRel β) (H₁ a) (H₂ b)) →
  (∀ a → ¬ p ≡ a → H₁' a ≡ H₁ a) → (∀ b → ¬ q ≡ b → H₂' b ≡ H₂ b) →
  MaybeRel (ValRel β) (H₁' p) (H₂' q) → HeapRel β H₁' H₂'
HeapRel-update {β = β} {p = p} {H₁' = H₁'} {H₂'} hb hpq old e₁ e₂ new {a} {b} hab with discreteℕ p a
... | yes e =
  subst2 (λ a b → MaybeRel (ValRel β) (H₁' a) (H₂' b)) e
    (hb .func hpq (subst (λ a → β a b) (sym e) hab)) new
... | no ne =
  subst2 (MaybeRel (ValRel β)) (sym (e₁ a ne))
    (sym (e₂ b λ e → ne (hb .inj hpq (subst (β a) (sym e) hab)))) (old ne hab)

-- `β` が結ぶアドレスには、どちらの断片にも領域があり、その中身は `β` で移り合う。
Linked : Ren → Heap Val → Heap Val → Type
Linked β h₁ h₂ =
  ∀ a b → β a b → Σ[ c₁ ∈ Val ] Σ[ c₂ ∈ Val ] (h₁ a ≡ just c₁) × (h₂ b ≡ just c₂) × ValRel β c₁ c₂

-- 領域のない二つのアドレス `p` と `q` に、移り合う中身の領域を置き、その組を `β` に足す。
linked-cons : ∀ {c d} → h₁ p ≡ nothing → h₂ q ≡ nothing → ValRel β c d → Bij β → Linked β h₁ h₂ →
  Bij (link β p q) × Linked (link β p q) (single p c ∪ h₁) (single q d ∪ h₂)
linked-cons {h₁ = h₁} {p = p} {h₂ = h₂} {q = q} {c = c} {d} ep eq hw hb hl =
  bij-link hb (λ h → ¬nothing≡just (sym ep ∙ hl _ _ h .snd .snd .fst))
    (λ h → ¬nothing≡just (sym eq ∙ hl _ _ h .snd .snd .snd .fst)) ,
  λ { a b (inl h) → let (c₁ , c₂ , e₁ , e₂ , hc) = hl a b h in
        c₁ , c₂ , subset-union-right (disjoint-single-left {h = h₁} {a = p} {w = c} ep) a c₁ e₁ ,
        subset-union-right (disjoint-single-left {h = h₂} {a = q} {w = d} eq) b c₂ e₂ ,
        ValRel-mono hc λ _ _ → inl
    ; a b (inr (ea , eb)) →
        c , d ,
        cong (single p c ∪ h₁) ea ∙ subset-union-left (single p c) h₁ p c (single-same p c) ,
        cong (single q d ∪ h₂) eb ∙ subset-union-left (single q d) h₂ q d (single-same q d) ,
        ValRel-mono hw λ _ _ → inl }

-- 一つの純粋な値の二つの表現は、付け替えで移り合う。
-- 付け替え `β` は部分全単射である。
-- `β` が結ぶアドレスには、どちらの断片にも領域があり、その中身は `β` で移り合う。
R-iso : ∀ {v} → R τ v w₁ h₁ → R τ v w₂ h₂ → Σ[ β ∈ Ren ] Bij β × ValRel β w₁ w₂ × Linked β h₁ h₂
R-iso (u64 ε) (u64 ε) = (λ _ _ → ⊥) , record { func = λ () ; inj = λ () } , int , λ _ _ ()
R-iso (prod (sep {h₁ = j₁} {h₂ = j₂} hk rA rB)) (prod (sep {h₁ = l₁} {h₂ = l₂} hl rA' rB')) =
  let (β₁ , b₁ , hw₁ , hc₁) = R-iso rA rA'
      (β₂ , b₂ , hw₂ , hc₂) = R-iso rB rB'
      β : Ren
      β = λ a b → β₁ a b ⊎ β₂ a b
      le₁ : Le β₁ β
      le₁ = λ _ _ → inl
      le₂ : Le β₂ β
      le₂ = λ _ _ → inr
  in β ,
     bij-or b₁ b₂
       (λ h h' → disjoint-absurd hk (hc₁ _ _ h .snd .snd .fst) (hc₂ _ _ h' .snd .snd .fst))
       (λ h h' →
          disjoint-absurd hl (hc₁ _ _ h .snd .snd .snd .fst) (hc₂ _ _ h' .snd .snd .snd .fst)) ,
     pair (ValRel-mono hw₁ le₁) (ValRel-mono hw₂ le₂) ,
     λ { a b (inl h) → let (c₁ , c₂ , e₁ , e₂ , hc) = hc₁ a b h in
           c₁ , c₂ , subset-union-left j₁ j₂ a c₁ e₁ , subset-union-left l₁ l₂ b c₂ e₂ ,
           ValRel-mono hc le₁
       ; a b (inr h) → let (c₁ , c₂ , e₁ , e₂ , hc) = hc₂ a b h in
           c₁ , c₂ , subset-union-right hk a c₁ e₁ , subset-union-right hl b c₂ e₂ ,
           ValRel-mono hc le₂ }
R-iso (inl r) (inl r') = let (β , b , hw , hc) = R-iso r r' in β , b , inl hw , hc
R-iso (inr r) (inr r') = let (β , b , hw , hc) = R-iso r r' in β , b , inr hw , hc
R-iso (own {w = c} {p = p} (sep hk pts r)) (own {w = d} {p = q} (sep hl pts r')) =
  let (β , b , hw , hc) = R-iso r r'
      (b' , hc') = linked-cons (disjoint-single-left-inv {a = p} {w = c} hk)
        (disjoint-single-left-inv {a = q} {w = d} hl) hw b hc
  in link β p q , b' , addr (inr (refl , refl)) , hc'

-- `h₂` の領域は、どれも `h₁` の領域を `β` で移したものである。
Image : Ren → Heap Val → Heap Val → Type
Image β h₁ h₂ = ∀ b d → h₂ b ≡ just d → Σ[ a ∈ Addr ] Σ[ c ∈ Val ] β a b × (h₁ a ≡ just c)

private
  image-union : Disjoint j₁ j₂ → Image β j₁ l₁ → Image β j₂ l₂ → Image β (j₁ ∪ j₂) (l₁ ∪ l₂)
  image-union {j₁ = j₁} {j₂} {l₁ = l₁} {l₂ = l₂} hd im₁ im₂ b d e = ⊎.rec
    (λ e₁ → let (a , c , h , ea) = im₁ b d e₁ in a , c , h , subset-union-left j₁ j₂ a c ea)
    (λ e₂ → let (a , c , h , ea) = im₂ b d e₂ in a , c , h , subset-union-right hd a c ea)
    (orElse≡just (l₁ b) (l₂ b) e)

  image-single : (c d : Val) → β p q → Image β (single p c) (single q d)
  image-single {β = β} {p = p} {q = q} c d h b _ e with discreteℕ q b
  ... | yes eq = p , c , subst (β p) eq h , single-same p c
  ... | no _ = ⊥.rec (¬nothing≡just e)

-- `H₁` に領域のあるアドレスについて、`β` は単射で、移した先の `H₂` に、対応する領域があるとする。
module _ {β : Ren} {H₁ H₂ : Heap Val}
  (live-inj : ∀ {a a' b c c'} → H₁ a ≡ just c → H₁ a' ≡ just c' → β a b → β a' b → a ≡ a')
  (cells : ∀ {a b c} → H₁ a ≡ just c → β a b → Σ[ d ∈ Val ] (H₂ b ≡ just d) × ValRel β c d)
  where

  private
    -- 交わらない断片を移した像は、交わらない。
    image-disjoint : j₁ ⊆ H₁ → j₂ ⊆ H₁ → Disjoint j₁ j₂ →
      Image β j₁ l₁ → Image β j₂ l₂ → Disjoint l₁ l₂
    image-disjoint {j₂ = j₂} {l₁ = l₁} {l₂ = l₂} s₁ s₂ hd im₁ im₂ b = go (l₁ b) (l₂ b) refl refl
      where
      go : (o₁ o₂ : Maybe Val) → l₁ b ≡ o₁ → l₂ b ≡ o₂ → (l₁ b ≡ nothing) ⊎ (l₂ b ≡ nothing)
      go nothing _ e₁ _ = inl e₁
      go (just _) nothing _ e₂ = inr e₂
      go (just d₁) (just d₂) e₁ e₂ =
        let (_ , _ , h , ea) = im₁ b d₁ e₁
            (_ , c , h' , ea') = im₂ b d₂ e₂
            q = live-inj (s₁ _ _ ea) (s₂ _ _ ea') h h'
        in ⊥.rec (disjoint-absurd hd ea (subst (λ a → j₂ a ≡ just c) (sym q) ea'))

  -- 表現関係は付け替えで保たれる。
  -- `w₁` が `H₁` の部分 `h₁` を所有して `v` を表し、`w₂` が `w₁` を `β` で付け替えたものとする。
  -- このとき `w₂` は、`H₂` の部分 `h₂` を所有して `v` を表す。
  -- `h₂` は、`h₁` の領域を `β` で移したものである。移らない領域も、余分な領域もない。
  R-transport : ∀ {v} → ValRel β w₁ w₂ → R τ v w₁ h₁ → h₁ ⊆ H₁ →
    Σ[ h₂ ∈ Heap Val ] R τ v w₂ h₂ × (h₂ ⊆ H₂) × Image β h₁ h₂ × Image (λ b a → β a b) h₂ h₁
  R-transport int (u64 ε) _ =
    ∅ , u64 ε , (λ _ _ e → ⊥.rec (¬nothing≡just e)) ,
    (λ _ _ e → ⊥.rec (¬nothing≡just e)) , (λ _ _ e → ⊥.rec (¬nothing≡just e))
  R-transport (pair hw₁ hw₂) (prod (sep d r₁ r₂)) s =
    let (s₁ , s₂) = union-subset-inv d s
        (l₁ , r₁' , t₁ , im₁ , mi₁) = R-transport hw₁ r₁ s₁
        (l₂ , r₂' , t₂ , im₂ , mi₂) = R-transport hw₂ r₂ s₂
        d' = image-disjoint s₁ s₂ d im₁ im₂
    in l₁ ∪ l₂ , prod (sep d' r₁' r₂') , union-subset t₁ t₂ ,
       image-union d im₁ im₂ , image-union d' mi₁ mi₂
  R-transport (inl hw) (inl r) s = let (l , r' , x) = R-transport hw r s in l , inl r' , x
  R-transport (inr hw) (inr r) s = let (l , r' , x) = R-transport hw r s in l , inr r' , x
  R-transport (addr {a = p} {b = q} h) (own {w = c} (sep d pts r)) s =
    let (s₁ , s₂) = union-subset-inv d s
        (c' , e , hc) = cells (single-subset-inv {a = p} {w = c} s₁) h
        (l , r' , t , im , mi) = R-transport hc r s₂
        d' = image-disjoint s₁ s₂ d (image-single c c' h) im
    in single q c' ∪ l , own (sep d' pts r') , union-subset (single-subset e) t ,
       image-union d (image-single c c' h) im , image-union d' (image-single c' c h) mi

-- 割り当て器 `L` は、アドレスの付け替えについて不変である。
--
-- 一つの計算を、`β` で対応する二つのメモリから動かす。
-- 計算が知っているアドレスは、`β` が結ぶものだけである。
-- 片方の実行が、知っているアドレスを使い直すなら、もう片方の実行も、対応するアドレスを使い直す。
-- つまり、使い直すかどうかも、どれを使い直すかも、計算から見えないものに左右されない。
record Renamable (L : Allocator) : Type₁ where
  open Allocator L
  field
    -- 割り当て器の二つの状態が、`β` のもとで対応する。
    StateRel : Ren → State → State → Type
    -- `β` が領域のあるアドレスだけを結び、中身も `β` で移り合うなら、
    -- ヒープに合う状態は、どの二つも対応する。
    live-rel : ∀ {s₁ s₂} → Valid h₁ s₁ → Valid h₂ s₂ → Linked β h₁ h₂ → StateRel β s₁ s₂
    -- 確保する二つのアドレスの組を足しても、`β` は部分全単射のままである。
    -- 確保したあとの状態も対応する。
    taken-rel : ∀ {s₁ s₂} → Bij β → StateRel β s₁ s₂ → Bij (link β (pick s₁) (pick s₂)) ×
      StateRel (link β (pick s₁) (pick s₂)) (taken s₁) (taken s₂)
    -- 結ばれた二つのアドレスを解放したあとの状態も対応する。
    released-rel : ∀ {s₁ s₂} → β a b → StateRel β s₁ s₂ → StateRel β (released a s₁) (released b s₂)

-- `bump` は、アドレスの付け替えについて不変である。
-- 状態の対応は、結ばれたアドレスが、どちらの側でも、次に確保するアドレスより前にあることである。
-- 次に確保するアドレスの値には、何も課さない。
bump-renamable : Renamable bump
bump-renamable = record
  { StateRel = λ β n₁ n₂ → ∀ {a b} → β a b → (a < n₁) × (b < n₂)
  ; live-rel = λ hv₁ hv₂ hl h →
      let (_ , _ , e₁ , e₂ , _) = hl _ _ h in fresh-lt hv₁ e₁ , fresh-lt hv₂ e₂
  ; taken-rel = λ {_} {n₁} {n₂} hb hs →
      bij-link hb (λ h → ¬m<m (hs h .fst)) (λ h → ¬m<m (hs h .snd)) ,
      λ { (inl h) → ≤-suc (hs h .fst) , ≤-suc (hs h .snd)
        ; (inr (ea , eb)) →
            subst (_< suc n₁) (sym ea) ≤-refl , subst (_< suc n₂) (sym eb) ≤-refl }
  ; released-rel = λ _ hs → hs
  }
