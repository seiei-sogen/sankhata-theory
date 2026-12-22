-- アドレスの付け替え
--
-- 機械の計算 `m : Val → M Val` の、アドレスの付け替えについての不変性 `AddrInvariant` を定義する。
-- 付け替えは、二つのメモリのアドレスの間の部分全単射 `β` である。
-- 次に確保するアドレスは両側で別でよく、`β` が結ばない領域には何も課さない。
-- 機械は解放したアドレスを再利用しないので、`β` は計算が進むにつれて広がるだけでよい。
-- `AddrInvariant` は機械の値とメモリだけで述べ、純粋な値も表現関係も使わない。
--
-- 機械の基本操作と逐次合成は不変性を保つ。どの項の実行も不変である (`run-invariant`)。
-- 一つの純粋な値の二つの表現は付け替えで移り合い (`R-iso`)、表現関係は付け替えで保たれる (`R-transport`)。
module SankhataTheory.Invariance where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥; ⊥*)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just)
open import Cubical.Data.Nat using (zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; ¬m<m)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Allocator using (bump)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Rep

open M using (_>>=_)

-- アドレスの付け替え。`β a b` は、一方のメモリのアドレス `a` が他方のメモリのアドレス `b` に当たることを表す。
Ren : Type₁
Ren = Addr → Addr → Type

private variable
  A B : Type
  β β' β'' β₁ β₂ : Ren
  w w' w₁ w₁' w₂ w₂' : Val
  σ₁ σ₂ : Mem
  τ : Ty

-- 付け替え `β'` は `β` を広げたものである。
Le : Ren → Ren → Type
Le β β' = ∀ a b → β a b → β' a b

le-refl : (β : Ren) → Le β β
le-refl _ _ _ x = x

le-trans : Le β β' → Le β' β'' → Le β β''
le-trans l l' a b x = l' a b (l a b x)

-- 付け替え `β` は部分全単射である。一つのアドレスに当たるアドレスは、どちらの向きにも高々一つである。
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

ValRels-lookup : (ρ₁ ρ₂ : List Val) (i : _) → ValRels β ρ₁ ρ₂ →
  MaybeRel (ValRel β) (lookup ρ₁ i) (lookup ρ₂ i)
ValRels-lookup [] [] _ _ = tt
ValRels-lookup (_ ∷ _) (_ ∷ _) zero (hw , _) = hw
ValRels-lookup (_ ∷ ρ₁) (_ ∷ ρ₂) (suc i) (_ , hρ) = ValRels-lookup ρ₁ ρ₂ i hρ
ValRels-lookup [] (_ ∷ _) _ ()
ValRels-lookup (_ ∷ _) [] _ ()

-- 二つのメモリは、`β` で付け替えると対応する。
-- `β` は部分全単射で、どちらの側でも、次に確保するアドレスより前のアドレスだけを結ぶ。
-- 結ばれた二つのアドレスには、ともに領域がないか、ともにあって中身が `β` で移り合う。
-- `β` が結ばないアドレスの領域にも、次に確保するアドレスの値にも、何も課さない。
record MemRel (β : Ren) (σ₁ σ₂ : Mem) : Type where
  field
    bij : Bij β
    bound : ∀ {a b} → β a b → (a < σ₁ .next) × (b < σ₂ .next)
    cells : ∀ {a b} → β a b → MaybeRel (ValRel β) (σ₁ .heap a) (σ₂ .heap b)

open MemRel

-- 結ばれた二つのアドレスの領域だけを、対応するものに取り替えても、メモリは対応する。
MemRel-update : ∀ {a₁ a₂} {H₁ H₂ : Heap Val} → MemRel β σ₁ σ₂ → β a₁ a₂ →
  (∀ a → ¬ a₁ ≡ a → H₁ a ≡ σ₁ .heap a) → (∀ b → ¬ a₂ ≡ b → H₂ b ≡ σ₂ .heap b) →
  MaybeRel (ValRel β) (H₁ a₁) (H₂ a₂) → MemRel β (mem H₁ (σ₁ .next)) (mem H₂ (σ₂ .next))
MemRel-update hσ hβ e₁ e₂ h .bij = hσ .bij
MemRel-update hσ hβ e₁ e₂ h .bound = hσ .bound
MemRel-update {β = β} {a₁ = a₁} {a₂} {H₁} {H₂} hσ hβ e₁ e₂ h .cells {a} {b} hab with discreteℕ a₁ a
... | yes ea =
  subst2 (λ a b → MaybeRel (ValRel β) (H₁ a) (H₂ b)) ea
    (hσ .bij .func hβ (subst (λ a → β a b) (sym ea) hab)) h
... | no ne =
  subst2 (MaybeRel (ValRel β)) (sym (e₁ a ne))
    (sym (e₂ b λ eb → ne (hσ .bij .inj hβ (subst (β a) (sym eb) hab)))) (hσ .cells hab)

-- 計算の結果の対応。どちらもエラーで止まるか、どちらも停止する。
-- 停止したときは、`β` を広げた付け替え `β'` で、結果が `T β'` で対応し、メモリが `S β'` で対応する。
ResRel : (S : Ren → Mem → Mem → Type) (T : Ren → A → A → Type) (β : Ren) → Res A → Res A → Type₁
ResRel S T β (ok a₁ σ₁) (ok a₂ σ₂) = Σ[ β' ∈ Ren ] Le β β' × T β' a₁ a₂ × S β' σ₁ σ₂
ResRel S T β (error _) (error _) = Unit*
ResRel S T β (ok _ _) (error _) = ⊥*
ResRel S T β (error _) (ok _ _) = ⊥*

ResRel-weaken : {S : Ren → Mem → Mem → Type} {T : Ren → A → A → Type} → Le β β' →
  (r₁ r₂ : Res A) → ResRel S T β' r₁ r₂ → ResRel S T β r₁ r₂
ResRel-weaken l (ok _ _) (ok _ _) (β'' , l' , x) = β'' , le-trans l l' , x
ResRel-weaken l (error _) (error _) _ = tt*
ResRel-weaken l (ok _ _) (error _) ()
ResRel-weaken l (error _) (ok _ _) ()

-- 二つの計算は、`β` で対応するメモリから始めると、対応する結果を返す。
-- レコードで包むのは、二つの計算を型検査器が推論できるようにするためである。
record MRel (T : Ren → A → A → Type) (β : Ren) (m₁ m₂ : M A) : Type₁ where
  constructor mrel
  field
    rel : ∀ σ₁ σ₂ → MemRel β σ₁ σ₂ → ResRel MemRel T β (m₁ σ₁) (m₂ σ₂)

open MRel public

-- 機械の計算 `m` は、アドレスの付け替えについて不変である。
-- `β` で移り合う入力と `β` で対応するメモリから始めると、どちらもエラーで止まるか、
-- `β` を広げた付け替えで、移り合う結果と対応するメモリを残して停止する。
AddrInvariant : (Val → M Val) → Type₁
AddrInvariant m = ∀ β w₁ w₂ → ValRel β w₁ w₂ → MRel ValRel β (m w₁) (m w₂)

private variable
  T U : Ren → A → A → Type

-- 値を返すだけの計算は不変である。
mrel-pure : {a₁ a₂ : A} → T β a₁ a₂ → MRel T β (M.pure a₁) (M.pure a₂)
mrel-pure {β = β} h .rel _ _ hσ = β , le-refl β , h , hσ

mrel-fail : {e₁ e₂ : Err} → MRel T β (M.fail e₁) (M.fail e₂)
mrel-fail .rel _ _ _ = tt*

-- 不変性は逐次合成で閉じている。続きの計算は、広げた付け替えのもとで不変であればよい。
mrel-bind : {m₁ m₂ : M A} {k₁ k₂ : A → M B} → MRel T β m₁ m₂ →
  (∀ β' → Le β β' → ∀ a₁ a₂ → T β' a₁ a₂ → MRel U β' (k₁ a₁) (k₂ a₂)) →
  MRel U β (m₁ >>= k₁) (m₂ >>= k₂)
mrel-bind {m₁ = m₁} {m₂} hm hk .rel σ₁ σ₂ hσ with m₁ σ₁ | m₂ σ₂ | hm .rel σ₁ σ₂ hσ
... | ok a₁ σ₁' | ok a₂ σ₂' | β' , l , ha , hσ' =
  ResRel-weaken l _ _ (hk β' l a₁ a₂ ha .rel σ₁' σ₂' hσ')
... | error _ | error _ | _ = tt*
... | ok _ _ | error _ | ()
... | error _ | ok _ _ | ()

-- 確保は不変である。確保した二つのアドレスは、広げた付け替えで結ばれる。
mrel-alloc : ValRel β w₁ w₂ → MRel (λ β a b → β a b) β (M.alloc w₁) (M.alloc w₂)
mrel-alloc {β = β} {w₁ = w₁} {w₂ = w₂} hw .rel σ₁ σ₂ hσ = β⁺ , l , inr (refl , refl) , hσ'
  where
  n₁ = σ₁ .next
  n₂ = σ₂ .next
  β⁺ : Ren
  β⁺ a b = β a b ⊎ ((a ≡ n₁) × (b ≡ n₂))
  l : Le β β⁺
  l _ _ = inl
  hσ' : MemRel β⁺ (mem (insert (σ₁ .heap) n₁ w₁) (suc n₁)) (mem (insert (σ₂ .heap) n₂ w₂) (suc n₂))
  hσ' .bij =
    bij-or (hσ .bij) (bij-single n₁ n₂)
      (λ h e → ¬m<m (subst (_< n₁) (e .fst) (hσ .bound h .fst)))
      (λ h e → ¬m<m (subst (_< n₂) (e .snd) (hσ .bound h .snd)))
  hσ' .bound (inl h) = ≤-suc (hσ .bound h .fst) , ≤-suc (hσ .bound h .snd)
  hσ' .bound (inr (ea , eb)) =
    subst (_< suc n₁) (sym ea) ≤-refl , subst (_< suc n₂) (sym eb) ≤-refl
  hσ' .cells {a} {b} (inl h) =
    subst2 (MaybeRel (ValRel β⁺))
      (sym (insert-diff (σ₁ .heap) w₁ λ e → ¬m<m (subst (_< n₁) (sym e) (hσ .bound h .fst))))
      (sym (insert-diff (σ₂ .heap) w₂ λ e → ¬m<m (subst (_< n₂) (sym e) (hσ .bound h .snd))))
      (MaybeRel-mono (σ₁ .heap a) (σ₂ .heap b) (λ x → ValRel-mono x l) (hσ .cells h))
  hσ' .cells (inr (ea , eb)) =
    subst2 (λ a b → MaybeRel (ValRel β⁺) (insert (σ₁ .heap) n₁ w₁ a) (insert (σ₂ .heap) n₂ w₂ b))
      (sym ea) (sym eb)
      (subst2 (MaybeRel (ValRel β⁺)) (sym (insert-same (σ₁ .heap) n₁ w₁))
        (sym (insert-same (σ₂ .heap) n₂ w₂)) (ValRel-mono hw l))

-- 解放は不変である。結ばれた二つのアドレスを解放する。
mrel-free : ∀ {a₁ a₂} → β a₁ a₂ → MRel ValRel β (M.free a₁) (M.free a₂)
mrel-free {β = β} {a₁} {a₂} hβ .rel σ₁ σ₂ hσ with σ₁ .heap a₁ | σ₂ .heap a₂ | hσ .cells hβ
... | just _ | just _ | hc =
  β , le-refl β , hc ,
  MemRel-update hσ hβ (λ _ ne → erase-diff (σ₁ .heap) ne) (λ _ ne → erase-diff (σ₂ .heap) ne)
    (subst2 (MaybeRel (ValRel β)) (sym (erase-same (σ₁ .heap) a₁)) (sym (erase-same (σ₂ .heap) a₂)) tt)
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()

-- 場所を読むのは不変である。
mrel-load : ∀ {a₁ a₂} (o : Offset) → β a₁ a₂ → MRel ValRel β (M.load (a₁ , o)) (M.load (a₂ , o))
mrel-load {β = β} {a₁} {a₂} o hβ .rel σ₁ σ₂ hσ with σ₁ .heap a₁ | σ₂ .heap a₂ | hσ .cells hβ
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just r₁ | just r₂ | hr with focusAt o r₁ | focusAt o r₂ | focusAt-rel o hr
... | just _ | just _ | hw , _ = β , le-refl β , hw , hσ
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()

-- その場での書き換えは不変である。結ばれた二つのアドレスの同じ位置を、移り合う値に書き換える。
mrel-swap : ∀ {a₁ a₂} (o : Offset) → β a₁ a₂ → ValRel β w₁ w₂ →
  MRel ValRel β (M.swap (a₁ , o) w₁) (M.swap (a₂ , o) w₂)
mrel-swap {β = β} {w₁ = w₁} {w₂ = w₂} {a₁} {a₂} o hβ hw .rel σ₁ σ₂ hσ
  with σ₁ .heap a₁ | σ₂ .heap a₂ | hσ .cells hβ
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just r₁ | just r₂ | hr with focusAt o r₁ | focusAt o r₂ | focusAt-rel o hr
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just (_ , k₁) | just (_ , k₂) | hold , hk =
  β , le-refl β , hold ,
  MemRel-update hσ hβ (λ _ ne → insert-diff (σ₁ .heap) (k₁ w₁) ne)
    (λ _ ne → insert-diff (σ₂ .heap) (k₂ w₂) ne)
    (subst2 (MaybeRel (ValRel β)) (sym (insert-same (σ₁ .heap) a₁ (k₁ w₁)))
      (sym (insert-same (σ₂ .heap) a₂ (k₂ w₂))) (hk hw))

-- 不変な計算の逐次合成は不変である。
invariant-bind : {m k : Val → M Val} → AddrInvariant m → AddrInvariant k →
  AddrInvariant (λ w → m w >>= k)
invariant-bind hm hk β _ _ hw = mrel-bind (hm β _ _ hw) λ β' _ _ _ hr → hk β' _ _ hr

-- 機械の値の形で分岐する計算は、移り合う値の上で不変である。
mrel-matchInt : {k k' : Word64 → M A} → ValRel β w w' → (∀ n → MRel T β (k n) (k' n)) →
  MRel T β (matchInt w k) (matchInt w' k')
mrel-matchInt int H = H _
mrel-matchInt (pair _ _) _ = mrel-fail
mrel-matchInt (inl _) _ = mrel-fail
mrel-matchInt (inr _) _ = mrel-fail
mrel-matchInt (addr _) _ = mrel-fail

mrel-matchPair : {k k' : Val → Val → M A} → ValRel β w w' →
  (∀ {v₁ v₁' v₂ v₂'} → ValRel β v₁ v₁' → ValRel β v₂ v₂' → MRel T β (k v₁ v₂) (k' v₁' v₂')) →
  MRel T β (matchPair w k) (matchPair w' k')
mrel-matchPair (pair h₁ h₂) H = H h₁ h₂
mrel-matchPair int _ = mrel-fail
mrel-matchPair (inl _) _ = mrel-fail
mrel-matchPair (inr _) _ = mrel-fail
mrel-matchPair (addr _) _ = mrel-fail

mrel-matchSum : {k₁ k₁' k₂ k₂' : Val → M A} → ValRel β w w' →
  (∀ {v v'} → ValRel β v v' → MRel T β (k₁ v) (k₁' v')) →
  (∀ {v v'} → ValRel β v v' → MRel T β (k₂ v) (k₂' v')) →
  MRel T β (matchSum w k₁ k₂) (matchSum w' k₁' k₂')
mrel-matchSum (inl h) H₁ _ = H₁ h
mrel-matchSum (inr h) _ H₂ = H₂ h
mrel-matchSum int _ _ = mrel-fail
mrel-matchSum (pair _ _) _ _ = mrel-fail
mrel-matchSum (addr _) _ _ = mrel-fail

mrel-matchAddr : {k k' : Addr → M A} → ValRel β w w' →
  (∀ {a b} → β a b → MRel T β (k a) (k' b)) → MRel T β (matchAddr w k) (matchAddr w' k')
mrel-matchAddr (addr h) H = H h
mrel-matchAddr int _ = mrel-fail
mrel-matchAddr (pair _ _) _ = mrel-fail
mrel-matchAddr (inl _) _ = mrel-fail
mrel-matchAddr (inr _) _ = mrel-fail

-- 機械の実行は、付け替えで移り合う環境から、不変な計算になる。項に型が付く必要はない。
run-rel : (e : Tm) {ρ₁ ρ₂ : List Val} → ValRels β ρ₁ ρ₂ → MRel ValRel β (run e ρ₁) (run e ρ₂)

-- 借りた場所を使う手続きの実行も、場所のアドレスが結ばれていれば不変である。
runCmd-rel : (c : Cmd) {ρ₁ ρ₂ : List Val} (o : Offset) → ∀ {a₁ a₂} → β a₁ a₂ → ValRels β ρ₁ ρ₂ →
  MRel ValRel β (runCmd c (a₁ , o) ρ₁) (runCmd c (a₂ , o) ρ₂)

run-rel {β = β} (var i) {ρ₁} {ρ₂} hρ = go (lookup ρ₁ i) (lookup ρ₂ i) (ValRels-lookup ρ₁ ρ₂ i hρ)
  where
  go : (o₁ o₂ : Maybe Val) → MaybeRel (ValRel β) o₁ o₂ →
    MRel ValRel β (Maybe.rec (M.fail stuck) M.pure o₁) (Maybe.rec (M.fail stuck) M.pure o₂)
  go (just _) (just _) h = mrel-pure h
  go nothing nothing _ = mrel-fail
  go (just _) nothing ()
  go nothing (just _) ()
run-rel (lit n) _ = mrel-pure int
run-rel (binop op e₁ e₂) hρ =
  mrel-bind (run-rel e₁ hρ) λ _ l _ _ hw₁ →
    mrel-bind (run-rel e₂ (ValRels-mono l _ _ hρ)) λ _ l' _ _ hw₂ →
      mrel-matchInt (ValRel-mono hw₁ l') λ _ → mrel-matchInt hw₂ λ _ → mrel-pure int
run-rel (pair e₁ e₂) hρ =
  mrel-bind (run-rel e₁ hρ) λ _ l _ _ hw₁ →
    mrel-bind (run-rel e₂ (ValRels-mono l _ _ hρ)) λ _ l' _ _ hw₂ →
      mrel-pure (pair (ValRel-mono hw₁ l') hw₂)
run-rel (letPair e₁ e₂) hρ =
  mrel-bind (run-rel e₁ hρ) λ _ l _ _ hw →
    mrel-matchPair hw λ hw₁ hw₂ → run-rel e₂ (hw₂ , hw₁ , ValRels-mono l _ _ hρ)
run-rel (inl e) hρ = mrel-bind (run-rel e hρ) λ _ _ _ _ hw → mrel-pure (inl hw)
run-rel (inr e) hρ = mrel-bind (run-rel e hρ) λ _ _ _ _ hw → mrel-pure (inr hw)
run-rel (case e e₁ e₂) hρ =
  mrel-bind (run-rel e hρ) λ _ l _ _ hw →
    mrel-matchSum hw (λ hv → run-rel e₁ (hv , ValRels-mono l _ _ hρ))
      (λ hv → run-rel e₂ (hv , ValRels-mono l _ _ hρ))
run-rel (letIn e₁ e₂) hρ =
  mrel-bind (run-rel e₁ hρ) λ _ l _ _ hw → run-rel e₂ (hw , ValRels-mono l _ _ hρ)
run-rel (alloc e) hρ =
  mrel-bind (run-rel e hρ) λ _ _ _ _ hw →
    mrel-bind (mrel-alloc hw) λ _ _ _ _ ha → mrel-pure (addr ha)
run-rel (free e) hρ = mrel-bind (run-rel e hρ) λ _ _ _ _ hw → mrel-matchAddr hw mrel-free
run-rel (replace e₁ e₂) hρ =
  mrel-bind (run-rel e₁ hρ) λ _ l _ _ hw₁ →
    mrel-bind (run-rel e₂ (ValRels-mono l _ _ hρ)) λ _ l' _ _ hw₂ →
      mrel-matchAddr (ValRel-mono hw₁ l') λ h →
        mrel-bind (mrel-swap [] h hw₂) λ _ l'' _ _ ho → mrel-pure (pair (addr (l'' _ _ h)) ho)
run-rel (borrow e c) hρ =
  mrel-bind (run-rel e hρ) λ _ l _ _ hw →
    mrel-matchAddr hw λ h →
      mrel-bind (runCmd-rel c [] h (ValRels-mono l _ _ hρ)) λ _ l' _ _ hr →
        mrel-pure (pair (addr (l' _ _ h)) hr)

runCmd-rel (exchange e) o h hρ =
  mrel-bind (run-rel e hρ) λ _ l _ _ hw → mrel-swap o (l _ _ h) hw
runCmd-rel (ret e) o h hρ = run-rel e hρ
runCmd-rel (seq c₁ c₂) o h hρ =
  mrel-bind (runCmd-rel c₁ o h hρ) λ _ l _ _ hw →
    runCmd-rel c₂ o (l _ _ h) (hw , ValRels-mono l _ _ hρ)
runCmd-rel (onFst c) o h hρ = runCmd-rel c (π₁ ∷ o) h hρ
runCmd-rel (onSnd c) o h hρ = runCmd-rel c (π₂ ∷ o) h hρ
runCmd-rel (onOwn c) o h hρ =
  mrel-bind (mrel-load o h) λ _ l _ _ hw →
    mrel-matchAddr hw λ h' → runCmd-rel c [] h' (ValRels-mono l _ _ hρ)
runCmd-rel (onSum c₁ c₂) o h hρ =
  mrel-bind (mrel-load o h) λ _ l _ _ hw →
    mrel-matchSum hw (λ _ → runCmd-rel c₁ (ι₁ ∷ o) (l _ _ h) (ValRels-mono l _ _ hρ))
      (λ _ → runCmd-rel c₂ (ι₂ ∷ o) (l _ _ h) (ValRels-mono l _ _ hρ))

-- どの項の実行も、変数一つの環境の関数として不変である。
run-invariant : (e : Tm) → AddrInvariant (λ w → run e (w ∷ []))
run-invariant e _ _ _ hw = run-rel e (hw , tt)

private variable
  j₁ j₂ l₁ l₂ k₁ h₁ h₂ : Heap Val

-- `k₂` の領域は、どれも `k₁` の領域を `β` で移したものである。
Image : Ren → Heap Val → Heap Val → Type
Image β k₁ k₂ = ∀ b d → k₂ b ≡ just d → Σ[ a ∈ Addr ] Σ[ c ∈ Val ] β a b × (k₁ a ≡ just c)

-- 交わらない断片を単射な付け替えで移した像は、交わらない。
disjoint-image : Bij β → Disjoint j₁ j₂ → Image β j₁ l₁ → Image β j₂ l₂ → Disjoint l₁ l₂
disjoint-image {j₂ = j₂} {l₁ = l₁} {l₂ = l₂} hb hd im₁ im₂ b = go (l₁ b) (l₂ b) refl refl
  where
  go : (o₁ o₂ : Maybe Val) → l₁ b ≡ o₁ → l₂ b ≡ o₂ → (l₁ b ≡ nothing) ⊎ (l₂ b ≡ nothing)
  go nothing _ e₁ _ = inl e₁
  go (just _) nothing _ e₂ = inr e₂
  go (just d₁) (just d₂) e₁ e₂ =
    let (_ , _ , h , ea) = im₁ b d₁ e₁
        (_ , c' , h' , ea') = im₂ b d₂ e₂
    in ⊥.rec (disjoint-absurd hd ea (subst (λ a → j₂ a ≡ just c') (sym (hb .inj h h')) ea'))

-- 領域を一つだけ持つ断片の像。
single-image : ∀ {p q} (c d : Val) → β p q → Image β (single p c) (single q d)
single-image {β = β} {p = p} {q = q} c d hpq b d' e with discreteℕ q b
... | yes eq = p , c , subst (β p) eq hpq , single-same p c
... | no _ = ⊥.rec (¬nothing≡just e)

-- `β` が結ぶアドレスには、どちらの断片にも領域があり、その中身は `β` で移り合う。
Linked : Ren → Heap Val → Heap Val → Type
Linked β h₁ h₂ =
  ∀ a b → β a b → Σ[ c₁ ∈ Val ] Σ[ c₂ ∈ Val ] (h₁ a ≡ just c₁) × (h₂ b ≡ just c₂) × ValRel β c₁ c₂

-- 一つの純粋な値の二つの表現は、付け替えで移り合う。
-- 付け替え `β` は部分全単射で、結ぶアドレスにはどちらの断片にも領域があり、その中身は `β` で移り合う。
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
       (λ h h' → disjoint-absurd hl (hc₁ _ _ h .snd .snd .snd .fst) (hc₂ _ _ h' .snd .snd .snd .fst)) ,
     pair (ValRel-mono hw₁ le₁) (ValRel-mono hw₂ le₂) ,
     λ { a b (inl h) → let (c₁ , c₂ , e₁ , e₂ , hc) = hc₁ a b h in
           c₁ , c₂ , subset-union-left j₁ j₂ a c₁ e₁ , subset-union-left l₁ l₂ b c₂ e₂ ,
           ValRel-mono hc le₁
       ; a b (inr h) → let (c₁ , c₂ , e₁ , e₂ , hc) = hc₂ a b h in
           c₁ , c₂ , subset-union-right hk a c₁ e₁ , subset-union-right hl b c₂ e₂ ,
           ValRel-mono hc le₂ }
R-iso (inl r) (inl r') = let (β , b , hw , hc) = R-iso r r' in β , b , inl hw , hc
R-iso (inr r) (inr r') = let (β , b , hw , hc) = R-iso r r' in β , b , inr hw , hc
R-iso (own {w = c} {p = p} (sep {h₂ = k} hk pts r)) (own {w = d} {p = q} (sep {h₂ = l} hl pts r')) =
  let (β , b , hw , hc) = R-iso r r'
      β' : Ren
      β' = λ a b → ((a ≡ p) × (b ≡ q)) ⊎ β a b
      le : Le β β'
      le = λ _ _ → inr
  in β' ,
     bij-or (bij-single p q) b
       (λ {a} e h → let (c₁ , _ , e₁ , _) = hc _ _ h in
          disjoint-absurd hk (single-same p c) (subst (λ a → k a ≡ just c₁) (e .fst) e₁))
       (λ {_} {_} {b} e h → let (_ , c₂ , _ , e₂ , _) = hc _ _ h in
          disjoint-absurd hl (single-same q d) (subst (λ b → l b ≡ just c₂) (e .snd) e₂)) ,
     addr (inl (refl , refl)) ,
     λ { a b (inl (ea , eb)) →
           c , d ,
           subst (λ a → (single p c ∪ k) a ≡ just c) (sym ea)
             (subset-union-left (single p c) k p c (single-same p c)) ,
           subst (λ b → (single q d ∪ l) b ≡ just d) (sym eb)
             (subset-union-left (single q d) l q d (single-same q d)) ,
           ValRel-mono hw le
       ; a b (inr h) → let (c₁ , c₂ , e₁ , e₂ , hcc) = hc a b h in
           c₁ , c₂ , subset-union-right hk a c₁ e₁ , subset-union-right hl b c₂ e₂ ,
           ValRel-mono hcc le }

-- 表現関係は付け替えで保たれる。
-- `w₁` がメモリ `σ₁` の部分 `k₁` を所有して `y` を表し、`w₂` が `w₁` を `β` で付け替えたものなら、
-- `w₂` も `σ₂` の部分 `k₂` を所有して `y` を表す。`k₂` の領域は、`k₁` の領域を `β` で移したものである。
R-transport : ∀ {y} → MemRel β σ₁ σ₂ → R τ y w₁ k₁ → k₁ ⊆ σ₁ .heap → ValRel β w₁ w₂ →
  Σ[ k₂ ∈ Heap Val ] R τ y w₂ k₂ × (k₂ ⊆ σ₂ .heap) × Image β k₁ k₂
R-transport hσ (u64 ε) _ int =
  ∅ , u64 ε , (λ _ _ e → ⊥.rec (¬nothing≡just e)) , (λ _ _ e → ⊥.rec (¬nothing≡just e))
R-transport hσ (prod (sep {h₁ = j₁} {h₂ = j₂} hk rA rB)) hs (pair hw₁ hw₂) =
  let (s₁ , s₂) = union-subset-inv hk hs
      (l₁ , rA' , hs₁ , im₁) = R-transport hσ rA s₁ hw₁
      (l₂ , rB' , hs₂ , im₂) = R-transport hσ rB s₂ hw₂
      hl = disjoint-image (hσ .bij) hk im₁ im₂
  in l₁ ∪ l₂ , prod (sep hl rA' rB') , union-subset hs₁ hs₂ ,
     λ b d e → ⊎.rec
       (λ e₁ → let (a , c , h , ea) = im₁ b d e₁ in a , c , h , subset-union-left j₁ j₂ a c ea)
       (λ e₂ → let (a , c , h , ea) = im₂ b d e₂ in a , c , h , subset-union-right hk a c ea)
       (orElse≡just (l₁ b) (l₂ b) e)
R-transport hσ (inl r) hs (inl hw) =
  let (k₂ , r' , hs' , im) = R-transport hσ r hs hw in k₂ , inl r' , hs' , im
R-transport hσ (inr r) hs (inr hw) =
  let (k₂ , r' , hs' , im) = R-transport hσ r hs hw in k₂ , inr r' , hs' , im
R-transport {σ₁ = σ₁} {σ₂ = σ₂} hσ (own {w = c} {p = p} (sep {h₂ = k} hk pts r)) hs
    (addr {b = q} hpq) =
  let (s₁ , s₂) = union-subset-inv hk hs
      (d , hd , hcd) =
        MaybeRel-just (σ₁ .heap p) (σ₂ .heap q) (single-subset-inv {a = p} {w = c} s₁) (hσ .cells hpq)
      (l , r' , hl , im) = R-transport hσ r s₂ hcd
      im₀ = single-image c d hpq
      hdl = disjoint-image (hσ .bij) hk im₀ im
  in single q d ∪ l , own (sep hdl pts r') , union-subset (single-subset hd) hl ,
     λ b d' e → ⊎.rec
       (λ e₁ → let (a , c' , h , ea) = im₀ b d' e₁ in
          a , c' , h , subset-union-left (single p c) k a c' ea)
       (λ e₂ → let (a , c' , h , ea) = im b d' e₂ in a , c' , h , subset-union-right hk a c' ea)
       (orElse≡just (single q d b) (l b) e)
