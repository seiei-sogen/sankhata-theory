-- 付け替えについての不変性
--
-- 機械の計算 `m : Val → M Val` の、アドレスの付け替えについての不変性 `AddrInvariant` を定義する。
-- 付け替えは、二つのメモリのアドレスの間の部分全単射 `β` である (`Renaming`)。
-- 次に確保するアドレスは両側で別でよく、`β` が結ばない領域には何も課さない。
-- `AddrInvariant` は機械の値とメモリだけで述べ、純粋な値も表現関係も使わない。
-- 割り当て器の状態の対応は、`Renamable` の証拠 `E` が与えるので、不変性の意味は `E` の選び方による。
-- 降下は、どの `E` についても成り立つ。
--
-- 割り当て器 `L` は、付け替えについて不変なら何でもよい (`Renamable`)。
-- `β` は、計算が進むにつれて広がるだけである。解放したアドレスも `β` に残る。
-- `L` が、`β` の結ぶアドレスを使い直すときは、対応する二つのアドレスを、両側で同時に使い直す。
--
-- 機械の基本操作と逐次合成は不変性を保つ。
-- だから、どの項の実行も不変である (`run-invariant`)。項についての帰納法は `Simulation` にある。
open import SankhataTheory.Allocator
open import SankhataTheory.Renaming

module SankhataTheory.Invariance (L : Allocator) (E : Renamable L) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥*)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe using (nothing; just)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst)
open import Cubical.Data.Sum as ⊎ using (inl; inr)
open import Cubical.Data.Unit using (tt; Unit*; tt*)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Simulation L L

open Allocator L
open Renamable E
open M using (_>>=_)

private variable
  A B : Type
  β β' : Ren
  w w' w₁ w₂ : Val
  a₁ a₂ : Addr

-- 二つのメモリは、`β` で付け替えると対応する。
-- `β` は部分全単射で、割り当て器の状態も、ヒープも、`β` のもとで対応する。
-- `β` が結ばないアドレスの領域には、何も課さない。
record MemRel (β : Ren) (σ₁ σ₂ : Mem) : Type where
  field
    bij : Bij β
    state : StateRel β (σ₁ .next) (σ₂ .next)
    cells : HeapRel β (σ₁ .heap) (σ₂ .heap)

open MemRel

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

-- 確保は不変である。確保した二つのアドレスの組を、`β` に足す。
mrel-alloc : ValRel β w₁ w₂ → MRel (λ β a b → β a b) β (M.alloc w₁) (M.alloc w₂)
mrel-alloc {β = β} {w₁ = w₁} {w₂ = w₂} hw .rel (mem H₁ s₁) (mem H₂ s₂) hσ =
  let β' = link β (pick s₁) (pick s₂)
      l : Le β β'
      l = λ _ _ → inl
      (hb , hs) = taken-rel (hσ .bij) (hσ .state)
  in β' , l , inr (refl , refl) , record
    { bij = hb
    ; state = hs
    ; cells = HeapRel-update hb (inr (refl , refl))
        (λ {a} {b} ne → ⊎.rec
          (λ h → MaybeRel-mono (H₁ a) (H₂ b) (λ x → ValRel-mono x l) (hσ .cells h))
          (λ e → ⊥.rec (ne (sym (e .fst)))))
        (λ _ → insert-diff H₁ w₁) (λ _ → insert-diff H₂ w₂)
        (subst2 (MaybeRel (ValRel β')) (sym (insert-same H₁ (pick s₁) w₁))
          (sym (insert-same H₂ (pick s₂) w₂)) (ValRel-mono hw l))
    }

-- 解放は不変である。結ばれた二つのアドレスを解放する。
mrel-free : β a₁ a₂ → MRel ValRel β (M.free a₁) (M.free a₂)
mrel-free {β = β} {a₁} {a₂} hβ .rel (mem H₁ s₁) (mem H₂ s₂) hσ with H₁ a₁ | H₂ a₂ | hσ .cells hβ
... | just _ | just _ | hc =
  β , le-refl β , hc , record
    { bij = hσ .bij
    ; state = released-rel hβ (hσ .state)
    ; cells = HeapRel-update (hσ .bij) hβ (λ _ → hσ .cells)
        (λ _ → erase-diff H₁) (λ _ → erase-diff H₂)
        (subst2 (MaybeRel (ValRel β)) (sym (erase-same H₁ a₁)) (sym (erase-same H₂ a₂)) tt)
    }
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()

-- 場所を読むのは不変である。
mrel-load : (o : Offset) → β a₁ a₂ → MRel ValRel β (M.load (a₁ , o)) (M.load (a₂ , o))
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
mrel-swap : (o : Offset) → β a₁ a₂ → ValRel β w₁ w₂ →
  MRel ValRel β (M.swap (a₁ , o) w₁) (M.swap (a₂ , o) w₂)
mrel-swap {β = β} {a₁} {a₂} {w₁} {w₂} o hβ hw .rel (mem H₁ _) (mem H₂ _) hσ
  with H₁ a₁ | H₂ a₂ | hσ .cells hβ
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just r₁ | just r₂ | hr with focusAt o r₁ | focusAt o r₂ | focusAt-rel o hr
... | nothing | nothing | _ = tt*
... | just _ | nothing | ()
... | nothing | just _ | ()
... | just (_ , k₁) | just (_ , k₂) | hold , hk =
  β , le-refl β , hold , record
    { bij = hσ .bij
    ; state = hσ .state
    ; cells = HeapRel-update (hσ .bij) hβ (λ _ → hσ .cells)
        (λ _ → insert-diff H₁ (k₁ w₁)) (λ _ → insert-diff H₂ (k₂ w₂))
        (subst2 (MaybeRel (ValRel β)) (sym (insert-same H₁ a₁ (k₁ w₁)))
          (sym (insert-same H₂ a₂ (k₂ w₂))) (hk hw))
    }

-- 不変な計算の逐次合成は不変である。
invariant-bind : {m k : Val → M Val} → AddrInvariant m → AddrInvariant k →
  AddrInvariant (λ w → m w >>= k)
invariant-bind hm hk β _ _ hw = mrel-bind (hm β _ _ hw) λ β' _ _ _ hr → hk β' _ _ hr

-- `MRel` は、機械の計算の作り方で閉じている。だから、どの項の実行も対応する (`run-rel`)。
mrel-closed : Closed (λ β → β) MRel
mrel-closed = record
  { pure-rel = mrel-pure
  ; fail-rel = mrel-fail
  ; bind-rel = λ hm hk → mrel-bind hm λ _ l _ _ h → hk l h
  ; alloc-rel = mrel-alloc
  ; free-rel = mrel-free
  ; load-rel = mrel-load
  ; swap-rel = mrel-swap
  }

open Closed mrel-closed public using (run-rel)
  renaming (matchInt-rel to mrel-matchInt; matchPair-rel to mrel-matchPair;
    matchSum-rel to mrel-matchSum; matchAddr-rel to mrel-matchAddr)

-- どの項の実行も、変数一つの環境の関数として不変である。項に型が付く必要はない。
run-invariant : (e : Tm) → AddrInvariant (λ w → run e (w ∷ []))
run-invariant e _ _ _ hw = run-rel e (hw , tt)
