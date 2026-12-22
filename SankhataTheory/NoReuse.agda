-- 解放したアドレスを使い直さない機械
--
-- 割り当て器 `bump` の機械では、解放後の使用と二重解放は、必ずメモリエラーになる。
-- 解放に成功したアドレスは、もう確保されず、領域も持たない (`freed-dead`)。
-- そのあとにどの項を動かしても、このことは変わらない (`stays-dead`)。
-- そのアドレスの解放、書き換え、読み込みは、どれもメモリエラーになる (`dead-errors`)。
-- 項に型が付く必要はない。
--
-- だから、`bump` の機械がメモリエラーを起こさないなら、解放後の使用も二重解放も起きていない。
-- アドレスを使い直す機械では、そうではない (`Reuse` の `run-useAfterFree-lifo`)。
module SankhataTheory.NoReuse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List)
open import Cubical.Data.Maybe as Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat using (discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-suc; <→≢; splitℕ-<)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; snd)
open import Cubical.Data.Sum as ⊎ using ()
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (yes; no)
open import SankhataTheory.Syntax using (Tm; word64)
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Renaming using (Ren; ValRel-refl; ValRels-refl)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Simulation bump bump

open Closed

private variable
  A : Type
  H H' : Heap Val
  n n' a : Addr
  w : Val

-- `a` は、もう確保されず、いま領域を持たない。`n` は、次に確保するアドレスである。
Dead : Addr → Mem → Type
Dead a (mem H n) = (a < n) × (H a ≡ nothing)

-- 解放に成功したアドレスは、`Dead` である。割り当て器の状態がヒープに合っていることを仮定する。
freed-dead : Fresh H n → M.free a (mem H n) ≡ ok w (mem H' n') → Dead a (mem H' n')
freed-dead {H = H} {n = n} {a = a} hf p with H a | inspect H a
... | nothing | _ = ⊥.rec (ok≢error (sym p))
... | just _ | [ live ]ᵢ = subst (Dead a) (ok-inj-mem p) (below , erase-same H a)
  where
  below : a < n
  below = ⊎.rec (λ lt → lt) (λ le → ⊥.rec (¬just≡nothing (sym live ∙ hf a le))) (splitℕ-< a n)

-- `Dead` なアドレスの解放、書き換え、読み込みは、どれもメモリエラーになる。
dead-errors : Dead a (mem H n) →
  (M.free a (mem H n) ≡ error (invalidFree a)) ×
  (∀ o w → M.swap (a , o) w (mem H n) ≡ error (invalidAccess a)) ×
  (∀ o → M.load (a , o) (mem H n) ≡ error (invalidAccess a))
dead-errors (_ , e) =
  cong (Maybe.rec _ _) e , (λ _ _ → cong (Maybe.rec _ _) e) , λ _ → cong (Maybe.rec _ _) e

-- エラーなしに終わる計算は、`Dead` なアドレスを `Dead` のままにする。
Stays : (A → Type) → Mem → Res A → Type
Stays T σ (ok x σ') = T x × (∀ a → Dead a σ → Dead a σ')
Stays _ _ (error _) = Unit

private
  anyLink : Ren
  anyLink _ _ = Unit

  Kept : (Ren → A → A → Type) → Unit → M A → M A → Type
  Kept {A = A} T _ m _ = ∀ H n → Stays (λ x → Σ[ y ∈ A ] T anyLink x y) (mem H n) (m (mem H n))

  -- 機械の計算の部品は、どれもこの性質を保つ。
  closed : Closed (λ (_ : Unit) → anyLink) Kept
  closed .pure-rel t _ _ = (_ , t) , λ _ d → d
  closed .fail-rel _ _ = tt
  closed .bind-rel {m = m} {k = k} hm hk H n with m (mem H n) | hm H n
  ... | error _ | _ = tt
  ... | ok x (mem H₁ n₁) | (_ , t) , g with k x (mem H₁ n₁) | hk (λ _ _ _ → tt) t H₁ n₁
  ... | error _ | _ = tt
  ... | ok _ _ | t' , g' = t' , λ a d → g' a (g a d)
  closed .alloc-rel {w = w} _ H n =
    (0 , tt) , λ _ (lt , e) → ≤-suc lt , insert-diff H w (λ p → <→≢ lt (sym p)) ∙ e
  closed .free-rel {a = p} _ H n with H p
  ... | nothing = tt
  ... | just w = (w , ValRel-refl (λ _ → tt) w) , λ a (lt , e) → lt , go a e
    where
    go : ∀ a → H a ≡ nothing → erase H p a ≡ nothing
    go a e with discreteℕ p a
    ... | yes _ = refl
    ... | no _ = e
  closed .load-rel {a = p} o _ H n with H p
  ... | nothing = tt
  ... | just r with focusAt o r
  ... | nothing = tt
  ... | just (w , _) = (w , ValRel-refl (λ _ → tt) w) , λ _ d → d
  closed .swap-rel {a = p} {w = w} o _ _ H n with H p | inspect H p
  ... | nothing | _ = tt
  ... | just r | [ live ]ᵢ with focusAt o r
  ... | nothing = tt
  ... | just (old , k) = (old , ValRel-refl (λ _ → tt) old) , λ a (lt , e) → lt ,
    insert-diff H (k w) (λ pa → ¬just≡nothing (sym live ∙ cong H pa ∙ e)) ∙ e

-- どの項を動かしても、`Dead` なアドレスは `Dead` のままである。
stays-dead : (e : Tm) (ρ : List Val) → Dead a (mem H n) → run e ρ (mem H n) ≡ ok w (mem H' n') →
  Dead a (mem H' n')
stays-dead {a = a} {H = H} {n = n} e ρ d p =
  subst (Stays _ (mem H n)) p (run-rel closed {x = tt} e (ValRels-refl (λ _ → tt) ρ) H n) .snd a d
