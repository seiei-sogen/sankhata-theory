-- 解放したアドレスを使い直さない機械
--
-- 割り当て器 `bump` の機械を空のヒープから動かすと、解放後の読み書きと二重解放は、必ずメモリエラーになる。
-- 解放に成功したアドレスは、もう確保されず、領域も持たない (`freed-dead`)。
-- そのあとにどの項や手続きを動かしても、このことは変わらない (`run-keeps`、`runCmd-keeps`)。
-- そのアドレスの解放、書き換え、読み込みは、どれもメモリエラーになる (`dead-errors`)。
-- これをつないだ形が `after-free` である。項に型が付く必要はない。
--
-- だから、この実行がメモリエラーを起こさないなら、解放後の読み書きも二重解放も起きていない。
-- 解放した領域を借りるだけで、読み書きをしない手続きは、エラーにならない (`lend-freed`)。
-- アドレスを使い直す機械では、解放後の書き換えも、エラーにならないことがある
-- (`Reuse` の `run-useAfterFree-lifo`)。
module SankhataTheory.NoReuse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List; [])
open import Cubical.Data.Maybe as Maybe using (nothing; just; ¬just≡nothing)
open import Cubical.Data.Nat using (suc; discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-sucℕ; ≤-suc; <→≢; splitℕ-<)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using ()
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.Value
open import SankhataTheory.Allocator
open import SankhataTheory.Renaming using (Ren; ValRel-refl; ValRels-refl)
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Simulation bump bump

open Closed

private variable
  A : Type
  H H' H₁ H₂ H₃ : Heap Val
  n n' n₁ n₂ n₃ a : Addr
  w w₁ w₂ w₃ : Val

-- `a` は、もう確保されず、いま領域を持たない。`n` は、次に確保するアドレスである。
Dead : Addr → Mem → Type
Dead a (mem H n) = (a < n) × (H a ≡ nothing)

-- アドレス `a` の解放、書き換え、読み込みは、どれもメモリエラーになる。
Faults : Addr → Mem → Type
Faults a σ =
  (M.free a σ ≡ error (invalidFree a)) ×
  (∀ o w → M.swap (a , o) w σ ≡ error (invalidAccess a)) ×
  (∀ o → M.load (a , o) σ ≡ error (invalidAccess a))

dead-errors : Dead a (mem H n) → Faults a (mem H n)
dead-errors (_ , e) =
  cong (Maybe.rec _ _) e , (λ _ _ → cong (Maybe.rec _ _) e) , λ _ → cong (Maybe.rec _ _) e

-- 解放に成功したアドレスは、`Dead` である。割り当て器の状態がヒープに合っていることを仮定する。
freed-dead : Fresh H n → M.free a (mem H n) ≡ ok w (mem H' n') → Dead a (mem H' n')
freed-dead {H = H} {n = n} {a = a} hf p with H a | inspect H a
... | nothing | _ = ⊥.rec (ok≢error (sym p))
... | just _ | [ live ]ᵢ = subst (Dead a) (ok-inj-mem p) (below , erase-same H a)
  where
  below : a < n
  below = ⊎.rec (λ lt → lt) (λ le → ⊥.rec (¬just≡nothing (sym live ∙ hf a le))) (splitℕ-< a n)

-- 割り当て器の状態はヒープに合ったままで、`Dead` なアドレスは `Dead` のままである。
Keeps : Mem → Mem → Type
Keeps (mem H n) (mem H' n') =
  (Fresh H n → Fresh H' n') × (∀ a → Dead a (mem H n) → Dead a (mem H' n'))

private
  Stays : (A → Type) → Mem → Res A → Type
  Stays T σ (ok x σ') = T x × Keeps σ σ'
  Stays _ _ (error _) = Unit

  anyLink : Ren
  anyLink _ _ = Unit

  Kept : (Ren → A → A → Type) → Unit → M A → M A → Type
  Kept {A = A} T _ m _ = ∀ H n → Stays (λ x → Σ[ y ∈ A ] T anyLink x y) (mem H n) (m (mem H n))

  -- 機械の計算の部品は、どれもこの性質を持つ。
  closed : Closed (λ (_ : Unit) → anyLink) Kept
  closed .pure-rel t _ _ = (_ , t) , (λ f → f) , λ _ d → d
  closed .fail-rel _ _ = tt
  closed .bind-rel {m = m} {k = k} hm hk H n with m (mem H n) | hm H n
  ... | error _ | _ = tt
  ... | ok x (mem H₁ n₁) | (_ , t) , f , g with k x (mem H₁ n₁) | hk (λ _ _ _ → tt) t H₁ n₁
  ... | error _ | _ = tt
  ... | ok _ (mem _ _) | t' , f' , g' = t' , (λ z → f' (f z)) , λ a d → g' a (g a d)
  closed .alloc-rel {w = w} _ H n =
    (0 , tt) ,
    (λ f → subst (λ h → Fresh h (suc n)) (sym (insert≡single-union H n w))
      (fresh-union (fresh-single ≤-refl) (fresh-mono f ≤-sucℕ))) ,
    λ _ (lt , e) → ≤-suc lt , insert-diff H w (λ p → <→≢ lt (sym p)) ∙ e
  closed .free-rel {a = p} _ H n with H p
  ... | nothing = tt
  ... | just w =
    (w , ValRel-refl (λ _ → tt) w) , (λ f a le → go a (f a le)) , λ a (lt , e) → lt , go a e
    where
    go : ∀ a → H a ≡ nothing → erase H p a ≡ nothing
    go a e with discreteℕ p a
    ... | yes _ = refl
    ... | no _ = e
  closed .load-rel {a = p} o _ H n with H p
  ... | nothing = tt
  ... | just r with focusAt o r
  ... | nothing = tt
  ... | just (w , _) = (w , ValRel-refl (λ _ → tt) w) , (λ f → f) , λ _ d → d
  closed .swap-rel {a = p} {w = w} o _ _ H n with H p | inspect H p
  ... | nothing | _ = tt
  ... | just r | [ live ]ᵢ with focusAt o r
  ... | nothing = tt
  ... | just (old , k) =
    (old , ValRel-refl (λ _ → tt) old) , (λ f a le → same a (f a le)) ,
    λ a (lt , e) → lt , same a e
    where
    same : ∀ a → H a ≡ nothing → insert H p (k w) a ≡ nothing
    same a e = insert-diff H (k w) (λ pa → ¬just≡nothing (sym live ∙ cong H pa ∙ e)) ∙ e

-- どの項を動かしても、この二つのことは変わらない。
run-keeps : (e : Tm) (ρ : List Val) → run e ρ (mem H n) ≡ ok w (mem H' n') →
  Keeps (mem H n) (mem H' n')
run-keeps {H = H} {n = n} e ρ p =
  subst (Stays _ (mem H n)) p (run-rel closed {x = tt} e (ValRels-refl (λ _ → tt) ρ) H n) .snd

-- 借りた場所を使う手続きについても、同じことが言える。
runCmd-keeps : (c : Cmd) (p : Place) (ρ : List Val) → runCmd c p ρ (mem H n) ≡ ok w (mem H' n') →
  Keeps (mem H n) (mem H' n')
runCmd-keeps {H = H} {n = n} c (b , o) ρ p =
  subst (Stays _ (mem H n)) p
    (runCmd-rel closed {x = tt} {a = b} {b = b} c o tt (ValRels-refl (λ _ → tt) ρ) H n) .snd

-- 空のヒープから `e₁` を動かし、アドレス `a` を解放し、`e₂` を動かす。
-- そのあとの `a` の解放、書き換え、読み込みは、どれもメモリエラーになる。
after-free : (e₁ e₂ : Tm) (ρ₁ ρ₂ : List Val) →
  run e₁ ρ₁ init ≡ ok w₁ (mem H₁ n₁) →
  M.free a (mem H₁ n₁) ≡ ok w₂ (mem H₂ n₂) →
  run e₂ ρ₂ (mem H₂ n₂) ≡ ok w₃ (mem H₃ n₃) →
  Faults a (mem H₃ n₃)
after-free {H₁ = H₁} {a = a} {H₃ = H₃} e₁ e₂ ρ₁ ρ₂ p q r =
  dead-errors {H = H₃}
    (run-keeps e₂ ρ₂ r .snd a (freed-dead {H = H₁} (run-keeps e₁ ρ₁ p .fst (fresh-empty 0)) q))

-- 解放した領域を借りても、読み書きをしなければ、エラーにならない。
lend-freed : Σ[ σ ∈ Mem ]
  run (letIn (alloc (lit (fromℕ 1))) (letIn (free (var 0)) (borrow (var 1) (ret (lit (fromℕ 7))))))
    [] init ≡ ok (pair (addr 0) (int (fromℕ 7))) σ
lend-freed = _ , refl
