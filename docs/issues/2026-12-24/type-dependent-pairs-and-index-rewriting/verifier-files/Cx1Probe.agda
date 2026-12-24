-- 反例役 (台帳 1 番) の試し
--
-- 予想 `Adequate` と `AdequateCmd` (`DependentTyping`) を、具体的な導出と、割り当て器 `bump` の機械の実行で突く。
-- 反例は見つからなかった。ここにあるのは、次の三つである。
-- 潰れなかった試し (型の付いた項を動かして、エラーがなく、確保の回数が `allocsD` に等しいこと)。
-- 仮定を外したときに壊れる実行。`Hole` を外した予想は、偽であることまで示す (`no-hole-false`)。
-- 型や定義の弱い所の例 (純粋な値が決まらない型、到達しない枝)。
module SankhataTheory.Cx1Probe where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; nothing; just)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing using (Usage)
open import SankhataTheory.Heap
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Value
open import SankhataTheory.Rep using (R; R-copy; u64)
open import SankhataTheory.Allocator using (Allocator; bump)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentBorrow using (At)
open import SankhataTheory.DependentTyping
open import SankhataTheory.Machine word64 bump
open import SankhataTheory.Triple bump

zero' one two three five seven nine : Word64
zero' = fromℕ 0
one = fromℕ 1
two = fromℕ 2
three = fromℕ 3
five = fromℕ 5
seven = fromℕ 7
nine = fromℕ 9

U : Sem
U = ⌜ u64 ⌝

U-copy : {X : Type} (γ : X) → CopyS U
U-copy _ = R-copy {τ = u64} tt

inl≢inr : {X Y : Type} {x : X} {y : Y} → Path (X ⊎ Y) (inl x) (inr y) → ⊥
inl≢inr {X} {Y} p = subst pick p tt
  where
  pick : X ⊎ Y → Type
  pick (inl _) = Unit
  pick (inr _) = ⊥

-- 試し 1。借りた場所にある和の中身を、その場で、型の違う値に取り替える (`onSum` と `exchange`)。
-- 領域 0 に `inl 5` を入れ、中身の `5` を、新しく確保した領域 1 のアドレスと取り替える。

t1 : Tm
t1 = letIn (alloc (inl (lit five)))
  (borrow (var 0) (onSum (exchange (alloc (lit seven))) (ret (lit zero'))))

Γ₁ : Ctx
Γ₁ = ◇ ▹ (λ _ → Own (U ⊕ U))

c1-typed : HasCmdD Γ₁ (false ∷ []) (λ γ → (U ⊕ U) ∋ γ .snd)
  (onSum (exchange (alloc (lit seven))) (ret (lit zero')))
  (λ γ → split (γ .snd) (λ x p → (Own U ⊕ U) ∋ inl seven) (λ y p → (U ⊕ U) ∋ inr y))
  (λ γ → split (γ .snd) (λ x p → U ∋ x) (λ y p → U ∋ zero'))
c1-typed = onSum {A = λ _ → U} {B = λ _ → U} {s = λ γ → γ .snd}
  (exchange (alloc (lit (ghost (skip nil)))))
  (ret (lit (ghost (skip nil))))

t1-typed : HasTypeD ◇ [] t1 (λ _ → (Own (Own U ⊕ U) ▸ λ _ → U) ∋ (inl seven , five))
t1-typed = letIn nil (alloc (inl {A = λ _ → U} {B = λ _ → U} (lit nil)))
  (borrow {A = λ _ → U ⊕ U} (left nil) (var (here nil)) c1-typed)

-- 機械は、エラーなく止まる。結果は、領域 0 のアドレスと、古い中身 `5` の対である。
-- 領域 0 には `inl (addr 1)`、領域 1 には `7` が残る。
t1-run : Σ[ h ∈ Heap Val ] (run t1 [] init ≡ ok (pair (addr 0) (int five)) (mem h 2)) ×
  (h 0 ≡ just (inl (addr 1))) × (h 1 ≡ just (int seven)) × (h 2 ≡ nothing)
t1-run = _ , refl , refl , refl , refl

-- 確保の回数は、機械の `2` と合う。
t1-allocs : allocsD t1-typed tt ≡ 2
t1-allocs = refl

-- 試し 2。`Dependent` の `freeTagged` に、依存する型付けで型を付ける。
-- 枝の中で、証明の層の変数 (タグが `inl x` か `inr y` に等しいこと) を使って、第二成分の型を読み替える。

MB : Word64 ⊎ Word64 → Sem
MB (inl _) = Own U
MB (inr _) = U

move : ∀ {t t'} (p : t ≡ t') {y w h} → MB t .Rep y w h →
  MB t' .Rep (subst (λ t → MB t .Pure) p y) w h
move p {y} {w} {h} r =
  transport (λ i → MB (p i) .Rep (subst-filler (λ t → MB t .Pure) p y i) w h) r

Γ₀ : Ctx
Γ₀ = ◇ ▹ (λ _ → Own (U ⊕ U) ▸ MB)

Γ₂ : Ctx
Γ₂ = Γ₀ ▹ (λ _ → Own (U ⊕ U)) ▹ (λ γ → MB (γ .snd))

G₁ G₂ : ⟪ Γ₂ ▹ (λ _ → U) ⟫ → Type
G₁ γ = γ .fst .fst .snd ≡ inl (γ .snd)
G₂ γ = γ .fst .fst .snd ≡ inr (γ .snd)

scrut : HasTypeD Γ₂ (false ∷ true ∷ false ∷ []) (free (var 1)) (λ γ → (U ⊕ U) ∋ γ .fst .snd)
scrut = free {A = λ _ → U ⊕ U} (var (there tt (here (skip nil))))

br₁ : HasTypeD (Γ₂ ▹ (λ _ → U) ▹ᵍ G₁) (true ∷ true ∷ false ∷ false ∷ []) (free (var 1))
  (λ γ → U ∋ subst (λ t → MB t .Pure) (γ .snd) (γ .fst .fst .snd))
br₁ = free {A = λ _ → U}
  (sub (var (ghost (there U-copy (here (skip (skip nil)))))) (λ γ r → move (γ .snd) r))

br₂ : HasTypeD (Γ₂ ▹ (λ _ → U) ▹ᵍ G₂) (true ∷ true ∷ false ∷ false ∷ []) (var 1)
  (λ γ → U ∋ subst (λ t → MB t .Pure) (γ .snd) (γ .fst .fst .snd))
br₂ = sub (var (ghost (there U-copy (here (skip (skip nil)))))) (λ γ r → move (γ .snd) r)

body : HasTypeD Γ₂ (true ∷ true ∷ false ∷ [])
  (case (free (var 1)) (free (var 1)) (var 1))
  (λ γ → split (γ .fst .snd)
    (λ x p → U ∋ subst (λ t → MB t .Pure) p (γ .snd))
    (λ y p → U ∋ subst (λ t → MB t .Pure) p (γ .snd)))
body = case {A = λ _ → U} {B = λ _ → U} {s = λ γ → γ .fst .snd}
  (right (left (skip nil))) scrut br₁ br₂

ft-typed : HasTypeD Γ₀ (true ∷ []) freeTagged
  (λ γ → split (γ .snd .fst)
    (λ x p → U ∋ subst (λ t → MB t .Pure) p (γ .snd .snd))
    (λ y p → U ∋ subst (λ t → MB t .Pure) p (γ .snd .snd)))
ft-typed = letPair {A = λ _ → Own (U ⊕ U)} {B = λ _ → MB} {f = λ γ → γ .snd}
  (left nil) (var (here nil)) body

-- タグが `inl` の入力。領域 0 にタグ、領域 1 に中身がある。どちらも解放されて、中身が返る。
ft-run₁ : Σ[ h ∈ Heap Val ]
  (run freeTagged (pair (addr 0) (addr 1) ∷ [])
      (mem (single 0 (inl (int three)) ∪ single 1 (int nine)) 2)
    ≡ ok (int nine) (mem h 2)) ×
  (h 0 ≡ nothing) × (h 1 ≡ nothing)
ft-run₁ = _ , refl , refl , refl

-- タグが `inr` の入力。領域 0 にタグがあり、第二成分は機械整数である。
ft-run₂ : Σ[ h ∈ Heap Val ]
  (run freeTagged (pair (addr 0) (int nine) ∷ []) (mem (single 0 (inr (int three))) 1)
    ≡ ok (int nine) (mem h 1)) ×
  (h 0 ≡ nothing)
ft-run₂ = _ , refl , refl

ft-allocs : (allocsD ft-typed (tt , inl three , nine) ≡ 0) ×
  (allocsD ft-typed (tt , inr three , nine) ≡ 0)
ft-allocs = refl , refl

-- 枝を入れ替えた項は、タグが `inr` の入力で、機械整数を解放しようとして止まる。
-- この項に上の型が付けば反例になるが、付ける導出は書けなかった。
swapped : Tm
swapped = letPair (var 0) (case (free (var 1)) (var 1) (free (var 1)))

swapped-run : run swapped (pair (addr 0) (int nine) ∷ []) (mem (single 0 (inr (int three))) 1)
  ≡ error stuck
swapped-run = refl

-- 弱い所の例

-- 到達しない枝には、エラーになる項にも型が付く。枝の文脈の、証明の層の変数の型が空だからである。
-- 予想は、その枝については何も言わない。機械はその枝を動かさないので、反例にはならない。
dead : Tm
dead = case (inl (lit zero')) (var 0) (free (lit zero'))

dead-typed : HasTypeD ◇ [] dead (λ _ → U ∋ zero')
dead-typed = case {A = λ _ → U} {B = λ _ → U} {s = λ _ → inl zero'} nil
  (inl (lit nil))
  (var (ghost (here nil)))
  (free {A = λ _ → U} {f = λ _ → zero'}
    (sub (lit (ghost (copy U-copy nil))) (λ γ r → ⊥.rec (inl≢inr (γ .snd)))))

dead-run : run dead [] init ≡ ok (int zero') init
dead-run = refl

-- 表現が純粋な値を区別しない型では、同じ項に、違う純粋な値で型が付く。
-- 予想の「結果が `P γ .val` を表す」は、この型では中身がない。
Blind : Sem
Blind .Pure = Bool
Blind .Rep _ _ = emp

blind-true : HasTypeD ◇ [] (lit zero') (λ _ → Blind ∋ true)
blind-true = sub (lit nil) (λ _ → R-copy {τ = u64} tt)

blind-false : HasTypeD ◇ [] (lit zero') (λ _ → Blind ∋ false)
blind-false = sub (lit nil) (λ _ → R-copy {τ = u64} tt)

-- どの断片も表現とする型へは、何でも読み替えられる。確保した領域を持ったままでも型が付く。
Top : Sem
Top .Pure = Unit
Top .Rep _ _ _ = Unit

top-typed : HasTypeD ◇ [] (alloc (lit zero')) (λ _ → Top ∋ tt)
top-typed = sub (alloc (lit nil)) (λ _ _ → tt)

-- 仮定を外したときに壊れる実行

-- 型付けを外す。機械整数を解放しようとして止まる。`sub` の含意の条件を外しても、この項に型が付く。
no-typing : run (free (lit zero')) [] init ≡ error stuck
no-typing = refl

-- 事前条件の `REnvD` を外す。環境にない変数を引いて止まる。
no-env : run (var 0) [] init ≡ error stuck
no-env = refl

-- `SplitD` の `both` の `CopyS` を外すと、同じ `Own` の値を二度使う項に型が付く。二度目の解放で止まる。
no-copy-split : run (letIn (alloc (lit one)) (pair (free (var 0)) (free (var 0)))) [] init
  ≡ error (invalidFree 0)
no-copy-split = refl

-- `DiscardD` の `copy` の `CopyS` を外すと、`Own` の値を捨てる項に機械整数の型が付く。
-- 領域 0 が残るので、結果の断片は空でなく、機械整数の表現にならない。
no-copy-discard : Σ[ h ∈ Heap Val ]
  (run (letIn (alloc (lit one)) (lit two)) [] init ≡ ok (int two) (mem h 1)) ×
  (h 0 ≡ just (int one))
no-copy-discard = _ , refl , refl

-- `AdequateCmd` の事前条件の `At` を外す。領域のないアドレスを書き換えて止まる。
no-at : runCmd (exchange (lit zero')) (0 , []) [] init ≡ error (invalidAccess 0)
no-at = refl

-- 三つ組の `Valid` を外す。割り当て器の状態がヒープに合わないと、確保が、フレームの領域 0 を上書きする。
no-valid : Σ[ h ∈ Heap Val ]
  (run (alloc (lit zero')) [] (mem (single 0 (int five)) 0) ≡ ok (addr 0) (mem h 1)) ×
  (h 0 ≡ just (int zero'))
no-valid = _ , refl , refl

-- 三つ組の `Disjoint` を外す。断片とフレームが領域 0 で重なると、解放が、フレームの領域も消す。
no-disjoint : Σ[ h ∈ Heap Val ]
  (run (free (var 0)) (addr 0 ∷ []) (mem (single 0 (int one) ∪ single 0 (int two)) 1)
    ≡ ok (int one) (mem h 1)) ×
  (h 0 ≡ nothing)
no-disjoint = _ , refl , refl

-- `AdequateCmd` から `Hole o C` を外した主張。
NoHole : Type₁
NoHole = ∀ {Γ u c o} {P P' Q : ⟪ Γ ⟫ → Typed} (d : HasCmdD Γ u P c P' Q) (γ : ⟪ Γ ⟫)
  (ρ : List Val) (p : Addr) (C : Val → Val) →
  CountedTriple (allocsCmdD d γ) (At p C (P γ .ty) (P γ .val) ∗ REnvD Γ u γ ρ)
    (runCmd c (p , o) ρ) (λ r → At p C (P' γ .ty) (P' γ .val) ∗ rep (Q γ) r)

-- これは偽である。領域 0 に機械整数 `5` があるとき、位置 `π₁` を書き換えようとして、機械は止まる。
no-hole-false : NoHole → ⊥
no-hole-false H =
  let (_ , _ , _ , e , _) =
        H {o = π₁ ∷ []} d tt [] 0 (λ w → w) .spec h₀ ∅ 1 pre₀ (disjoint-empty-right h₀) valid
  in ok≢error (sym e)
  where
  d : HasCmdD ◇ [] (λ _ → U ∋ five) (exchange (lit zero')) (λ _ → U ∋ zero') (λ _ → U ∋ five)
  d = exchange (lit nil)

  h₀ : Heap Val
  h₀ = single 0 (int five) ∪ ∅

  pre₀ : (At 0 (λ w → w) U five ∗ REnvD ◇ [] tt []) h₀
  pre₀ = sep-emp⁻ (int five , sep (disjoint-empty-right _) pts (u64 ε))

  valid : Fresh (h₀ ∪ ∅) 1
  valid = fresh-union (fresh-union (fresh-single ≤-refl) (fresh-empty 1)) (fresh-empty 1)

-- 試し 3。対の成分と、その先の領域を、続けて貸す (`seq`、`onFst`、`onSnd`、`onOwn`、`pre`、`post`)。
-- 第一成分は、型の違う値 (`inr 4`) に取り替える。第二成分の先の領域には、古い第一成分に `1` を足して入れる。

four : Word64
four = fromℕ 4

t3 : Tm
t3 = letIn (alloc (pair (lit three) (alloc (lit nine))))
  (borrow (var 0)
    (seq (onFst (exchange (inr (lit four))))
      (onSnd (onOwn (exchange (binop add (var 0) (lit one)))))))

Γ₃ : Ctx
Γ₃ = ◇ ▹ (λ _ → Own (U ▸ λ _ → Own U))

c31 : HasCmdD Γ₃ (false ∷ []) (λ γ → (U ▸ λ _ → Own U) ∋ γ .snd)
  (onFst (exchange (inr (lit four))))
  (λ γ → ((U ⊕ U) ▸ λ _ → Own U) ∋ (inr four , γ .snd .snd)) (λ γ → U ∋ γ .snd .fst)
c31 = onFst {A = λ _ → U} {B = λ _ _ → Own U} {v = λ γ → γ .snd}
  (exchange (inr {A = λ _ → U} {B = λ _ → U} (lit (skip nil))))

c32 : HasCmdD (Γ₃ ▹ (λ _ → U)) (true ∷ false ∷ [])
  (λ γ → ((U ⊕ U) ▸ λ _ → Own U) ∋ (inr four , γ .fst .snd .snd))
  (onSnd (onOwn (exchange (binop add (var 0) (lit one)))))
  (λ γ → ((U ⊕ U) ▸ λ _ → Own U) ∋ (inr four , eval add (γ .snd) one))
  (λ γ → U ∋ γ .fst .snd .snd)
c32 = onSnd {A = λ _ → U ⊕ U} {B = λ _ _ → Own U} {v = λ γ → inr four , γ .fst .snd .snd}
  (onOwn {A = λ _ → U} {x = λ γ → γ .fst .snd .snd}
    (exchange (binop (left (skip nil)) (var (here (skip nil))) (lit (skip (skip nil))))))

c3-typed : HasCmdD Γ₃ (false ∷ []) (λ γ → (U ▸ λ _ → Own U) ∋ γ .snd)
  (seq (onFst (exchange (inr (lit four))))
    (onSnd (onOwn (exchange (binop add (var 0) (lit one))))))
  (λ γ → ((U ⊕ U) ▸ λ _ → Own U) ∋ (inr four , eval add (γ .snd .fst) one))
  (λ γ → U ∋ γ .snd .snd)
c3-typed = pre {P = λ γ → (U ▸ λ _ → Own U) ∋ γ .snd} (λ γ r → r)
  (post (seq (skip nil) c31 c32) (λ γ r → r) (λ γ r → r))

t3-typed : HasTypeD ◇ [] t3
  (λ _ → (Own ((U ⊕ U) ▸ λ _ → Own U) ▸ λ _ → U) ∋ ((inr four , eval add three one) , nine))
t3-typed = letIn nil
  (alloc (pair {A = λ _ → U} {B = λ _ _ → Own U} nil (lit nil) (alloc (lit nil))))
  (borrow {A = λ _ → U ▸ λ _ → Own U} (left nil) (var (here nil)) c3-typed)

t3-run : Σ[ h ∈ Heap Val ] (run t3 [] init ≡ ok (pair (addr 1) (int nine)) (mem h 2)) ×
  (h 0 ≡ just (int four)) × (h 1 ≡ just (pair (inr (int four)) (addr 0))) × (h 2 ≡ nothing)
t3-run = _ , refl , refl , refl , refl

t3-allocs : allocsD t3-typed tt ≡ 2
t3-allocs = refl

-- 試し 4。`replace` で、領域の中身を、型の違う値 (新しく確保した領域のアドレス) に取り替える。

t4 : Tm
t4 = letIn (alloc (lit one)) (replace (var 0) (alloc (lit two)))

t4-typed : HasTypeD ◇ [] t4 (λ _ → (Own (Own U) ▸ λ _ → U) ∋ (two , one))
t4-typed = letIn nil (alloc (lit nil))
  (replace {A = λ _ → U} (left nil) (var (here nil)) (alloc (lit (skip nil))))

t4-run : Σ[ h ∈ Heap Val ] (run t4 [] init ≡ ok (pair (addr 0) (int one)) (mem h 2)) ×
  (h 0 ≡ just (addr 1)) × (h 1 ≡ just (int two))
t4-run = _ , refl , refl , refl

t4-allocs : allocsD t4-typed tt ≡ 2
t4-allocs = refl

-- 規則 `onFst` は、返したときの第二成分の型を、もとの添字のままにする。
-- 新しい添字で決まる型にしていたら、次の項に型が付く。添字を `inr` から `inl` に書き換えたあと、
-- 第二成分の機械整数を、領域を所有する値として解放しようとして、機械は止まる。
bad-index : Tm
bad-index = letIn (alloc (pair (inr (lit three)) (lit nine)))
  (letPair (borrow (var 0) (onFst (exchange (inl (lit zero')))))
    (letPair (free (var 1)) (case (var 1) (free (var 1)) (var 1))))

bad-index-run : run bad-index [] init ≡ error stuck
bad-index-run = refl

-- 規則の前提を外したときに付く型
--
-- 次の三つは、いまの規則のままで、前提の証明だけを仮定として受け取る導出である。
-- 前提を規則から外せば、仮定なしで同じ導出が書ける。その項は、上の実行のとおり、
-- エラーで止まるか (`no-copy-split`、`no-typing`)、領域を残す (`no-copy-discard`)。

-- `SplitD` の `both` の `CopyS` があれば、二重解放の項に型が付く。
double-free-typed : ((γ : ⟪ ◇ ⟫) → CopyS (Own U)) →
  HasTypeD ◇ [] (letIn (alloc (lit one)) (pair (free (var 0)) (free (var 0))))
    (λ _ → (U ▸ λ _ → U) ∋ (one , one))
double-free-typed c = letIn nil (alloc (lit nil))
  (pair {A = λ _ → U} {B = λ _ _ → U} (both c nil)
    (free {A = λ _ → U} (var (here nil))) (free {A = λ _ → U} (var (here nil))))

-- `DiscardD` の `copy` の `CopyS` があれば、領域を捨てる項に、機械整数の型が付く。
leak-typed : ((γ : ⟪ ◇ ⟫) → CopyS (Own U)) →
  HasTypeD ◇ [] (letIn (alloc (lit one)) (lit two)) (λ _ → U ∋ two)
leak-typed c = letIn nil (alloc (lit nil)) (lit (copy c nil))

-- `sub` の含意があれば、機械整数を解放する項に型が付く。
cast-typed : ((γ : ⟪ ◇ ⟫) → ∀ {w} → rep (U ∋ zero') w ⊢ rep (Own U ∋ zero') w) →
  HasTypeD ◇ [] (free (lit zero')) (λ _ → U ∋ zero')
cast-typed k = free {A = λ _ → U} {f = λ _ → zero'} (sub (lit nil) k)

-- 予想が `bump` で成り立つなら、上の二重解放の導出はない。つまり、`both` の `CopyS` は外せない。
-- 事前条件 (空の環境、空のヒープ、はじめの状態) は満たせるので、予想はここで空虚ではない。
adequate→linear : Adequate bump → ((γ : ⟪ ◇ ⟫) → CopyS (Own U)) → ⊥
adequate→linear ad c =
  let (_ , _ , _ , e , _) =
        ad (double-free-typed c) tt [] .spec ∅ ∅ 0 ε (disjoint-empty-left ∅)
          (fresh-union (fresh-empty 0) (fresh-empty 0))
  in ok≢error (sym e)
