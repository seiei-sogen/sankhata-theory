-- 降下
--
-- 機械の計算 `m : Val → M Val` が、`σ` の表現を `τ` の表現に移すとする。
-- つまり、`σ` のどの表現から、どのフレームと割り当て器の状態のもとで始めても、
-- エラーなく停止し、フレームを変えず、何も残さずに `τ` の表現を返す。
-- このとき `m` が純粋な関数 `⟦ σ ⟧ → ⟦ τ ⟧` を計算するかを考える。
--
-- 計算する純粋な関数は、高々一つである (`descent-unique`)。割り当て器 `L` は何でもよい。
-- 型の付いた項では、それは導出の純粋な意味である (`denote-unique`)。
--
-- 計算する純粋な関数があることは、`L` がアドレスの付け替えについて不変なときに示す (`Renamable L`)。
-- `m` も付け替えについて不変なら、`m` が計算する純粋な関数がちょうど一つある (`descent`)。
-- どの項の実行も不変なので、項についても、型が付くかどうかによらず、同じことが言える
-- (`run-descent`)。
-- `Renamable L` は、解放したアドレスを再利用する `lifo` でも成り立つ (`Reuse.lifo-renamable`)。
--
-- 計算についての仮定も、割り当て器についての仮定も、ただ外すことはできない。
-- 不変でない計算の反例は `NotInvariant` に、不変でない割り当て器の反例は `Reuse` にある。
-- どちらの仮定も十分条件である。必要だとは示していない。
open import SankhataTheory.Allocator

module SankhataTheory.Descent (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import SankhataTheory.Syntax
open import SankhataTheory.Typing
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Renaming
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Symbolic L using (denote-computes)
open import SankhataTheory.Coherence L

open Allocator L

private variable
  σ τ : Ty
  e : Tm

-- 同じ計算が計算する二つの純粋な関数は等しい。この向きには不変性は要らない。
descent-unique : {τ : ⟦ σ ⟧ → Ty} {m : Val → M Val} {f g : (v : ⟦ σ ⟧) → ⟦ τ v ⟧} →
  (∀ v w → Triple (R σ v w) (m w) (R (τ v) (f v))) →
  (∀ v w → Triple (R σ v w) (m w) (R (τ v) (g v))) → f ≡ g
descent-unique {σ = σ} hf hg = funExt λ v →
  let (w , h , s , hR , hd , hv) = R-exists σ v start-valid
      (_ , _ , _ , e₁ , _ , _ , r₁) = hf v w .spec h ∅ s hR hd hv
      (_ , _ , _ , e₂ , _ , _ , r₂) = hg v w .spec h ∅ s hR hd hv
  in R-agree e₁ e₂ r₁ r₂

-- 型の付いた項では、機械が計算するただ一つの純粋な関数は、導出の純粋な意味である。
denote-unique : (d : HasType (σ ∷ []) (true ∷ []) e τ) {g : ⟦ σ ⟧ → ⟦ τ ⟧} →
  (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (g v))) → g ≡ (λ v → denote d (v , tt))
denote-unique {τ = τ} d hg = descent-unique {τ = λ _ → τ} hg (denote-computes d)

module _ (E : Renamable L) where
  open Renamable E
  open import SankhataTheory.Invariance L E
  open MemRel

  -- 不変な計算が `v` の表現から作る結果は、一つの純粋な値 `y` を表す。
  -- `y` は、入力の表現にも、フレームにも、割り当て器の状態にもよらない。
  descent-value : {m : Val → M Val} → AddrInvariant m → (v : ⟦ σ ⟧) →
    (∀ w → Triple (R σ v w) (m w) (λ r → ex λ y → R τ y r)) →
    Σ[ y ∈ ⟦ τ ⟧ ] (∀ w → Triple (R σ v w) (m w) (R τ y))
  descent-value {σ = σ} {τ = τ} hinv v hm =
    let (w₀ , h₀ , s₀ , hR₀ , hd₀ , hv₀) = R-exists σ v start-valid
        (_ , h₀' , _ , e₀ , _ , _ , y , hy) = hm w₀ .spec h₀ ∅ s₀ hR₀ hd₀ hv₀
    in y , λ w → triple λ h F s hR hd hv →
      let (r , h' , s' , e , hd' , hv' , y' , hy') = hm w .spec h F s hR hd hv
          (β , hb , hw , hl) = R-iso hR hR₀
          linked : Linked β (h ∪ F) (h₀ ∪ ∅)
          linked a b hab = let (c , c₀ , ec , ec₀ , hc) = hl a b hab in
            c , c₀ , subset-union-left h F a c ec , subset-union-left h₀ ∅ b c₀ ec₀ , hc
          hσ : MemRel β (mem (h ∪ F) s) (mem (h₀ ∪ ∅) s₀)
          hσ = record
            { bij = hb
            ; state = live-rel hv hv₀ linked
            ; cells = λ hab → let (_ , _ , ec , ec₀ , hc) = linked _ _ hab in
                subst2 (MaybeRel (ValRel β)) (sym ec) (sym ec₀) hc
            }
          (_ , _ , hr , hσ') = subst2 (ResRel MemRel ValRel β) e e₀ (hinv β w w₀ hw .rel _ _ hσ)
          (_ , hR₂ , hs , _) =
            R-transport (λ _ _ → hσ' .bij .Bij.inj) (λ e h → MaybeRel-just _ _ e (hσ' .cells h))
              hr hy' (subset-union-left h' F)
          ey = R-precise hR₂ hy hs (subset-union-left h₀' ∅) .fst
      in r , h' , s' , e , hd' , hv' , subst (λ y → R τ y r h') ey hy'

  -- 降下。
  -- 不変な計算 `m` が、`σ` のどの値 `v` の表現も `τ v` の表現に移すとする。
  -- このとき、`m` が計算する純粋な関数 `f : (v : ⟦ σ ⟧) → ⟦ τ v ⟧` がちょうど一つある。
  -- `m` は、`v` を表すどの入力からも、フレームを保ち、何も漏らさずに、`f v` を表す結果を作る。
  --
  -- 存在は `Σ` で述べるので、`f` は証明から取り出せる。選択公理は使わない。
  descent : {τ : ⟦ σ ⟧ → Ty} {m : Val → M Val} → AddrInvariant m →
    (∀ v w → Triple (R σ v w) (m w) (λ r → ex λ y → R (τ v) y r)) →
    Σ[ f ∈ ((v : ⟦ σ ⟧) → ⟦ τ v ⟧) ] (∀ v w → Triple (R σ v w) (m w) (R (τ v) (f v))) ×
      (∀ g → (∀ v w → Triple (R σ v w) (m w) (R (τ v) (g v))) → g ≡ f)
  descent {τ = τ} hinv hm =
    (λ v → descent-value hinv v (hm v) .fst) , (λ v → descent-value hinv v (hm v) .snd) ,
    λ _ hg → descent-unique {τ = τ} hg λ v → descent-value hinv v (hm v) .snd

  -- 機械が決める純粋な意味。
  -- 項 `e` の実行が `σ` の表現を `τ` の表現に移すなら、`e` が計算する純粋な関数がちょうど一つある。
  -- `e` に型が付く必要はない。
  run-descent : (e : Tm) →
    (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (λ r → ex λ y → R τ y r)) →
    Σ[ f ∈ (⟦ σ ⟧ → ⟦ τ ⟧) ] (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (f v))) ×
      (∀ g → (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (g v))) → g ≡ f)
  run-descent {τ = τ} e = descent {τ = λ _ → τ} (run-invariant e)
