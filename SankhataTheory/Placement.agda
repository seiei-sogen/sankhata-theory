-- 論理的なヒープを、物理的なヒープに置く
--
-- 領域に、使い回さない論理的な番号を付ける。
-- 番号から物理的なアドレスへの付け替え `ren` は、部分写像である。
-- `Placed f ren H H'` は、番号の上のヒープ `H` が、`ren` の行き先に置いてあり、
-- 物理的なヒープ `H'` の残りがフレーム `f` であることを言う。
--
-- `H` に領域がある番号を、生きている番号と呼ぶ。
-- いくつもの番号が、一つのアドレスに行ってよい。ただし、そのうち生きている番号は高々一つである。
-- だから、解放したアドレスに別の領域を置いても、付け替えを広げるだけで済む (`placed-mono`)。
--
-- はじめ、表現の断片は、同じアドレスに置いてある (`placed-stay`)。
-- おわりに、表現関係は、論理的なヒープから、それを置いた物理的な断片に移る (`R-placed`)。
-- ここでは、機械も割り当て器も使わない。
module SankhataTheory.Placement where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just)
open import Cubical.Data.Nat using (suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Renaming
  using (Ren; ValRel; int; pair; inl; inr; addr; ValRel-mono; MaybeRel; MaybeRel-just; Image;
    R-transport)

private variable
  τ : Ty
  w w' : Val
  f h k H H' : Heap Val
  ren ren' : Heap Addr

-- 番号 `l` の行き先が、アドレス `p` である。
Sends : Heap Addr → Ren
Sends ren l p = ren l ≡ just p

-- アドレス `p` に、値 `c` を付け替えた中身の領域がある。それは、フレーム `f` の領域ではない。
Holds : Heap Val → Heap Addr → Heap Val → Addr → Val → Type
Holds f ren H' p c = Σ[ c' ∈ Val ] (H' p ≡ just c') × ValRel (Sends ren) c c' × (f p ≡ nothing)

-- アドレス `p` は、生きている番号の行き先である。
Occupied : Heap Addr → Heap Val → Addr → Type
Occupied ren H p = Σ[ l ∈ Addr ] Σ[ c ∈ Val ] (H l ≡ just c) × Sends ren l p

-- 論理的なヒープ `H` が、付け替え `ren` で、物理的なヒープ `H'` の中に置いてある。
record Placed (f : Heap Val) (ren : Heap Addr) (H H' : Heap Val) : Type where
  field
    -- 生きている番号には行き先があり、そこに対応する領域がある。
    cells : ∀ {l c} → H l ≡ just c → Σ[ p ∈ Addr ] Sends ren l p × Holds f ren H' p c
    -- 生きている二つの番号の行き先は異なる。解放した番号の行き先には、何も課さない。
    inj : ∀ {l l' c c' p} → H l ≡ just c → H l' ≡ just c' → Sends ren l p → Sends ren l' p → l ≡ l'
    -- 生きている番号の行き先のほかでは、物理的なヒープはフレームに等しい。
    rest : ∀ p → (H' p ≡ f p) ⊎ Occupied ren H p

open Placed

-- 生きている番号 `l` の行き先が `p` なら、`p` に対応する領域がある。
cell-at : ∀ {l p c} → Placed f ren H H' → H l ≡ just c → Sends ren l p → Holds f ren H' p c
cell-at {f = f} {H' = H'} hp e r =
  let (p' , r' , x) = hp .cells e
  in subst (λ p → Holds f _ H' p _) (just-inj p' _ (sym r' ∙ r)) x

-- 付け替えを広げても、置いてあることは変わらない。
placed-mono : ren ⊆ ren' → Placed f ren H H' → Placed f ren' H H'
placed-mono {ren = ren} {ren' = ren'} {H = H} s hp = record
  { cells = λ e → let (p , r , c' , e' , hc , ef) = hp .cells e in
      p , s _ _ r , c' , e' , ValRel-mono hc s , ef
  ; inj = λ e e' r r' → hp .inj e e' (back e r) (back e' r')
  ; rest = λ p → ⊎.map (λ x → x) (λ (l , c , e , r) → l , c , e , s _ _ r) (hp .rest p)
  }
  where
  back : ∀ {l c p} → H l ≡ just c → Sends ren' l p → Sends ren l p
  back e r = let (_ , r' , _) = hp .cells e in r' ∙ sym (s _ _ r') ∙ r

-- 番号 `l₀` と、その行き先 `p₀` の領域だけを、対応するものに取り替える。取り除いてもよい。
-- `p₀` はフレームの領域ではなく、`p₀` に行く生きている番号は、`l₀` のほかにないとする。
placed-update : ∀ {l₀ p₀} {H₁ H₁' : Heap Val} →
  Placed f ren H H' → Sends ren l₀ p₀ → f p₀ ≡ nothing →
  (∀ {l c} → H l ≡ just c → Sends ren l p₀ → l₀ ≡ l) →
  (∀ l → ¬ l₀ ≡ l → H₁ l ≡ H l) → (∀ p → ¬ p₀ ≡ p → H₁' p ≡ H' p) →
  MaybeRel (ValRel (Sends ren)) (H₁ l₀) (H₁' p₀) → Placed f ren H₁ H₁'
placed-update {f = f} {ren = ren} {l₀ = l₀} {p₀} {H₁} {H₁'} hp r₀ ef₀ alone eq eq' h₀ =
  record { cells = λ {l} → cells₁ l ; inj = λ {l} {l'} → inj₁ l l' ; rest = rest₁ }
  where
  cells₁ : ∀ l {c} → H₁ l ≡ just c → Σ[ p ∈ Addr ] Sends ren l p × Holds f ren H₁' p c
  cells₁ l e with discreteℕ l₀ l
  ... | yes q =
    let (c' , e' , hc) = MaybeRel-just (H₁ l₀) (H₁' p₀) (cong H₁ q ∙ e) h₀
    in p₀ , cong ren (sym q) ∙ r₀ , c' , e' , hc , ef₀
  ... | no ne =
    let e₀ = sym (eq l ne) ∙ e
        (p , r , c' , e' , x) = hp .cells e₀
    in p , r , c' , eq' p (λ q → ne (alone e₀ (r ∙ cong just (sym q)))) ∙ e' , x
  inj₁ : ∀ l l' {c c' p} → H₁ l ≡ just c → H₁ l' ≡ just c' → Sends ren l p → Sends ren l' p → l ≡ l'
  inj₁ l l' e e' r r' with discreteℕ l₀ l | discreteℕ l₀ l'
  ... | yes q | yes q' = sym q ∙ q'
  ... | yes q | no ne = sym q ∙ alone (sym (eq l' ne) ∙ e') (r' ∙ sym r ∙ cong ren (sym q) ∙ r₀)
  ... | no ne | yes q = sym (alone (sym (eq l ne) ∙ e) (r ∙ sym r' ∙ cong ren (sym q) ∙ r₀)) ∙ q
  ... | no ne | no ne' = hp .inj (sym (eq l ne) ∙ e) (sym (eq l' ne') ∙ e') r r'
  rest₁ : ∀ p → (H₁' p ≡ f p) ⊎ Occupied ren H₁ p
  rest₁ p with discreteℕ p₀ p
  ... | no ne = ⊎.map (eq' p ne ∙_)
    (λ (l , c , e , r) →
      l , c , eq l (λ q → ne (just-inj p₀ p (sym r₀ ∙ cong ren q ∙ r))) ∙ e , r) (hp .rest p)
  ... | yes q = go (H₁ l₀) (H₁' p₀) refl refl h₀
    where
    go : (o o' : Maybe Val) → H₁ l₀ ≡ o → H₁' p₀ ≡ o' → MaybeRel (ValRel (Sends ren)) o o' →
      (H₁' p ≡ f p) ⊎ Occupied ren H₁ p
    go (just c) _ e _ _ = inr (l₀ , c , e , r₀ ∙ cong just q)
    go nothing nothing _ e' _ = inl (cong H₁' (sym q) ∙ e' ∙ sym ef₀ ∙ cong f q)
    go nothing (just _) _ _ ()

-- 表現が所有する領域のアドレスには、上界がある。
R-bounded : ∀ {v} → R τ v w h → Σ[ n ∈ Addr ] Fresh h n
R-bounded (u64 ε) = 0 , fresh-empty 0
R-bounded (prod (sep _ r₁ r₂)) =
  let (n₁ , hn₁) = R-bounded r₁
      (n₂ , hn₂) = R-bounded r₂
  in n₁ + n₂ , fresh-union (fresh-mono hn₁ ≤SumLeft) (fresh-mono hn₂ ≤SumRight)
R-bounded (inl r) = R-bounded r
R-bounded (inr r) = R-bounded r
R-bounded (own {p = p} (sep _ pts r)) =
  let (n , hn) = R-bounded r
  in suc p + n , fresh-union (fresh-single {a = p} ≤SumLeft) (fresh-mono hn ≤SumRight)

-- 表現に現れるアドレスは、どれも断片に領域がある。
-- だから、断片の領域を動かさない付け替えは、機械の値も、断片の領域の中身も変えない。
R-fixed : ∀ {β : Ren} {v} → (∀ a c → h a ≡ just c → β a a) → R τ v w h →
  ValRel β w w × (∀ a c → h a ≡ just c → ValRel β c c)
R-fixed _ (u64 ε) = int , λ _ _ e → ⊥.rec (¬nothing≡just e)
R-fixed hβ (prod (sep {h₁ = h₁} {h₂ = h₂} d r₁ r₂)) =
  let (hw₁ , hc₁) = R-fixed (λ a c e → hβ a c (subset-union-left h₁ h₂ a c e)) r₁
      (hw₂ , hc₂) = R-fixed (λ a c e → hβ a c (subset-union-right d a c e)) r₂
  in pair hw₁ hw₂ , λ a c e → ⊎.rec (hc₁ a c) (hc₂ a c) (orElse≡just (h₁ a) (h₂ a) e)
R-fixed hβ (inl r) = let (hw , hc) = R-fixed hβ r in inl hw , hc
R-fixed hβ (inr r) = let (hw , hc) = R-fixed hβ r in inr hw , hc
R-fixed {β = β} hβ (own {w = w} {p = p} (sep {h₂ = k} d pts r)) =
  let (hw , hc) = R-fixed (λ a c e → hβ a c (subset-union-right d a c e)) r
  in addr (hβ p w (subset-union-left (single p w) k p w (single-same p w))) ,
     λ a c e → ⊎.rec
       (λ e₁ → subst (λ c → ValRel β c c)
         (just-inj w c (single-subset {H = λ _ → just w} {a = p} refl a c e₁)) hw)
       (hc a c) (orElse≡just (single p w a) (k a) e)

-- 断片 `h` の領域を動かさない付け替え。`h` に領域のない番号には、行き先がない。
stay : Heap Val → Heap Addr
stay h l = Maybe.rec nothing (λ _ → just l) (h l)

stay-sends : (h : Heap Val) → ∀ l c → h l ≡ just c → Sends (stay h) l l
stay-sends h l _ = cong (Maybe.rec nothing λ _ → just l)

-- 表現の断片 `h` は、`h` とフレームを合わせたヒープの中に、同じアドレスのまま置いてある。
placed-stay : ∀ {v} → R τ v w h → Disjoint h f → Placed f (stay h) h (h ∪ f)
placed-stay {h = h} {f = f} hR d = record
  { cells = λ {l} {c} e →
      l , stay-sends h l c e ,
      c , subset-union-left h f l c e , R-fixed (stay-sends h) hR .snd l c e ,
      ⊎.rec (λ e' → ⊥.rec (¬nothing≡just (sym e' ∙ e))) (λ ef → ef) (d l)
  ; inj = λ e e' r r' → fixed e r ∙ sym (fixed e' r')
  ; rest = λ p → go p (h p) refl
  }
  where
  fixed : ∀ {l c p} → h l ≡ just c → Sends (stay h) l p → l ≡ p
  fixed e r = just-inj _ _ (sym (stay-sends h _ _ e) ∙ r)
  go : ∀ p (o : Maybe Val) → h p ≡ o → ((h ∪ f) p ≡ f p) ⊎ Occupied (stay h) h p
  go p nothing e = inl (cong (λ o → orElse o (f p)) e)
  go p (just c) e = inr (p , c , e , stay-sends h p c e)

-- 論理的なヒープ `H` の像 `k` は、物理的なヒープから、フレームを除いた残りである。
image-frame : Placed f ren H H' → k ⊆ H' →
  Image (Sends ren) H k → Image (λ p l → Sends ren l p) k H → (H' ≡ k ∪ f) × Disjoint k f
image-frame {f = f} {H' = H'} {k = k} hp s im mi =
  funExt (λ p → go p (k p) refl .fst) , λ p → go p (k p) refl .snd
  where
  go : ∀ p (o : Maybe Val) → k p ≡ o → (H' p ≡ (k ∪ f) p) × ((k p ≡ nothing) ⊎ (f p ≡ nothing))
  go p (just d) e =
    let (_ , _ , r , ec) = im p d e
    in s p d e ∙ sym (subset-union-left k f p d e) , inr (cell-at hp ec r .snd .snd .snd)
  go p nothing e =
    ⊎.rec (λ q → q)
      (λ (l , c , ec , r) → let (_ , _ , r' , e') = mi l c ec in
        ⊥.rec (¬nothing≡just (sym e ∙ cong k (just-inj p _ (sym r ∙ r')) ∙ e')))
      (hp .rest p) ∙ sym (cong (λ o → orElse o (f p)) e) , inl e

-- 論理的なヒープ全体が `v` を表すなら、物理的なヒープからフレームを除いた残り `h` も `v` を表す。
R-placed : ∀ {v} → Placed f ren H H' → ValRel (Sends ren) w w' → R τ v w H →
  Σ[ h ∈ Heap Val ] R τ v w' h × (H' ≡ h ∪ f) × Disjoint h f
R-placed {H = H} hp hw r =
  let (h , r' , s , im , mi) = R-transport (hp .inj)
        (λ e r → let (c' , e' , hc , _) = cell-at hp e r in c' , e' , hc) hw r (subset-refl H)
  in h , r' , image-frame hp s im mi
