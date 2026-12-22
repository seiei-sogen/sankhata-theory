-- 再利用しない機械から、ほかの割り当て器の機械へ
--
-- 解放したアドレスを再利用しない機械 (`bump`) で、項が純粋な関数 `f` を計算するとする。
-- このとき、その項は、どの割り当て器 `L` の機械でも `f` を計算する (`transfer`)。
-- 確保の回数も同じである (`transfer-counted`)。項に型が付く必要はない。
-- これで、降下の定理を `L` の機械について述べ直せる (`run-transfer`)。
--
-- 再利用しない機械のアドレスを、領域の論理的な番号とみる。
-- 二つの機械を並べて動かすと、再利用しない機械のヒープは、いつも `L` の機械のヒープの中に置いてある
-- (`Placement`)。番号からアドレスへの付け替えは、確保のたびに広がるだけである。
-- 機械の基本操作は、この対応を保つ。項についての帰納法は `Simulation` にある。
--
-- 解放した番号を使う項では、`L` の機械だけがエラーを起こさずに進むことがある。
-- そのとき、再利用しない機械はエラーで止まるので、仮定が成り立たない。
open import SankhataTheory.Allocator

module SankhataTheory.Transfer (L : Allocator) where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Maybe as Maybe using (Maybe; nothing; just; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; suc; _+_; discreteℕ; inj-+m)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import SankhataTheory.Syntax
open import SankhataTheory.Pure
open import SankhataTheory.Heap
open import SankhataTheory.HProp
open import SankhataTheory.Value
open import SankhataTheory.Rep
open import SankhataTheory.Machine word64 L
open import SankhataTheory.Triple L
open import SankhataTheory.Renaming
  using (Ren; ValRel; ValRel-mono; MaybeRel; MaybeRel-just; focusAt-rel; bump-renamable)
open import SankhataTheory.Simulation bump L
open import SankhataTheory.Placement
open import SankhataTheory.Optimal using (uniform-optimal)
open import SankhataTheory.Descent L using (descent-unique)
open import SankhataTheory.Descent bump using (run-descent)
import SankhataTheory.Symbolic

open Allocator L
open SankhataTheory.Symbolic L using (Computes; computes-uniform)
open Placed
open Closed using (run-rel)

-- 再利用しない機械と、その三つ組。`Bump` の付かない名前は、割り当て器 `L` の機械のものである。
module Bump where
  open import SankhataTheory.Machine word64 bump public
  open import SankhataTheory.Triple bump public

private variable
  A B : Type
  σ τ : Ty
  w w' : Val
  ren ren' : Heap Addr

private
  -- アドレス `a` に領域がある断片は、その領域と残りとの合併である。
  -- 残り `k` は、`a` のほかのアドレスで `h` に等しければよい。
  take-cell : ∀ {a w} {h k : Heap Val} → h a ≡ just w → (∀ b → ¬ a ≡ b → k b ≡ h b) →
    h ≡ single a w ∪ k
  take-cell {a = a} {w = w} {h} {k} e hk = funExt go
    where
    go : ∀ b → h b ≡ (single a w ∪ k) b
    go b with discreteℕ a b
    ... | yes q = cong h (sym q) ∙ e
    ... | no ne = sym (hk b ne)

-- フレーム `f` と、始めたときの二つの割り当て器の状態 `n₀` と `s₀` を固定する。
module _ (f : Heap Val) (n₀ : Addr) (s₀ : State) where

  -- 再利用しない機械のメモリ `σ` が、`L` の機械のメモリ `σ'` の中に置いてある。
  record Sim (ren : Heap Addr) (σ : Bump.Mem) (σ' : Mem) : Type where
    field
      placed : Placed f ren (σ .Bump.heap) (σ' .heap)
      -- まだ確保していない番号には、行き先がない。
      named : Fresh ren (σ .Bump.next)
      valid : Valid (σ' .heap) (σ' .next)
      -- 始めてから確保した回数 `k` は、二つの機械で等しい。
      tally : Σ[ k ∈ ℕ ] (σ .Bump.next ≡ k + n₀) × (count (σ' .next) ≡ k + count s₀)

  open Sim public

  -- 計算の結果の対応。再利用しない機械が停止したなら、`L` の機械も停止している。
  -- そのとき、`ren` を広げた付け替え `ren'` で、結果が `T` で対応し、メモリも対応する。
  -- 再利用しない機械がエラーで止まったときは、何も言わない。
  ResSim : (T : Ren → A → A → Type) → Heap Addr → Bump.Res A → Res A → Type
  ResSim T ren (ok a σ) (ok a' σ') =
    Σ[ ren' ∈ Heap Addr ] (ren ⊆ ren') × T (Sends ren') a a' × Sim ren' σ σ'
  ResSim T ren (ok _ _) (error _) = ⊥
  ResSim T ren (error _) _ = Unit

  -- 二つの機械の計算の対応。`ren` で対応するメモリから始めると、対応する結果を返す。
  record MSim (T : Ren → A → A → Type) (ren : Heap Addr) (m : Bump.M A) (m' : M A) : Type where
    constructor msim
    field
      sim : ∀ σ σ' → Sim ren σ σ' → ResSim T ren (m σ) (m' σ')

  open MSim public

  private variable
    T U : Ren → A → A → Type

  -- 広げた付け替えで対応する結果は、もとの付け替えでも対応する。
  ressim-weaken : ren ⊆ ren' → (r : Bump.Res A) (r' : Res A) →
    ResSim T ren' r r' → ResSim T ren r r'
  ressim-weaken s (ok _ _) (ok _ _) (ren'' , s' , x) = ren'' , (λ l p r → s' l p (s l p r)) , x
  ressim-weaken s (ok _ _) (error _) ()
  ressim-weaken s (error _) _ _ = tt

  -- 値がないときにエラーで止まる分岐。再利用しない機械の側に値があれば、`L` の側にもあればよい。
  ressim-rec : {C D : Type} {err err' : Err} {k : C → Bump.Res A} {k' : D → Res A}
    (o : Maybe C) (o' : Maybe D) →
    (∀ {c} → o ≡ just c → Σ[ d ∈ D ] (o' ≡ just d) × ResSim T ren (k c) (k' d)) →
    ResSim T ren (Maybe.rec (Bump.error err) k o) (Maybe.rec (error err') k' o')
  ressim-rec nothing _ _ = tt
  ressim-rec {T = T} {ren = ren} {k = k} (just c) _ h =
    let (_ , e , x) = h refl in subst (λ o → ResSim T ren (k c) (Maybe.rec _ _ o)) (sym e) x

  -- 値を返すだけの計算。
  msim-pure : {a a' : A} → T (Sends ren) a a' → MSim T ren (Bump.M.pure a) (M.pure a')
  msim-pure {ren = ren} h .sim _ _ hσ = ren , subset-refl ren , h , hσ

  -- 再利用しない機械がエラーで止まるなら、`L` の機械の計算は何でもよい。
  msim-fail : {err : Err} {m' : M A} → MSim T ren (Bump.M.fail err) m'
  msim-fail .sim _ _ _ = tt

  -- 対応は逐次合成で閉じている。続きの計算は、広げた付け替えのもとで対応すればよい。
  msim-bind : {m : Bump.M A} {m' : M A} {k : A → Bump.M B} {k' : A → M B} → MSim T ren m m' →
    (∀ {ren' a a'} → ren ⊆ ren' → T (Sends ren') a a' → MSim U ren' (k a) (k' a')) →
    MSim U ren (m Bump.M.>>= k) (m' M.>>= k')
  msim-bind {m = m} {m'} hm hk .sim σ σ' hσ with m σ | m' σ' | hm .sim σ σ' hσ
  ... | ok _ σ₁ | ok _ σ₁' | _ , s , ha , hσ₁ = ressim-weaken s _ _ (hk s ha .sim σ₁ σ₁' hσ₁)
  ... | ok _ _ | error _ | ()
  ... | error _ | _ | _ = tt

  -- 確保。新しい番号 `n` の行き先を、`L` が選んだアドレス `q` に決める。
  -- `q` は、解放した番号の行き先でもよい。
  msim-alloc : ValRel (Sends ren) w w' → MSim (λ β → β) ren (Bump.M.alloc w) (M.alloc w')
  msim-alloc {ren = ren} {w = w} {w' = w'} hw .sim (mem H n) (mem H' s) hσ =
    ren⁺ , wider , sent , record
      { placed = placed-update hp sent unframed (λ e r → ⊥.rec (vacant e r))
          (λ _ → insert-diff H w) (λ _ → insert-diff H' w')
          (subst2 (MaybeRel (ValRel (Sends ren⁺))) (sym (insert-same H n w))
            (sym (insert-same H' q w')) (ValRel-mono hw wider))
      ; named = fresh-union (fresh-single ≤-refl) (fresh-mono (hσ .named) ≤-sucℕ)
      ; valid = subst (λ h → Valid h (taken s)) (sym (insert≡single-union H' q w'))
          (taken-valid w' (hσ .valid))
      ; tally = let (k , en , ec) = hσ .tally in
          suc k , cong suc en , count-taken s ∙ cong suc ec
      }
    where
    q = pick s
    ren⁺ : Heap Addr
    ren⁺ = single n q ∪ ren
    wider : ren ⊆ ren⁺
    wider = subset-union-right (disjoint-single-left (hσ .named n ≤-refl))
    sent : Sends ren⁺ n q
    sent = subset-union-left (single n q) ren n q (single-same n q)
    hp : Placed f ren⁺ H H'
    hp = placed-mono wider (hσ .placed)
    vacant : ∀ {l c} → H l ≡ just c → Sends ren⁺ l q → ⊥
    vacant e r = ¬nothing≡just (sym (pick-free (hσ .valid)) ∙ cell-at hp e r .snd .fst)
    unframed : f q ≡ nothing
    unframed = ⊎.rec (λ e → sym e ∙ pick-free (hσ .valid))
      (λ (_ , _ , e , r) → ⊥.rec (vacant e r)) (hp .rest q)

  -- 解放。行き先は消さない。
  msim-free : ∀ {l p} → Sends ren l p → MSim ValRel ren (Bump.M.free l) (M.free p)
  msim-free {ren = ren} {l = l} {p} r .sim (mem H _) (mem H' s) hσ =
    ressim-rec (H l) (H' p) λ e →
      let (c' , e' , hc , ef) = cell-at (hσ .placed) e r
      in c' , e' , ren , subset-refl ren , hc , record
        { placed = placed-update (hσ .placed) r ef (λ e₁ r₁ → hσ .placed .inj e e₁ r r₁)
            (λ _ → erase-diff H) (λ _ → erase-diff H')
            (subst2 (MaybeRel (ValRel (Sends ren))) (sym (erase-same H l))
              (sym (erase-same H' p)) tt)
        ; named = hσ .named
        ; valid = released-valid p c' (disjoint-single-left (erase-same H' p))
            (subst (λ h → Valid h s) (take-cell e' λ _ → erase-diff H') (hσ .valid))
        ; tally = let (k , en , ec) = hσ .tally in k , en , count-released p s ∙ ec
        }

  -- 場所の読み込み。
  msim-load : ∀ {l p} (o : Offset) → Sends ren l p →
    MSim ValRel ren (Bump.M.load (l , o)) (M.load (p , o))
  msim-load {ren = ren} {l = l} {p} o r .sim (mem H _) (mem H' _) hσ =
    ressim-rec (H l) (H' p) λ {c} e →
      let (c' , e' , hc , _) = cell-at (hσ .placed) e r
      in c' , e' , ressim-rec (focusAt o c) (focusAt o c') λ eo →
        let (x , eo' , hv , _) = MaybeRel-just (focusAt o c) (focusAt o c') eo (focusAt-rel o hc)
        in x , eo' , ren , subset-refl ren , hv , hσ

  -- その場での書き換え。行き先の同じ位置を、対応する値に書き換える。
  msim-swap : ∀ {l p} (o : Offset) → Sends ren l p → ValRel (Sends ren) w w' →
    MSim ValRel ren (Bump.M.swap (l , o) w) (M.swap (p , o) w')
  msim-swap {ren = ren} {w = w} {w' = w'} {l = l} {p} o r hw .sim (mem H _) (mem H' s) hσ =
    ressim-rec (H l) (H' p) λ {c} e →
      let (c' , e' , hc , ef) = cell-at (hσ .placed) e r
      in c' , e' , ressim-rec (focusAt o c) (focusAt o c') λ {(_ , k)} eo →
        let ((v' , k') , eo' , hv , hk) =
              MaybeRel-just (focusAt o c) (focusAt o c') eo (focusAt-rel o hc)
        in (v' , k') , eo' , ren , subset-refl ren , hv , record
          { placed = placed-update (hσ .placed) r ef (λ e₁ r₁ → hσ .placed .inj e e₁ r r₁)
              (λ _ → insert-diff H (k w)) (λ _ → insert-diff H' (k' w'))
              (subst2 (MaybeRel (ValRel (Sends ren))) (sym (insert-same H l (k w)))
                (sym (insert-same H' p (k' w'))) (hk hw))
          ; named = hσ .named
          ; valid = subst (λ h → Valid h s) (sym (insert≡single-union H' p (k' w')))
              (write-valid p c' (k' w')
                (subst (λ h → Valid h s) (take-cell e' λ _ _ → refl) (hσ .valid)))
          ; tally = hσ .tally
          }

  -- `MSim` は、機械の計算の作り方で閉じている。だから、どの項の二つの実行も対応する (`run-rel`)。
  msim-closed : Closed Sends MSim
  msim-closed = record
    { pure-rel = msim-pure
    ; fail-rel = msim-fail
    ; bind-rel = msim-bind
    ; alloc-rel = msim-alloc
    ; free-rel = msim-free
    ; load-rel = msim-load
    ; swap-rel = msim-swap
    }

private
  -- 再利用しない機械での、空のフレームのもとでの一つの実行を、`L` の機械に移す。
  -- 確保の回数 `k` も移る。
  transfer-run : (e : Tm) → ∀ {v y r h h₁ f n n₁ s} → R σ v w h → Fresh h n →
    Bump.run e (w ∷ []) (Bump.mem (h ∪ ∅) n) ≡ Bump.ok r (Bump.mem (h₁ ∪ ∅) n₁) → R τ y r h₁ →
    Disjoint h f → Valid (h ∪ f) s →
    Σ[ a ∈ Val ] Σ[ h' ∈ Heap Val ] Σ[ s' ∈ State ]
      (run e (w ∷ []) (mem (h ∪ f) s) ≡ ok a (mem (h' ∪ f) s')) × Disjoint h' f ×
      Valid (h' ∪ f) s' × R τ y a h' × (Σ[ k ∈ ℕ ] (n₁ ≡ k + n) × (count s' ≡ k + count s))
  transfer-run {w = w} e {r = r} {h} {h₁} {f} {n} {n₁} {s} hR hn eq hy hd hv
    with run e (w ∷ []) (mem (h ∪ f) s)
       | subst (λ x → ResSim f n s ValRel (stay h) x (run e (w ∷ []) (mem (h ∪ f) s)))
           (subst2 (λ H H₁ → Bump.run e (w ∷ []) (Bump.mem H n) ≡ Bump.ok r (Bump.mem H₁ n₁))
             (union-empty h) (union-empty h₁) eq)
           (run-rel (msim-closed f n s) e (R-fixed (stay-sends h) hR .fst , tt) .sim _ _ record
             { placed = placed-stay hR hd
             ; named = λ l le → cong (Maybe.rec nothing λ _ → just l) (hn l le)
             ; valid = hv
             ; tally = 0 , refl , refl
             })
  ... | error _ | ()
  ... | ok a (mem _ s') | _ , _ , ha , hσ =
    let (h' , hy' , q , hd') = R-placed (hσ .placed) ha hy
    in a , h' , s' , cong (λ H → ok a (mem H s')) q , hd' ,
       subst (λ H → Valid H s') q (hσ .valid) , hy' , hσ .tally

-- 再利用しない機械で項 `e` が純粋な関数 `f` を計算するなら、`L` の機械でも `f` を計算する。
transfer : {f : ⟦ σ ⟧ → ⟦ τ ⟧} (e : Tm) →
  (∀ v w → Bump.Triple (R σ v w) (Bump.run e (w ∷ [])) (R τ (f v))) →
  (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (f v)))
transfer e H v w .spec h f s hR hd hv =
  let (n , hn) = R-bounded hR
      (_ , _ , _ , eq , _ , _ , hy) =
        H v w .Bump.spec h ∅ n hR (disjoint-empty-right h) (fresh-union hn (fresh-empty n))
      (a , h' , s' , eq' , hd' , hv' , hy' , _) = transfer-run e hR hn eq hy hd hv
  in a , h' , s' , eq' , hd' , hv' , hy'

-- 確保の回数も等しい。
transfer-counted : {f : ⟦ σ ⟧ → ⟦ τ ⟧} {k : ⟦ σ ⟧ → ℕ} (e : Tm) →
  (∀ v w → Bump.CountedTriple (k v) (R σ v w) (Bump.run e (w ∷ [])) (R τ (f v))) →
  (∀ v w → CountedTriple (k v) (R σ v w) (run e (w ∷ [])) (R τ (f v)))
transfer-counted e H v w .spec h f s hR hd hv =
  let (n , hn) = R-bounded hR
      (_ , _ , _ , eq , _ , _ , hy , c) =
        H v w .Bump.spec h ∅ n hR (disjoint-empty-right h) (fresh-union hn (fresh-empty n))
      (a , h' , s' , eq' , hd' , hv' , hy' , _ , en , ec) = transfer-run e hR hn eq hy hd hv
  in a , h' , s' , eq' , hd' , hv' , hy' , ec ∙ cong (_+ count s) (inj-+m (sym en ∙ c))

-- 降下の定理を、`L` の機械について述べ直したもの。
-- 再利用しない機械で、項 `e` の実行が `σ` の表現を `τ` の表現に移すとする。
-- このとき、`L` の機械で `e` が計算する純粋な関数が、ちょうど一つある。
-- それは、再利用しない機械で `e` が計算する関数と同じである。
run-transfer : (e : Tm) →
  (∀ v w → Bump.Triple (R σ v w) (Bump.run e (w ∷ [])) (λ r → ex λ y → R τ y r)) →
  Σ[ f ∈ (⟦ σ ⟧ → ⟦ τ ⟧) ]
    (∀ v w → Bump.Triple (R σ v w) (Bump.run e (w ∷ [])) (R τ (f v))) ×
    (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (f v))) ×
    (∀ g → (∀ v w → Triple (R σ v w) (run e (w ∷ [])) (R τ (g v))) → g ≡ f)
run-transfer e H =
  let (f , hf , _) = run-descent bump-renamable e H
  in f , hf , transfer e hf , λ _ hg → descent-unique hg (transfer e hf)

-- `L` の機械で、ある項が純粋な関数 `f` を計算するとする。
-- このとき、どの割り当て器の機械でも `f` を計算する、一つの項がある。
-- だから、解放したアドレスを再利用しても、計算できる純粋な関数は増えない。
reuse-adds-nothing : {f : ⟦ σ ⟧ → ⟦ τ ⟧} (e : Tm) → Computes σ τ e f →
  Σ[ e' ∈ Tm ] ((L' : Allocator) → SankhataTheory.Symbolic.Computes L' σ τ e' f)
reuse-adds-nothing {σ = σ} {τ = τ} e h =
  let (e' , d , spec) = uniform-optimal (computes-uniform {e = e} h) in
  e' , λ L' → subst (SankhataTheory.Symbolic.Computes L' σ τ e') (funExt λ v → spec v .fst)
    (SankhataTheory.Symbolic.denote-computes L' d)
