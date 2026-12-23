-- 借用検査の例
--
-- `Dependency` の定理を、次の二つのプログラムに当てはめる。
--
--   let r = f(&mut x);  *r = g();  h(x);    Rust は受け入れる。
--   let r = f(&mut x);  h(x);  *r = g();    Rust は拒む。`h(x)` のとき、`x` はまだ借りられている。
--
-- 貸したあとの `x` を読むことは、ライフタイムの終わりに決まる、`x` の新しい中身を読むことである。
-- 値の流れに、呼び出しの順を足したものを `≺` とする。
-- 順を足すのは、中身の分からない関数が、それまでの呼び出しに左右されてよいからである。
--
-- 受け入れられる方では、`f`、`g`、`h` が何であっても、値が一つに決まる (`accepted-determined`)。
-- 拒まれる方では、値の組が一つもない `f` と `g` と `h` がある (`rejected-not-determined`)。
module SankhataTheory.BorrowCheck where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (¬m<m)
open import Cubical.Data.Sigma using (Σ-syntax; _,_)
open import Cubical.Relation.Nullary using (¬_)
open import SankhataTheory.Dependency

data Event : Type where
  -- `f` を呼ぶ。`x` の中身を渡し、`r` の中身を受け取る。
  call : Event
  -- `g` を呼び、結果を `r` に書く。
  write : Event
  -- ライフタイムが終わり、`x` の新しい中身が決まる。命令はない。
  return : Event
  -- `x` の新しい中身を渡して、`h` を呼ぶ。
  use : Event

-- 値の流れ。`return` は、`f` に渡した中身と、`r` の最後の中身から、`x` の新しい中身を決める。
data _⇝_ : Event → Event → Type where
  lent : call ⇝ write
  kept : call ⇝ return
  last : write ⇝ return
  read : return ⇝ use

-- 二つのプログラムの違いは、`write` と `use` の順だけである。
data Accepted : Event → Event → Type where
  flow : ∀ {d e} → d ⇝ e → Accepted d e
  write-use : Accepted write use

data Rejected : Event → Event → Type where
  flow : ∀ {d e} → d ⇝ e → Rejected d e
  use-write : Rejected use write

accepted-determined : {V : Event → Type} → ((e : Event) → isSet (V e)) →
  (f : Boxes Accepted V) → isContr (Values Accepted f)
accepted-determined = scheduled→determined Accepted time λ where
    _ _ (flow lent) → 0 , refl
    _ _ (flow kept) → 1 , refl
    _ _ (flow last) → 0 , refl
    _ _ (flow read) → 0 , refl
    _ _ write-use → 1 , refl
  where
  time : Event → ℕ
  time call = 0
  time write = 1
  time return = 2
  time use = 3

-- `h` に渡した値に `1` を足して書く `g` と、値を写すだけの `f` を入れると、値の組が一つもない。
rejected-not-determined : Σ[ f ∈ Boxes Rejected (λ _ → ℕ) ] ¬ Values Rejected f
rejected-not-determined = f , λ (v , says) →
  ¬m<m (0 , cong suc (sym (says return) ∙ sym (says use)) ∙ sym (says write))
  where
  f : Boxes Rejected λ _ → ℕ
  f call _ = 0
  f write v = suc (v use use-write)
  f return v = v write (flow last)
  f use v = v return (flow read)
