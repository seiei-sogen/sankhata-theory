-- 反例役 (台帳 4 番) の試し。`RewriteIndex` の結論の導出を、`onFst` と `post` で組み立ててみる。
module SankhataTheory.Cx4Derive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import SankhataTheory.HProp hiding (⌜_⌝)
open import SankhataTheory.Dependent
open import SankhataTheory.DependentTyping
open import SankhataTheory.DependentRewrite

-- 結論の導出は、`onFst d` に `post` を一度当てたものになる。確保の回数は、定義を開くと等しい。
derive : RewriteIndex
derive d k H =
  post (onFst d) (λ γ → λ { (pair r) → pair (sep-mono (λ z → z) (H γ) r) }) (λ _ r → r) ,
  λ _ → refl
