{-# OPTIONS --safe --without-K #-}
module Comma where

open import Level using (0ℓ)
open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Felix.Instances.Function 0ℓ
open →-instances
open import Felix.Homomorphism
import Felix.Construct.Comma.Type
import Felix.Construct.Comma.Raw
import Felix.Construct.Comma.Vertical

instance
  identityObjects : Homomorphismₒ (Set 0ℓ) (Set 0ℓ)
  identityObjects = id-Hₒ
  identityArrows : Homomorphism _⇾_ _⇾_
  identityArrows = id-H
  identityCategory : CategoryH _⇾_ _⇾_
  identityCategory = id-CategoryH

-- These are the actual pinned Felix modules, not a replacement record.
module C = Felix.Construct.Comma.Type _⇾_ _⇾_ _⇾_
  ⦃ hₒ₁ = id-Hₒ ⦄ ⦃ h₁ = id-H ⦄ ⦃ catH₁ = id-CategoryH ⦄
  ⦃ hₒ₂ = id-Hₒ ⦄ ⦃ h₂ = id-H ⦄ ⦃ catH₂ = id-CategoryH ⦄

module R = Felix.Construct.Comma.Raw _⇾_ _⇾_ _⇾_
  ⦃ hₒ₁ = id-Hₒ ⦄ ⦃ h₁ = id-H ⦄ ⦃ catH₁ = id-CategoryH ⦄
  ⦃ hₒ₂ = id-Hₒ ⦄ ⦃ h₂ = id-H ⦄ ⦃ catH₂ = id-CategoryH ⦄

module V = Felix.Construct.Comma.Vertical
  {_⇨₀_ = _⇾_} {_⇨₁_ = _⇾_} {_⇨₂_ = _⇾_} {_⇨₃_ = _⇾_}

Square : Set
Square = C._⇉_ {ℕ} {ℕ} {ℕ} {ℕ} (λ x → x) (λ x → x)

increment : Square
increment = C.mkᵐ suc suc (λ _ → refl)

{-# NOINLINE increment #-}

first : Square → ℕ → ℕ
first = C._↬_.f₁

second : Square → ℕ → ℕ
second = C._↬_.f₂

{-# NOINLINE first #-}
{-# NOINLINE second #-}

firstResult : ℕ → ℕ
firstResult n = first increment n

secondResult : ℕ → ℕ
secondResult n = second increment n

-- Keep execution behind the input boundary so one failing backend cell does
-- not prevent unrelated observations from loading.
horizontalResult : ℕ → ℕ
horizontalResult n = first (R.comma-cat.comp increment increment) n

verticalResult : ℕ → ℕ
verticalResult n = first (V._◎_ increment increment ⦃ refl ⦄) n
