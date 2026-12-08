{-# OPTIONS --safe --without-K --erasure #-}
module Erased where

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Comma using (Square; module C; increment)

-- A runtime-relevance variant of the same identity-decoder square contract.
-- Unlike dot irrelevance, @0 retains the second edge in definitional equality.
record ErasedSquare : Set where
  constructor square
  field
    f₁ : ℕ → ℕ
    @0 f₂ : ℕ → ℕ
    @0 ↻ : ∀ n → f₁ n ≡ f₂ n

erase : Square → ErasedSquare
erase s = square (C._↬_.f₁ s) (C._↬_.f₂ s) (C._↬_.↻ s)

@0 recover : ErasedSquare → Square
recover s = C.mkᵐ (ErasedSquare.f₁ s) (ErasedSquare.f₂ s) (ErasedSquare.↻ s)

@0 recover-erase : (s : Square) → recover (erase s) ≡ s
recover-erase s = refl

@0 erase-recover : (s : ErasedSquare) → erase (recover s) ≡ s
erase-recover s = refl

first : ErasedSquare → ℕ → ℕ
first = ErasedSquare.f₁
{-# NOINLINE first #-}

package : ErasedSquare
package = erase increment
{-# NOINLINE package #-}

erasedResult : ℕ → ℕ
erasedResult n = first package n
