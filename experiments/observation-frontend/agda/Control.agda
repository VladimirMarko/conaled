{-# OPTIONS --without-K --erasure #-}
module Control where

open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Comma using (Square; module C; first; second)
import Erased

-- Deliberately assumed controls, never imported by the safe constructive core.
-- The law matches the mathematical square; no runtime implementation is supplied.
postulate
  absent : ℕ → ℕ
  absent-law : ∀ n → suc n ≡ absent n

package : Square
package = C.mkᵐ suc absent absent-law
{-# NOINLINE package #-}

firstControl : ℕ → ℕ
firstControl n = first package n

secondControl : ℕ → ℕ
secondControl n = second package n

-- This construction/projection is exposed to Agda's optimizer.
optimizedControl : ℕ → ℕ
optimizedControl n =
  let s : Square
      s = C.mkᵐ suc absent absent-law
  in C._↬_.f₁ s n

-- A named local producer need not be optimized through in a strict backend.
namedControl : ℕ → ℕ
namedControl n = C._↬_.f₁ visible n
  where
  visible : Square
  visible = C.mkᵐ suc absent absent-law

erasedPackage : Erased.ErasedSquare
erasedPackage = Erased.square suc absent absent-law
{-# NOINLINE erasedPackage #-}

erasedControl : ℕ → ℕ
erasedControl n = Erased.first erasedPackage n

-- A foreign primitive is executable but its correspondence law is still an
-- assumption. This control is deliberately outside --safe, unlike Comma.
postulate
  external : ℕ → ℕ
  external-law : ∀ n → suc n ≡ external n

{-# COMPILE GHC external = \n -> n + 1 #-}
{-# COMPILE JS external = function(n) { return n + 1n; } #-}

externalPackage : Square
externalPackage = C.mkᵐ suc external external-law
{-# NOINLINE externalPackage #-}

externalControl : ℕ → ℕ
externalControl n = second externalPackage n
