{-# OPTIONS --safe --without-K #-}
module Agreement where

open import Data.Bool.Base using (Bool)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

Input = Bool ⊎ Bool
Step = Bool → Input → Bool × Bool

trace : Step → Bool → List Input → List Bool
trace op s [] = s ∷ []
trace op s (x ∷ xs) = proj₁ (op s x) ∷ trace op (proj₂ (op s x)) xs

preserve : (op table : Step) → (∀ s x → op s x ≡ table s x) →
           ∀ s xs → trace op s xs ≡ trace table s xs
preserve op table eq s [] = refl
preserve op table eq s (x ∷ xs) rewrite eq s x =
  cong (proj₁ (table s x) ∷_) (preserve op table eq (proj₂ (table s x)) xs)
