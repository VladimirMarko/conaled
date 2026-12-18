{-# OPTIONS --safe --without-K #-}
module Changed where

open import Agreement
open import Data.Bool.Base using (not; _xor_; true; false)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′; inj₁; inj₂)

step : Step
step state input = state , [ (λ b → not (b xor state)) , (λ b → b xor state) ]′ input

run = trace step
