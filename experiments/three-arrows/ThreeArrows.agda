-- Frozen experiment for #894 against the external Myers archive.
-- Outside the approved conaled library. No conaled or Felix standards approval.
-- See README.md in this directory for scope, assumptions and replay.
{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --cohesion --two-level #-}
module ThreeArrows where

open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Data.Sigma using (_,_; fst)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Int using (pos; injPos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.S1.Base using (S¹; base; loop; rotLoop; winding)
open import Orbifolds.Coherent.StrictEnriched hiding (Diagram)
open import Orbifolds.Coherent.StrictInnerFunctionExtensionality
open import Orbifolds.Coherent.OuterBarChains using (Dim; ozero; osuc; Position; pzero; psuc)
open import Orbifolds.Coherent.OuterCubicalFaces
open import Orbifolds.Coherent.CoherentArrowChains using (prefix-degree; suffix-degree)
open import Orbifolds.Coherent.HomotopyCoherentDiagrams using (tensor-action)
open import Orbifolds.Coherent.EnrichedMappingDiagrams using (Opposite)
import Orbifolds.Coherent.HomotopyCoherentDiagrams as HC
import Orbifolds.Coherent.StrictEnriched as Strict
import Orbifolds.Coherent.CoherentArrowChains as Chains
import Orbifolds.Coherent.HomotopyCoherentMappingDiagrams as Maps
import Orbifolds.Coherent.HomotopyCoherentColimitPresentation as Bar

one two : Dim
one = osuc ozero
two = osuc one

-- Coordinates start at the target end. The residual edges retain their
-- interval arguments, including on the two faces that split the chain.
module Square {ℓ} (C : Category ℓ ℓ) (D : HC.ForCategory.Diagram C)
  {w x y z : Category.Obj C} (f : Category.Hom C w x) (g : Category.Hom C x y)
  (h : Category.Hom C y z) (a : HC.ForCategory.Diagram.Value D w) where
  open Category C
  open HC.ForCategory.Diagram D
  cell : Cube two (Value z)
  cell = action two (y , h , x , g , f) a

  first-zero : outer (cell i0) ≡ˢ outer (action one (x , compose h g , f) a)
  first-zero = zero-face one pzero (y , h , x , g , f) a

  first-one : outer (cell i1) ≡ˢ
    outer (λ j → action ozero h (action one (x , g , f) a j))
  first-one = one-face one pzero (y , h , x , g , f) a

  second-zero : outer (λ i → cell i i0) ≡ˢ outer (action one (y , h , compose g f) a)
  second-zero = zero-face one (psuc pzero) (y , h , x , g , f) a

  second-one : outer (λ i → cell i i1) ≡ˢ
    outer (action one (y , h , g) (action ozero f a))
  second-one = one-face one (psuc pzero) (y , h , x , g , f) a

  -- All four pairs of residual edges agree at their common vertices.
  corner : (i j : I) {u v : I → Value z}
    → outer (cell i) ≡ˢ outer u → outer (λ t → cell t j) ≡ˢ outer v
    → outer (u j) ≡ˢ outer (v i)
  corner i j p q = strict-trans
    (strict-sym (strict-cong (λ r → outer (inner r j)) p))
    (strict-cong (λ r → outer (inner r i)) q)

  at00 = corner i0 i0 first-zero second-zero
  at10 = corner i1 i0 first-one second-zero
  at01 = corner i0 i1 first-zero second-one
  at11 = corner i1 i1 first-one second-one

  module Observe (E : StrictCubicalExtensionality ℓ) (F : StrictFunctionExtensionality ℓ) where
    module M = Maps.Mapping C D E F
    -- Reverse the arrows AND the coordinate order of the cell.
    reversed : {Y : Type ℓ} (k : Value z → Y) (i j : I)
      → outer (HC.ForCategory.Diagram.action (M.Into Y) two
          (x , f , y , g , h) k i j a) ≡ˢ outer (k (cell j i))
    reversed k i j = reflˢ

terminal : Category ℓ-zero ℓ-zero
Category.Obj terminal = Unit
Category.Hom terminal _ _ = Unit
Category.ident terminal _ = tt
Category.compose terminal _ _ = tt
Category.assoc terminal _ _ _ = reflˢ
Category.left terminal _ = reflˢ
Category.right terminal _ = reflˢ

open HC.ForCategory terminal

-- Rotate once in each coordinate. A separate choice of loop controls
-- the inner unit. At degree two the square and its edges reduce directly.
turn : I → S¹ → S¹
turn i a = rotLoop a i

rotate : (n : Dim) → S¹ → Cube n S¹
rotate ozero a = a
rotate (osuc n) a i = map-cube n (turn i) (rotate n a)
-- Closed computations. The bounded tests require no strict extensionality.
square : Cube two S¹
square = rotate two base

left : outer (square i0) ≡ˢ outer (λ i → loop i)
right : outer (square i1) ≡ˢ outer (λ i → loop i)
bottom : outer {A = I → S¹} (λ i → square i i0) ≡ˢ outer {A = I → S¹} (λ i → loop i)
top : outer {A = I → S¹} (λ i → square i i1) ≡ˢ outer {A = I → S¹} (λ i → loop i)
left = reflˢ
right = reflˢ
bottom = reflˢ
top = reflˢ

edge-distinct : Path (base ≡ base) (λ i → square i i0) refl → ⊥
edge-distinct p = snotz (injPos (cong winding p))

-- Replace the twist by a strictly constant diagram for comparison.
plain : Strict.Diagram terminal ℓ-zero
Strict.Diagram.Value plain _ = S¹
Strict.Diagram.action plain _ a = a
Strict.Diagram.action-compose plain _ _ = reflˢ
Strict.Diagram.action-id plain _ = reflˢ

module Circle (E : StrictCubicalExtensionality ℓ-zero) where
  open StrictCubicalExtensionality E
  open Extensional E

  contract : (n : Dim) (p : Position (osuc n)) (a : S¹)
    → outer (coordinate-face n p i0 (rotate (osuc n) a)) ≡ˢ outer (rotate n a)
  contract n pzero a = map-identity n (rotate n a)
  contract (osuc n) (psuc p) a = interval-ext λ i → strict-trans
    (strict-sym (map-face n p i0 (turn i) (rotate (osuc n) a)))
    (strict-cong (λ u → outer (map-cube n (turn i) (inner u))) (contract n p a))

  -- A rotation on the output acts only on the suffix of a split.
  after : (n : Dim) (p : Position (osuc n)) (i : I)
    (g : S¹ → Cube (suffix-degree n p) S¹) (f : S¹ → Cube (prefix-degree n p) S¹)
    (a : S¹) → outer (map-cube n (turn i) (tensor-action n p g f a))
    ≡ˢ outer (tensor-action n p (λ b → map-cube (suffix-degree n p) (turn i) (g b)) f a)
  after n pzero i g f a = map-compose n (turn i) g (f a)
  after (osuc n) (psuc p) i g f a = interval-ext λ j → after n p i (λ b → g b j) f a

  split : (n : Dim) (p : Position (osuc n)) (a : S¹)
    → outer (coordinate-face n p i1 (rotate (osuc n) a))
      ≡ˢ outer (tensor-action n p (rotate (suffix-degree n p)) (rotate (prefix-degree n p)) a)
  split n pzero a = reflˢ
  split (osuc n) (psuc p) a = interval-ext λ i → strict-trans
    (strict-sym (map-face n p i1 (turn i) (rotate (osuc n) a)))
    (strict-trans
      (strict-cong (λ u → outer (map-cube n (turn i) (inner u))) (split n p a))
      (after n p i (rotate (suffix-degree n p)) (rotate (prefix-degree n p)) a))

  diagram : ((a : S¹) → a ≡ a) → Diagram
  Diagram.Value (diagram u) _ = S¹
  Diagram.action (diagram u) n _ = rotate n
  Diagram.zero-face (diagram u) n p _ = contract n p
  Diagram.one-face (diagram u) n p _ = split n p
  Diagram.unit (diagram u) _ = funExt u

  active = diagram rotLoop
  quiet = diagram (λ _ → refl)
  module Q = Square terminal active tt tt tt base

  both : (i j : I) → outer (Q.cell i j) ≡ˢ outer (turn i (turn j base))
  both i j = reflˢ

  edge : winding (λ i → Q.cell i i0) ≡ pos 1
  edge = refl

  same-actions : (n : Dim) {x y : Unit}
    (c : Chains.Arrows.Chain terminal n x y) (a : S¹) →
    outer (Diagram.action active n c a) ≡ˢ outer (Diagram.action quiet n c a)
  same-actions n c a = reflˢ

  unit-one : winding (λ i → Diagram.unit active tt i base) ≡ pos 1
  unit-one = refl

  unit-zero : winding (λ i → Diagram.unit quiet tt i base) ≡ pos 0
  unit-zero = refl

  unit-distinct : Diagram.unit active tt ≡ Diagram.unit quiet tt → ⊥
  unit-distinct p = snotz (injPos (cong winding (λ j i → p j i base)))

  module Flat = Square terminal (StrictEmbedding.coherent E plain) tt tt tt base
  same-arrows : (a : S¹) → outer (Diagram.action active ozero tt a)
    ≡ˢ outer (Diagram.action (StrictEmbedding.coherent E plain) ozero tt a)
  same-arrows a = reflˢ

  different-edge : Path (base ≡ base) (λ i → Q.cell i i0) (λ i → Flat.cell i i0) → ⊥
  different-edge = edge-distinct

  module MappingOut (F : StrictFunctionExtensionality ℓ-zero) where
    module M = Maps.Mapping terminal active E F
    module B = Bar.Construction terminal active E F
    module R = B.MappingOut S¹

    unit-observed : winding (λ i → HC.ForCategory.Diagram.unit (M.Into S¹) tt i
      (λ x → x) base) ≡ pos 1
    unit-observed = refl

    drop-square : (h : B.Realization.Stage 3 → S¹)
      → R.B.drop 2 (R.stage-universal 3 .fst h)
        ≡ R.stage-universal 2 .fst (λ x → h (B.Realization.inclusion 2 x))
    drop-square = R.stage-square 2

-- Insert one identity between two arbitrary arrows. The splitting
-- faces retain the entire edge involving that identity.
module Insert {ℓ} (C : Category ℓ ℓ) (D : HC.ForCategory.Diagram C)
  {x y z : Category.Obj C} (f : Category.Hom C x y) (h : Category.Hom C y z)
  (a : HC.ForCategory.Diagram.Value D x) where
  open Category C
  open HC.ForCategory.Diagram D
  module Q = Square C D f (ident y) h a

  split-first : outer (Q.cell i1) ≡ˢ
    outer (λ j → action ozero h (action one (y , ident y , f) a j))
  split-first = Q.first-one

  split-second : outer (λ i → Q.cell i i1) ≡ˢ
    outer (action one (y , h , ident y) (action ozero f a))
  split-second = Q.second-one
