import Examples.WitnessConvolution
import Examples.RelationalConvolution

namespace ContractProbe

open Convolution
open scoped BigOperators

-- Unit support may contain distinct labels.
def discrete : Decomposition Bool where
  Witness _ := PUnit
  left {x} _ := x
  right {x} _ := x

def discreteUnits : discrete.UnitData where
  isUnit _ := True
  decidable _ := inferInstance
  left _ := PUnit.unit
  right _ := PUnit.unit
  left_isUnit _ := trivial
  left_factor _ := rfl
  left_unique _ d _ := by
    cases d
    rfl
  right_isUnit _ := trivial
  right_factor _ := rfl
  right_unique _ d _ := by
    cases d
    rfl

def discreteReassociation : discrete.Reassociation where
  equiv _ := Equiv.refl _
  factors _ _ := rfl

example {R : Type*} [Semiring R] (f g h : Bool → R) (x : Bool) :
    discrete.convolution (discrete.convolution f g) h x =
      discrete.convolution f (discrete.convolution g h) x :=
  discrete.convolution_assoc discreteReassociation f g h x

example {R : Type*} [Semiring R] (f : Bool → R) (x : Bool) :
    discrete.convolution discreteUnits.coeff f x = f x :=
  discreteUnits.unit_left f x

example : discreteUnits.isUnit true ∧ discreteUnits.isUnit false ∧ true ≠ false :=
  ⟨trivial, trivial, by decide⟩

-- Erasure does not require finite parse fibers.
theorem infinite_parse_existence (w : List Unit) :
    Nonempty ((Shuffle.decomposition Unit).Product (fun _ => ℕ) (fun _ => Unit) w) :=
  ⟨⟨Shuffle.uniform true w, 0, ()⟩⟩

example (w : List Unit) :
    (Shuffle.decomposition Unit).recognition
      (fun _ => Nonempty ℕ) (fun _ => Nonempty Unit) w :=
  ((Shuffle.decomposition Unit).nonempty_product
    (fun _ => ℕ) (fun _ => Unit) w).mp (infinite_parse_existence w)

-- Nonempty finite parse fibers can have total weight zero.
theorem zero_weight_sum (w : List Unit) :
    (∑ _t : (Shuffle.decomposition Unit).Product (fun _ => Unit) (fun _ => Unit) w,
      (0 : ℕ) * 1) = 0 := by
  rw [(Shuffle.decomposition Unit).weighted_product
    (fun _ (_ : Unit) => (0 : ℕ)) (fun _ (_ : Unit) => (1 : ℕ))]
  simp [Decomposition.convolution]

theorem zero_weight_parse_exists (w : List Unit) :
    Nonempty ((Shuffle.decomposition Unit).Product (fun _ => Unit) (fun _ => Unit) w) :=
  ⟨⟨Shuffle.uniform true w, (), ()⟩⟩

-- Zero divisors are a separate obstruction to support preservation.
open Examples.WitnessConvolution

theorem matrix_zero_product :
    Shuffle.convolution (delta [] upper) (delta [] upper) ([] : List Unit) = (0 : Mat) := by
  decide

theorem matrix_nonzero_recognized :
    (Shuffle.decomposition Unit).recognizes
      (fun w => decide (delta [] upper w ≠ 0))
      (fun w => decide (delta [] upper w ≠ 0)) [] = true := by
  decide

-- A factor-preserving permutation can change the unit triangle while leaving
-- all weighted laws available. This is an intentionally altered associator.
def firstThird : Shuffle.Coloring Shuffle.Three [(), ()] :=
  (.first, .third, PUnit.unit)

def thirdFirst : Shuffle.Coloring Shuffle.Three [(), ()] :=
  (.third, .first, PUnit.unit)

noncomputable def twist (w : List Unit) :
    Shuffle.Coloring Shuffle.Three w ≃ Shuffle.Coloring Shuffle.Three w := by
  classical
  by_cases h : w = [(), ()]
  · subst w
    exact Equiv.swap firstThird thirdFirst
  · exact Equiv.refl _

theorem twist_factors (w : List Unit) (c : Shuffle.Coloring Shuffle.Three w) :
    Shuffle.threeFactors w (twist w c) = Shuffle.threeFactors w c := by
  classical
  by_cases h : w = [(), ()]
  · subst w
    by_cases h₁ : c = firstThird
    · subst c
      have ht : twist [(), ()] firstThird = thirdFirst := by
        simp [twist, Equiv.swap_apply_left]
      rw [ht]
      rfl
    · by_cases h₂ : c = thirdFirst
      · subst c
        have ht : twist [(), ()] thirdFirst = firstThird := by
          simp [twist, Equiv.swap_apply_right]
        rw [ht]
        rfl
      · simp [twist, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · simp [twist, h]

noncomputable def twistedReassociation : (Shuffle.decomposition Unit).Reassociation where
  equiv w := (Shuffle.leftEquiv w).trans ((twist w).trans (Shuffle.rightEquiv w).symm)
  factors w d := by
    change (Shuffle.decomposition Unit).leftFactors d =
      (Shuffle.decomposition Unit).rightFactors
        (Shuffle.decodeRight w (twist w (Shuffle.encodeLeft w d)))
    rw [Shuffle.leftFactors_encodeLeft, Shuffle.rightFactors_encodeRight,
      Shuffle.encodeRight_decodeRight, twist_factors]

theorem twisted_weighted_assoc {R : Type*} [Semiring R]
    (f g h : List Unit → R) (w : List Unit) :
    Shuffle.convolution (Shuffle.convolution f g) h w =
      Shuffle.convolution f (Shuffle.convolution g h) w :=
  (Shuffle.decomposition Unit).convolution_assoc twistedReassociation f g h w

def triangleInput : Shuffle.Left [(), ()] :=
  ⟨(false, true, PUnit.unit), (false, PUnit.unit)⟩

-- The middle factor is the unit, supplied by the existing right unit witness.
example : triangleInput.2 = (Shuffle.units Unit).right [()] := rfl

theorem canonical_triangle_case :
    ((Shuffle.reassociation Unit).equiv [(), ()] triangleInput).1 =
      triangleInput.1 := rfl

theorem twisted_triangle_value :
    twistedReassociation.equiv [(), ()] triangleInput =
      (⟨(true, false, PUnit.unit), (true, PUnit.unit)⟩ : Shuffle.Right [(), ()]) := by
  change Shuffle.decodeRight [(), ()]
    (twist [(), ()] (Shuffle.encodeLeft [(), ()] triangleInput)) = _
  change Shuffle.decodeRight [(), ()] (twist [(), ()] firstThird) = _
  have ht : twist [(), ()] firstThird = thirdFirst := by
    simp [twist, Equiv.swap_apply_left]
  rw [ht]
  rfl

-- Removing the middle unit now yields a different binary position assignment.
theorem twisted_triangle_failure :
    (twistedReassociation.equiv [(), ()] triangleInput).1 ≠ triangleInput.1 := by
  rw [twisted_triangle_value]
  change (true, false, PUnit.unit) ≠ (false, true, PUnit.unit)
  decide

example : (Shuffle.decomposition Unit).left
    (twistedReassociation.equiv [(), ()] triangleInput).2 = [] := by
  rw [twisted_triangle_value]
  rfl

#check @Decomposition.convolution_assoc
#check @Decomposition.weighted_product
#check @Decomposition.nonempty_product
#check @Shuffle.reassociation
#print axioms Decomposition.convolution_assoc
#print axioms Decomposition.UnitData.unit_left
#print axioms Decomposition.UnitData.unit_right
#print axioms Decomposition.weighted_product
#print axioms Decomposition.nat_support_convolution
#print axioms Shuffle.reassociation
#print axioms Examples.RelationalConvolution.relational_assoc
#print axioms Examples.RelationalConvolution.no_reassociation
#print axioms twisted_triangle_failure
#print axioms twisted_weighted_assoc
#print axioms zero_weight_sum

end ContractProbe
