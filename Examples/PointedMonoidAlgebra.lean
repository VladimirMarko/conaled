import Applications.Geometry.PointedMonoidAlgebra

/-! # Direct clients of pointed-monoid base extension

These clients use the universal property and induced maps, including two
successive generator substitutions and the zero-ring edge case.
-/

noncomputable section

namespace Examples.PointedMonoidAlgebra

open _root_.PointedMonoidAlgebra

/-- Evaluate the free generator at the integer two using the public lift. -/
def evaluateTwo : Extension Free →+* ℤ :=
  lift ((freeHomEquiv ℤ).symm 2)

theorem evaluateTwo_generator_add_one :
    evaluateTwo (unit Free generator + 1) = 3 := by
  simp [evaluateTwo]

/-- The first substitution squares the generator. -/
def squareGenerator : Free →*₀ Free := (freeHomEquiv Free).symm (generator ^ 2)

/-- The second substitution cubes the generator. -/
def cubeGenerator : Free →*₀ Free := (freeHomEquiv Free).symm (generator ^ 3)

/-- Two successive induced ring maps send the generator to its sixth power. -/
theorem two_maps_generator :
    map cubeGenerator (map squareGenerator (unit Free generator)) =
      unit Free generator ^ 6 := by
  simp only [map_unit, squareGenerator, cubeGenerator, freeHomEquiv_symm_generator, map_pow]
  rw [← pow_mul]

/-- The complete composite map agrees, not just its value on one chosen element. -/
theorem two_maps_compose :
    (map cubeGenerator).comp (map squareGenerator) =
      map (cubeGenerator.comp squareGenerator) := (map_comp _ _).symm

/-- A further evaluation consumes the composite and yields the expected integer. -/
theorem evaluate_composed :
    evaluateTwo (map cubeGenerator (map squareGenerator (unit Free generator))) = 64 := by
  rw [two_maps_generator, map_pow]
  norm_num [evaluateTwo]

/-- The universal extension is unique for an independently supplied pointed map. -/
theorem extension_unique {M R : Type*} [CommMonoidWithZero M] [CommRing R]
    (f : M →*₀ R) (g : Extension M →+* R)
    (h : ∀ m, g (unit M m) = f m) : g = lift f := by
  apply hom_ext
  intro m
  rw [h, lift_unit]

/-- Polynomial recovery preserves the same composite substitution. -/
theorem polynomial_composed :
    polynomialEquiv (map cubeGenerator (map squareGenerator (unit Free generator))) =
      Polynomial.X ^ 6 := by
  rw [two_maps_generator, map_pow, polynomialEquiv_generator]

/-- Laurent evaluation may choose the unit minus one. -/
theorem laurent_minus_one :
    (laurentRingHomEquiv ℤ).symm (-1) (unit Laurent laurentGenerator) = -1 := by
  change (laurentRingHomEquiv ℤ ((laurentRingHomEquiv ℤ).symm (-1)) : ℤ) = -1
  rw [Equiv.apply_symm_apply]
  rfl

/-- The quotient sends monoid zero to ring zero. -/
theorem contracted_zero : unit Free 0 = 0 := map_zero _

/-- Omitting the quotient would violate that zero convention. -/
theorem uncontracted_control : MonoidAlgebra.single (0 : Free) (1 : ℤ) ≠ 0 :=
  uncontracted_zero_ne_zero

/-- The one-element pointed monoid extends to a ring with zero equal to one. -/
theorem trivial_zero_ring : (0 : Extension PUnit) = 1 := Subsingleton.elim _ _

/-- A map to the zero ring exists for every pointed monoid. -/
theorem zero_ring_client (M : Type*) [CommMonoidWithZero M] :
    Nonempty (Extension M →+* PUnit) := by
  let f : M →*₀ PUnit :=
    { toFun := fun _ => PUnit.unit
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨lift f⟩

end Examples.PointedMonoidAlgebra
