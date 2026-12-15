import Applications.Matroid.FourPointField
import Examples.MatroidRescaling

/-! # Four-point parameters, coefficient erasure and a change of ordering -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPoint

open Applications.Matroid Applications.Matroid.Coefficients Applications.Matroid.FourPoint
open Examples.MatroidRescaling

theorem rational_family (x : Parameter ℚ) : (representative x).val = four x.val := rfl

def two : Parameter ℚ := ⟨2, by norm_num⟩
def three : Parameter ℚ := ⟨3, by norm_num⟩

theorem two_uniform : Uniform (four 2).native := (representative two).property
theorem three_uniform : Uniform (four 3).native := (representative three).property

example : strongEquiv (strongOrbit two_uniform) = two := strongEquiv.apply_symm_apply two

example : strongOrbit two_uniform ≠ strongOrbit three_uniform := by
  intro h
  have he : two = three :=
    (strongEquiv.apply_symm_apply two).symm.trans ((congrArg strongEquiv h).trans
      (strongEquiv.apply_symm_apply three))
  have := congrArg Subtype.val he
  norm_num [two, three] at this

example : ∃ t : Fin 4 → Krasnerˣ,
    t • StrongCoefficientMatroid.map (Krasner.support ℚ) (four 2) =
      StrongCoefficientMatroid.map (Krasner.support ℚ) (four 3) :=
  by
    apply (strong_map_iff (Krasner.support ℚ) two_uniform three_uniform).mpr
    simp only [← StrongCoefficientMatroid.crossRatio_map, distinct_orbits_same_support.2, and_self]

/-- Interchanging labels 1 and 3 takes 2 to its complement. -/
theorem reordered :
    (StrongCoefficientMatroid.relabel (Equiv.swap 1 3) (four 2)).crossRatio 0 1 2 3 =
      some (-1) := by
  change ((coordinates (2 : ℚ)).relabel (Equiv.swap 1 3)).crossRatio 0 1 2 3 = _
  norm_num [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, coordinates, columns,
    FieldPlucker.rankTwo, FieldPlucker.minorTwo, Equiv.swap_apply_def]

example : ¬ ∃ t : Fin 4 → ℚˣ,
    t • four 2 = StrongCoefficientMatroid.relabel (Equiv.swap 1 3) (four 2) := by
  rintro ⟨t, ht⟩
  have h := reordered
  rw [← ht, StrongCoefficientMatroid.crossRatio_smul, four_ratio] at h
  norm_num at h

example {K : Type*} [Field K] [CharP K 2] (x : Parameter K) :
    (representative x).val.crossRatio 0 3 2 1 = some (1 + x.val) := by
  have h : Uniform (representative x).val.toWeak.native := by
    rw [StrongCoefficientMatroid.native_toWeak]
    exact (representative x).property
  obtain ⟨y, hy, hy'⟩ := ratios h
  have he := Option.some.inj ((ratio_coordinates x.val).symm.trans hy)
  rw [← he, CharTwo.sub_eq_add] at hy'
  exact hy'

theorem empty_parameter : IsEmpty (Parameter (ZMod 2)) := by
  constructor
  rintro ⟨x,hx⟩
  fin_cases x
  · exact hx.1 rfl
  · exact hx.2 rfl

example : IsEmpty (StrongOrbits (ZMod 2)) := ⟨fun p ↦ empty_parameter.false (strongEquiv p)⟩
example : IsEmpty (WeakOrbits (ZMod 2)) := ⟨fun p ↦ empty_parameter.false (weakEquiv p)⟩

end Examples.MatroidFourPoint
