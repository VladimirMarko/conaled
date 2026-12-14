import Applications.Matroid.CrossRatio
import Examples.MatroidCoefficients

/-! # Cross ratios distinguish label-rescaling orbits with identical support. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Examples.MatroidRescaling
open Applications.Matroid Applications.Matroid.Coefficients Examples.MatroidCoefficients
open FieldPlucker

def four (x : ℚ) := StrongCoefficientMatroid.mk (fourCoordinates x) (four_strong x)

theorem four_ratio (x : ℚ) : (four x).crossRatio 0 1 2 3 = some x := by
  change (fourCoordinates x).crossRatio 0 1 2 3 = _
  norm_num [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, fourCoordinates,
    rankTwo, minorTwo, fourColumns]

theorem parameter_of_rescale (x y : ℚ) (t : Fin 4 → ℚˣ) (h : t • four x = four y) :
    x = y := by
  have he := congrArg (fun M : StrongCoefficientMatroid ℚ (Fin 4) 2 ↦ M.crossRatio 0 1 2 3) h
  simpa only [StrongCoefficientMatroid.crossRatio_smul, four_ratio, Option.some.injEq] using he

/-- These ordered representations remain distinct even after independent label scaling. -/
theorem distinct_orbits_same_support :
    (¬ ∃ t : Fin 4 → ℚˣ, t • four 2 = four 3) ∧
    StrongCoefficientMatroid.map (Krasner.support ℚ) (four 2) =
      StrongCoefficientMatroid.map (Krasner.support ℚ) (four 3) := by
  refine ⟨?_, rational_projective_erasure⟩
  rintro ⟨t, ht⟩
  exact (by norm_num : (2 : ℚ) ≠ 3) (parameter_of_rescale 2 3 t ht)

example : (four 2).crossRatio 0 1 0 3 = none := by
  change (fourCoordinates 2).crossRatio 0 1 0 3 = _
  rw [PluckerCoordinates.crossRatio_eq_none]
  exact Or.inl ((fourCoordinates 2).repeated _ 0 1 (by decide) rfl)

example : (four 0).crossRatio 0 1 2 3 = some 0 := four_ratio _

example : (StrongCoefficientMatroid.map (Krasner.support ℚ) (four 2)).crossRatio 0 1 2 3 =
    some (Krasner.support ℚ 2) := by
  rw [StrongCoefficientMatroid.crossRatio_map, four_ratio]
  rfl

def line (x : ℚ) := StrongCoefficientMatroid.mk (lineCoordinates x) (line_strong x)

theorem line_changed : labelUnits • line 1 = line 2 ∧ line 1 ≠ line 2 := by
  unfold line
  rw [StrongCoefficientMatroid.smul_mk, StrongCoefficientMatroid.mk_eq_mk,
    line_label_rescaling, ne_eq, StrongCoefficientMatroid.mk_eq_mk]
  exact ⟨PluckerCoordinates.scalarEquivalent_refl _, line_not_scalarEquivalent⟩

example : (labelUnits • (line 1).toWeak).native = (line 2).native := by
  rw [← StrongCoefficientMatroid.toWeak_smul, line_changed.1]
  rfl

example (t : Fin 4 → ℚˣ) : t • (t⁻¹ • four 2) = four 2 := smul_inv_smul t _

example (t : Fin 4 → ℚˣ) (M : StrongCoefficientMatroid ℚ (Fin 4) 0) :
    t • M = M := all_loop_rank_zero_unique.elim _ _

example (M : StrongCoefficientMatroid Krasner (Fin 4) 2) :
    M.toWeak = KrasnerRecovery.weakStrongEquiv.symm M := rfl

end Examples.MatroidRescaling
