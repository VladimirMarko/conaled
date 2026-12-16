import Applications.Matroid.FourPointTropicalLift
import Applications.Matroid.FourPointStrata

/-! # The tropical radius from the unscaled four-point invariant -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint.Tropical
open Coefficients TropicalValue IsLocalRing
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem invariant_mk (x : Parameter K) :
    unlabelledInvariant (Quotient.mk (substitutionRel _) (parameterEquiv.symm x)) = invariant x := by
  change invariant (parameterEquiv (parameterEquiv.symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- Radius of the actual coefficient image, in the specified target group. -/
def imageRadius (o : Unlabelled K) : Radius Γ :=
  unlabelledEquiv.symm (mapUnlabelled (ofValuation v) o)

/-- Relabel over the original field so that the first ratio has the specified
radius and the complementary ratio is a unit of the valuation ring. -/
theorem normalized (o : Unlabelled K) :
    ∃ x : Parameter K, Quotient.mk (substitutionRel _) (parameterEquiv.symm x) = o ∧
      v x.val = (imageRadius v o).val ∧ v (1 - x.val) = 1 := by
  induction o using Quotient.inductionOn with
  | _ z =>
    let a := imageRadius v (Quotient.mk (substitutionRel _) z)
    have he : Quotient.mk (substitutionRel _) (z.map (ofValuation v)) = unlabelledEquiv a :=
      (unlabelledEquiv.apply_symm_apply _).symm
    obtain ⟨σ,hσ⟩ := Quotient.exact (show Quotient.mk (substitutionRel _) (z.map (ofValuation v)) =
      Quotient.mk _ (first a) from he)
    refine ⟨parameterEquiv (z.permute σ), ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact (Quotient.sound (s := substitutionRel K) (show substitutionRel K z (z.permute σ)
        from ⟨σ,rfl⟩)).symm
    · have h := congrArg Subtype.val ((NullPair.map_permute (ofValuation v) z σ).trans hσ)
      simp only [NullPair.map, parameterEquiv_apply (z.permute σ), ofValuation_apply, first,
        Prod.mk.injEq] at h
      exact h

theorem invariant_of_lt (x : Parameter K) (h : v x.val < 1) :
    v (invariant x) = (v x.val)⁻¹ ^ 2 := by
  have hn : v (x.val^2 - x.val + 1) = 1 := by
    rw [show x.val^2 - x.val + 1 = 1 - x.val * (1 - x.val) by ring]
    apply v.map_one_sub_of_lt
    rwa [map_mul, v.map_one_sub_of_lt h, mul_one]
  rw [invariant, v.map_div, map_pow, hn, map_mul, map_pow, map_pow,
    v.map_one_sub_of_lt h, one_pow, one_pow, mul_one, one_div, inv_pow]

theorem invariant_of_units (x : Parameter K) (hx : v x.val = 1) (hy : v (1-x.val) = 1) :
    v (invariant x) = v (x.val^2 - x.val + 1) ^ 3 := by
  rw [invariant, v.map_div, map_pow, map_mul, map_pow, map_pow, hx, hy, one_pow, one_mul, div_one]

/-- All cancellation at the center is removed by taking the maximum with one. -/
theorem max_invariant (o : Unlabelled K) :
    max 1 (v (unlabelledInvariant o)) = (imageRadius v o).val⁻¹ ^ 2 := by
  obtain ⟨x,ho,hx,hy⟩ := normalized v o
  have he : unlabelledInvariant o = invariant x := by
    rw [← ho, invariant_mk]
  rw [he, ← hx]
  have h : v x.val ≤ 1 := hx.trans_le (imageRadius v o).property.2
  rcases h.eq_or_lt with eq | lt
  · rw [invariant_of_units v x eq hy, eq, inv_one, one_pow]
    apply max_eq_left
    apply pow_le_one₀ zero_le
    apply (v.map_add _ _).trans
    apply max_le _ (map_one v).le
    exact (v.map_sub _ _).trans (by rw [map_pow, eq, one_pow, max_self])
  · rw [invariant_of_lt v x lt]
    exact max_eq_right (one_le_pow₀ ((one_le_inv₀ (lt_of_le_of_ne zero_le
      ((v.ne_zero_iff.mpr x.property.1).symm))).mpr h))

theorem image_eq_iff (o p : Unlabelled K) :
    mapUnlabelled (ofValuation v) o = mapUnlabelled (ofValuation v) p ↔
      max 1 (v (unlabelledInvariant o)) = max 1 (v (unlabelledInvariant p)) := by
  rw [max_invariant, max_invariant, pow_left_inj₀ zero_le zero_le (by decide), inv_inj,
    ← Subtype.ext_iff, imageRadius, imageRadius, unlabelledEquiv.symm.injective.eq_iff]

theorem center_iff (o : Unlabelled K) :
    (imageRadius v o).val = 1 ↔ v (unlabelledInvariant o) ≤ 1 := by
  rw [← max_eq_left_iff, max_invariant, ← one_pow (M := Γ) 2,
    pow_left_inj₀ zero_le zero_le (by decide), inv_eq_one, one_pow]

/-- Reduction of a parameter for which both ratios have value one. -/
def reduction (x : Parameter K) (hx : v x.val = 1) (hy : v (1 - x.val) = 1) :
    Parameter (ResidueField v.valuationSubring) :=
  let t : v.valuationSubring := ⟨x.val,(v.mem_valuationSubring_iff _).mpr hx.le⟩
  ⟨residue _ t, (residue_ne_zero v t).mpr hx, (residue_ne_one v t).mpr hy⟩

theorem invariant_lt_iff (x : Parameter K) (hx : v x.val = 1) (hy : v (1 - x.val) = 1) :
    v (invariant x) < 1 ↔ Equianharmonic (reduction v x hx hy) := by
  let t : v.valuationSubring := ⟨x.val,(v.mem_valuationSubring_iff _).mpr hx.le⟩
  rw [invariant_of_units v x hx hy, pow_lt_one_iff_of_nonneg zero_le (by decide)]
  change _ ↔ (residue _ t)^2 - residue _ t + 1 = 0
  rw [← map_pow, ← map_sub, ← map_one (residue v.valuationSubring), ← map_add,
    residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

theorem drop_iff (o : Unlabelled K) :
    v (unlabelledInvariant o) < 1 ↔
      ∃ (x : Parameter K) (hx : v x.val = 1) (hy : v (1 - x.val) = 1),
        Quotient.mk (substitutionRel _) (parameterEquiv.symm x) = o ∧
          Equianharmonic (reduction v x hx hy) := by
  constructor
  · intro h
    obtain ⟨x,ho,hx,hy⟩ := normalized v o
    have hu := hx.trans ((center_iff v o).mpr h.le)
    refine ⟨x,hu,hy,ho,(invariant_lt_iff v x hu hy).mp ?_⟩
    rwa [← ho, invariant_mk] at h
  · rintro ⟨x,hx,hy,rfl,h⟩
    rw [invariant_mk, invariant_lt_iff v x hx hy]
    exact h

end Applications.Matroid.FourPoint.Tropical
