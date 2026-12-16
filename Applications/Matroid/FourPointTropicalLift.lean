import Applications.Matroid.FourPointInvariant
import Applications.Matroid.FourPointTropical
import Applications.Matroid.TropicalResidue

/-! # Lifting tropical four-point classes over a specified valued field -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients TropicalValue

section
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] (f : Hom F G)

/-- A lift up to relabelling can be relabelled back over the source tract. -/
theorem mem_range_mapUnlabelled (z : NullPair G) :
    Quotient.mk (substitutionRel _) z ∈ Set.range (mapUnlabelled f) ↔
      z ∈ Set.range (NullPair.map f) := by
  constructor
  · rintro ⟨o,h⟩
    induction o using Quotient.inductionOn with
    | _ w =>
      change Quotient.mk (substitutionRel _) (w.map f) = _ at h
      obtain ⟨σ,hσ⟩ := Quotient.exact h
      exact ⟨w.permute σ, (NullPair.map_permute f w σ).trans hσ⟩
  · rintro ⟨w,rfl⟩
    exact ⟨Quotient.mk _ w,rfl⟩

theorem mem_range_mapStrong (o : StrongOrbits G) :
    o ∈ Set.range (mapStrong f) ↔ strongPairEquiv o ∈ Set.range (NullPair.map f) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨strongPairEquiv p, (strongPairEquiv.apply_symm_apply _).symm⟩
  · rintro ⟨w,h⟩
    exact ⟨strongPairEquiv.symm w, by rw [mapStrong, Equiv.apply_symm_apply, h,
      Equiv.symm_apply_apply]⟩

end

namespace Tropical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem pushforward (o : StrongOrbits K) :
    (strongPairEquiv (mapStrong (ofValuation v) o)).val =
      (ofValue (v (strongEquiv o).val), ofValue (v (1 - (strongEquiv o).val))) := by
  rw [mapStrong, Equiv.apply_symm_apply]
  simp only [NullPair.map, strongPairEquiv_field, ofValuation_apply]

theorem lift_first (a : Radius Γ) :
    first a ∈ Set.range (NullPair.map (ofValuation v)) ↔
      ∃ x : K, v x = a.val ∧ v (1 - x) = 1 := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨(parameterEquiv w).val, ?_⟩
    have he := congrArg Subtype.val h
    simp only [NullPair.map, parameterEquiv_apply w, ofValuation_apply, first, Prod.mk.injEq] at he
    exact he
  · rintro ⟨x,hx,hy⟩
    have hn : x ≠ 0 := (v.ne_zero_iff).mp (hx.symm ▸ a.property.1.ne')
    have ho : x ≠ 1 := by
      rintro rfl
      simp at hy
    let t : Parameter K := ⟨x,hn,ho⟩
    refine ⟨parameterEquiv.symm t, Subtype.ext ?_⟩
    simp only [NullPair.map, parameterEquiv_apply (parameterEquiv.symm t), Equiv.apply_symm_apply,
      ofValuation_apply, t, hx, hy]
    rfl

/-- A radius away from the center must be attained in the given target.
At the center the obstruction lives in the residue field. -/
def Liftable (a : Radius Γ) : Prop :=
  if a.val = 1 then ∃ y : IsLocalRing.ResidueField v.valuationSubring, y ≠ 0 ∧ y ≠ 1
  else a.val ∈ Set.range v

theorem lift_unlabelled (a : Radius Γ) :
    unlabelledEquiv a ∈ Set.range (mapUnlabelled (ofValuation v)) ↔ Liftable v a := by
  change Quotient.mk (substitutionRel _) (first a) ∈ _ ↔ _
  rw [mem_range_mapUnlabelled, lift_first, Liftable]
  split
  next h => rw [h, residue_criterion]
  next h =>
    constructor
    · rintro ⟨x,hx,_⟩
      exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,hx,v.map_one_sub_of_lt (hx.trans_lt (lt_of_le_of_ne a.property.2 h))⟩

theorem lift_strong (o : StrongOrbits (TropicalValue Γ)) :
    o ∈ Set.range (mapStrong (ofValuation v)) ↔
      Liftable v (unlabelledEquiv.symm (Quotient.mk (substitutionRel _) (strongPairEquiv o))) := by
  rw [← lift_unlabelled, Equiv.apply_symm_apply, mem_range_mapUnlabelled, mem_range_mapStrong]

theorem lift_labelled (t : Tripod Γ) :
    labelledEquiv t ∈ Set.range (mapStrong (ofValuation v)) ↔ Liftable v (radius t) := by
  rw [lift_strong, labelledEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change Liftable v (unlabelledEquiv.symm (Quotient.mk _ (point t))) ↔ _
  rw [forget_point, Equiv.symm_apply_apply]

end Tropical
end Applications.Matroid.FourPoint
