import Applications.Matroid.ComponentTransport
import Applications.Matroid.Krasner
import Examples.MatroidSeparated

/-! # Erasing a relative sign without merging basis components -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidComponentTransport
open Applications.Matroid Applications.Matroid.Coefficients MatroidSeparated MatroidThreeTerm Set

theorem sign_loss :
    ¬ (separated.scale signs).glue.ScalarEquivalent separated.glue ∧
      (separated.scale signs).glue.map (Krasner.support ℚ) =
        separated.glue.map (Krasner.support ℚ) := by
  refine ⟨distinct_classes, PluckerCoordinates.ext ?_⟩
  intro x
  have he := same_support (range x)
  rw [PluckerCoordinates.isBase_range,PluckerCoordinates.isBase_range,ne_eq,ne_eq,
    not_iff_not] at he
  simp [Krasner.supportMap,he]

theorem erased_components :
    ((separated.scale signs).glue.map (Krasner.support ℚ)).componentSet =
      range (fun a ↦ (triple a).map (Krasner.support ℚ)) := by
  rw [sign_loss.2,PluckerCoordinates.componentSet_map,
    separated.componentSet_glue (fun a ↦ (strong a).exchange), ← range_comp]
  rfl

theorem distinct_images :
    Function.Injective (fun a ↦ (triple a).map (Krasner.support ℚ)) :=
  separated.injective_map _

theorem two_components :
    ((separated.scale signs).glue.map (Krasner.support ℚ)).componentSet.ncard = 2 := by
  rw [erased_components,ncard_range_of_injective distinct_images]
  simp

/-- Every three-term system through rank two has a singleton decomposition,
including the unique basis at rank zero. -/
theorem low_rank {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    {r : ℕ} (hr : r ≤ 2) (p : PluckerCoordinates F E r) (hp : p.ThreeTerm) :
    (PluckerCoordinates.decompositionEquiv F E r ⟨p,hp⟩).val = {p} :=
  (hp.weak_of_rank_le_two hr).componentSet_eq_singleton

end Examples.MatroidComponentTransport
