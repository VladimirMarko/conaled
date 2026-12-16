import Applications.Matroid.DualTransport
import Examples.MatroidFieldDuality

/-! # Inverse weights, a loop swap and extension of a rational representation -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidDualTransport
open Applications.Matroid FieldPlucker MatroidFieldDuality MatroidPositive Coefficients

def weights (i : Fin 4) : ℚˣ := if i = 1 then Units.mk0 2 (by decide) else 1

theorem inverse_weights : dual (weights • system) = weights⁻¹ • dual system :=
  dual_smul weights system

/-- Using the same weights twice would pair the row and dependency
with value four minus one, even though native supports agree. -/
theorem same_weights_fail :
    (dual (weights • system)).native = (weights • dual system).native ∧
      dual (weights • system) ≠ weights • dual system := by
  refine ⟨by rw [inverse_weights]; simp,fun he ↦ ?_⟩
  have hy : labelScale weights pair ∈ (toSubspace (dual (weights • system))).val := by
    rw [he,toSubspace_smul_val,exchanged.2.2]
    exact ⟨pair,positive_pair.1,rfl⟩
  have hx : labelScale weights (fun i ↦ columns i 0) ∈ (toSubspace (weights • system)).val := by
    rw [toSubspace_smul_val,system,toSubspace_mk,coordinateSubspace_minors]
    exact ⟨_,Submodule.subset_span ⟨0,rfl⟩,rfl⟩
  rw [toSubspace_dual] at hy
  have ho : dotProduct (labelScale weights (fun i ↦ columns i 0)) (labelScale weights pair) = 0 :=
    hy _ hx
  norm_num [dotProduct,Fin.sum_univ_succ,labelScale_apply,weights,columns,pair] at ho

def swapEnds : Fin 4 ≃ Fin 4 := Equiv.swap 0 3

theorem swap_dual : dual (system.relabel swapEnds) = (dual system).relabel swapEnds :=
  dual_relabel swapEnds system

theorem swap_changes_dual : dual (system.relabel swapEnds) ≠ dual system := by
  have hz : Pi.single (0 : Fin 4) (1 : ℚ) ∈ (toSubspace (dual system)).val := by
    rw [exchanged.2.2,mem_dependencySpace]
    intro i
    fin_cases i <;> norm_num [columns,Fin.sum_univ_succ]
  let L := LinearEquiv.funCongrLeft ℚ ℚ swapEnds.symm
  have hm : L (Pi.single 0 1) ∈ (toSubspace (dual (system.relabel swapEnds))).val := by
    rw [swap_dual,toSubspace_relabel_val]
    exact ⟨_,hz,rfl⟩
  intro he
  rw [he,exchanged.2.2,mem_dependencySpace] at hm
  have h := hm 1
  change ∑ i, columns i 1 * (Pi.single 0 1 : Fin 4 → ℚ) (swapEnds.symm i) = 0 at h
  norm_num [columns,Fin.sum_univ_succ] at h
  change (Pi.single 0 1 : Fin 4 → ℚ) (swapEnds.symm 3) = 0 at h
  rw [show swapEnds.symm 3 = 0 by decide,Pi.single_eq_same] at h
  exact one_ne_zero h

theorem extend_real :
    dual (system.map (Hom.ofRingHom (algebraMap ℚ ℝ))) =
      (dual system).map (Hom.ofRingHom (algebraMap ℚ ℝ)) :=
  dual_map _ _

end Examples.MatroidDualTransport
