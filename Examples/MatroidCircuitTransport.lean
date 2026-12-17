import Applications.Matroid.CircuitStabilizer
import Examples.MatroidStabilizer
import Examples.MatroidSignatureOrthogonality

/-! # Reciprocal label factors and a strict change of coefficients -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCircuitTransport
open Applications.Matroid PluckerCoordinates Coefficients ModularCircuits
  MatroidSignedComplement MatroidStabilizer

def doubleLeft : Pair → ℚˣ := Sum.elim (fun _ => Units.mk0 2 (by decide)) (fun _ => 1)

/-- Doubling the first column halves the corresponding circuit entry
and doubles its cocircuit partner. Both right entries remain one. -/
theorem parallel_entries :
    let p := parallel.rescale doubleLeft
    ∃ x ∈ p.circuitVectors (Equiv.refl Pair), ∃ y ∈ p.cocircuitVectors,
      x (Sum.inl 0) = -1/2 ∧ x (Sum.inr 0) = 1 ∧
      y (Sum.inl 0) = 2 ∧ y (Sum.inr 0) = 1 := by
  intro p
  obtain ⟨x,hx,_,hy,hl,hr,rfl,_⟩ := MatroidSignatureOrthogonality.opposite
  unfold p
  rw [circuitVectors_rescale doubleLeft parallel _ (rankOne_strong _ _).weak,cocircuitVectors_rescale]
  refine ⟨_,Set.mem_image_of_mem _ hx,_,Set.mem_image_of_mem _ hy,?_⟩
  norm_num [diagonal,doubleLeft,hl,hr]

/-- In the mixed example 0 is a loop and 3 a coloop. Neither scale
is constrained by the parallel circuit on 1 and 2. -/
theorem mixed_fixed (t : Fin 4 → ℚˣ) :
    let S := projective mixed.toWeak
    diagonal t⁻¹ '' S.circuits = S.circuits ↔ t 1 = t 2 := by
  intro S
  rw [← S.fixed_iff,S.smul_eq_iff,← mixed_stabilizer,mixed.smul_eq_iff]
  unfold S
  rw [ModularCircuits.native,StrongCoefficientMatroid.native_toWeak]

theorem empty (S : ModularCircuits ℚ (Fin 0) 0) (t : Fin 0 → ℚˣ) :
    S.rescale t = S := by rw [Subsingleton.elim t 1,S.rescale_one]

open CountingTract MatroidUniformObstruction
local instance : Fact (2 ≤ 2+1) := ⟨by decide⟩

/-- Erasing coefficients can restore four-term elimination while the
ordinary matroid remains fixed. -/
theorem support_gain :
    let S := projective (WeakCoefficientMatroid.mk (obstruction 2) six_labels.2.2.1)
    let T := S.map (Krasner.support _)
    S.toWeak.matroid = T.toWeak.matroid ∧ ¬ ModularElimination S.circuits 4 ∧ T.Strong := by
  intro S T
  refine ⟨(native_map S _).symm,?_,?_⟩
  · unfold S
    rw [projective_circuits MatroidSignatureOrthogonality.order,
      modular_iff_bounded six_labels.2.2.1]
    exact not_next_bound
  intro m
  unfold T S
  rw [map_projective,WeakCoefficientMatroid.map_mk,
    projective_circuits MatroidSignatureOrthogonality.order,
    modular_iff_bounded (six_labels.2.2.1.map _)]
  exact krasner_recovery.1.bounded _

end Examples.MatroidCircuitTransport
