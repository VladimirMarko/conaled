import Applications.Matroid.SignatureOrthogonality
import Examples.MatroidSignedComplement
import Examples.MatroidUniformObstruction

/-! # Signed cancellation and a sharp orthogonality cutoff -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSignatureOrthogonality
open Applications.Matroid PluckerCoordinates SignedComplement Coefficients
open MatroidSignedComplement MatroidUniformObstruction

/-- On the parallel pair the normalized circuit takes opposite values,
and the cocircuit is constant. -/
theorem opposite :
    let a := Equiv.refl Pair
    ∃ x ∈ parallel.circuitVectors a, ∃ y ∈ parallel.cocircuitVectors,
      x (Sum.inl 0) = -1 ∧ x (Sum.inr 0) = 1 ∧ y = (fun _ ↦ 1) ∧
        NullFamily (fun e ↦ x e * y e) := by
  intro a
  have hp : parallel.Strong := rankOne_strong _ _
  have hc : parallel.signedComplement a (a ∘ Sum.inr) ≠ 0 := by
    rw [signedComplement_apply]
    exact mul_ne_zero (orientation_ne_zero _ _) one_ne_zero
  have hx := replacement_mem hc 0
  have hy := replacement_mem (show parallel (a ∘ Sum.inl) ≠ 0 from one_ne_zero) 0
  refine ⟨_,hx,_,hy,parallel_ratio,?_,?_,(strong_iff_orthogonal a hp.weak).mp hp _ hx _ hy⟩
  · exact (FieldPlucker.replacementChart_basis _ hc 0 0).trans (ite_eq_left rfl)
  · ext
    simp [FieldPlucker.replacementChart,parallel,rankOne]

theorem reference_change (a : Pair ≃ Pair) :
    parallel.circuitVectors a = parallel.circuitVectors (Equiv.refl Pair) :=
  parallel.circuitVectors_change a (parallel.strong_of_rank_le_one le_rfl).weak _

open CountingTract
local instance : Fact (2 ≤ 2+1) := ⟨by decide⟩

def order : (Fin 3 ⊕ Fin 3) ≃ Labels 2 := (shift 3 2).symm

theorem pivot (i : Fin 4) :
    let p := obstruction 2
    let x := (p.signedComplement order).tailVector Sum.inr
    let y := p.tailVector Sum.inr
    x (Sum.inl i) / x (Sum.inl 0) * (y (Sum.inl i) / y (Sum.inl 0)) =
      p.relationTerms Sum.inl Sum.inr i / p.relationTerms Sum.inl Sum.inr 0 :=
  (obstruction 2).tail_product_ratio order (Equiv.refl _) Sum.inr i 0

theorem cutoff :
    OrthogonalUpTo ((obstruction 2).circuitVectors order) (obstruction 2).cocircuitVectors 3 ∧
    ¬ OrthogonalUpTo ((obstruction 2).circuitVectors order) (obstruction 2).cocircuitVectors 4 :=
  ⟨weak_orthogonal order six_labels.2.2.1,
    mt (bounded_iff_orthogonal order six_labels.2.2.1 4).mpr not_next_bound⟩

theorem four_contributors :
    ((obstruction 2).termSupport Sum.inl Sum.inr).ncard = 4 := by
  have h := four_terms.1
  rwa [term_count_eq _ _ _ Sum.inl_injective] at h

theorem small_support (x : Fin 4 → Labels 2) (y : Fin 2 → Labels 2)
    (h : ((obstruction 2).termSupport x y).ncard ≤ 3) :
    NullFamily ((obstruction 2).relationTerms x y) :=
  (bounded_iff_termSupport six_labels.2.2.1 3).mp
    ((bounded_iff_orthogonal order six_labels.2.2.1 3).mpr cutoff.1) x y h

/-- On forgetting to Krasner the three-label test persists, and the
previously failing test at four now passes too. -/
theorem forget :
    let p := (obstruction 2).map (Krasner.support _)
    OrthogonalUpTo (p.circuitVectors order) p.cocircuitVectors 3 ∧
      OrthogonalUpTo (p.circuitVectors order) p.cocircuitVectors 4 := by
  intro p
  exact ⟨orthogonal_map order (Krasner.support _) cutoff.1,
    (bounded_iff_orthogonal order krasner_recovery.1.weak 4).mp (krasner_recovery.1.bounded _)⟩

end Examples.MatroidSignatureOrthogonality
