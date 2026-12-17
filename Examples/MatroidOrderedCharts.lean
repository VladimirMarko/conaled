import Applications.Matroid.OrderedQuadric
import Applications.Matroid.TractDuality
import Examples.MatroidChartOverlap

/-! # Normalized ordered chart observations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidOrderedCharts
open Applications.Matroid Coefficients PluckerBand PluckerCoordinates
  MatroidChartOverlap PluckerCharts.FieldChart

abbrev Labels := Fin 1 ⊕ Fin 3

def rankThree : Chart (Sum.inr : Fin 3 → Labels) ℚ := by
  let p := rankOne (E := Labels) (fun _ => (1 : ℚ)) ⟨Sum.inl 0,one_ne_zero⟩
  let d := Equiv.refl Labels
  have hp : p.Strong := rankOne_strong _ _
  refine ⟨(strongEquiv.symm ⟨p.signedComplement d,hp.signedComplement d⟩).val,?_⟩
  change p.signedComplement d (d ∘ Sum.inr) = 1
  rw [signedComplement_apply,SignedComplement.orientation_self,one_mul]
  rfl

/-- One transposition reverses the sign of every normalized coordinate. -/
theorem odd_permutation :
    let σ := Equiv.swap (0 : Fin 3) 1
    let c := rankThree.val.normalize (Sum.inr ∘ σ) (rankThree.permute_unit σ)
    c.val.val Sum.inr = -1 ∧ c.project = rankThree.project := by
  intro σ c
  constructor
  · unfold c
    rw [rankThree.permute σ]
    change FreeBand.signMap _ * rankThree.val.val Sum.inr = _
    rw [rankThree.property,mul_one,Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      FreeBand.signMap_neg_one,ring_negative]
  · exact (Chart.project_eq_iff rankThree c).mpr ⟨_,rfl⟩ |>.symm

theorem rank_three_basis : rankThree.project.native.IsBase (Set.range (Sum.inr : Fin 3 → Labels)) :=
  (Chart.covers _).mp ⟨rankThree,rfl⟩

/-- Read the old pivot in the new normalization by transporting the
actual rational map between the two presentations of the overlap. -/
theorem half :
    let U : Set (Fin 2 → Fin 4) := {pair .p12,pair .p14}
    let f := (quadricOverlapHom (B := ℚ) .p12 .p14 (U := U) rfl).symm twoMap
    let g := f.comp (transition (pair .p12) (show pair .p14 ∈ U by simp [U]))
    g (patchCoordinate (pair .p14) U (pair .p12)) = 1/2 := by
  intro U f g
  have h := quadric_transition .p12 .p14 (U := U) rfl f
  rw [show quadricOverlapHom .p12 .p14 (U := U) rfl f = twoMap from
    Equiv.apply_symm_apply _ _] at h
  have ht := transition_two
  rw [h] at ht
  exact (PluckerCharts.overlapHomEquiv_symm_coordinate .p14 .p12
    (quadricOverlap .p14 .p12 (U := U) (Set.pair_comm _ _)
      (patchHomEquiv _ _ g)) .p12).symm.trans ht

theorem repeated : IsEmpty (Chart (![0,0] : Fin 2 → Fin 4) (ZMod 4)) := by
  have : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
  exact ⟨fun q => (by decide : (0 : Fin 2) ≠ 1) (q.injective rfl)⟩

theorem overrank (j : Fin 4 → Fin 3) : IsEmpty (Hom (ChartAlgebra j) ℚ) :=
  ⟨fun f => (Chart.overrank (by simp : Fintype.card (Fin 3) < 4)).false (chartHomEquiv j f)⟩

theorem empty_index (f g : Hom (ChartAlgebra (Fin.elim0 : Fin 0 → Empty)) ℤ) : f = g := by
  let := emptyTuple (B := ℤ) (Fin.elim0 : Fin 0 → Empty)
  exact (chartHomEquiv _).injective (Subsingleton.elim _ _)

theorem trivial (j : Fin 3 → Fin 1) :
    Nonempty (Hom (PatchAlgebra j Set.univ) (ZMod 1)) := by
  refine ⟨(patchHomEquiv _ _).symm ⟨default,fun i _ => ?_⟩⟩
  exact isUnit_of_subsingleton _

/-- Transport the iterated localization to one denominator set and compare
the two-step change with the direct change as maps into the rationals. -/
theorem three_maps :
    let U : Set (Fin 2 → Fin 4) := {pair .p12,pair .p14,pair .p34}
    let f := (quadricTripleHom (B := ℚ) .p12 .p14 .p34 (U := U) rfl).symm threeMap
    let hk : pair .p14 ∈ U := by simp [U]
    let hl : pair .p34 ∈ U := by simp [U]
    (f.comp (transition (pair .p12) hk)).comp (transition (pair .p14) hl) =
      f.comp (transition (pair .p12) hl) := by
  intro U f hk hl
  rw [Hom.comp_assoc,transition_comp]

theorem numerator_nonunit :
    let p := (quadricChart .p12).symm integralOverlap.val
    let f := (chartHomEquiv _).symm p
    ¬ ∃ g : Hom (PatchAlgebra (pair .p12) {pair .p12,pair .p14}) ℤ,
      g.comp (BandLocalization.unit (denominators (pair .p12) {pair .p12,pair .p14})) = f := by
  intro p f
  rw [pair_lift_iff]
  unfold f
  rw [chartHomEquiv_symm_coordinate]
  change ¬IsUnit ((quadricChart .p12 p).val .p14)
  unfold p
  rw [Equiv.apply_symm_apply]
  change ¬ IsUnit (2 : ℤ)
  norm_num [Int.isUnit_iff]

end Examples.MatroidOrderedCharts
