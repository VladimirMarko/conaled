import Applications.Matroid.ComplementAnnihilator
import Applications.Matroid.Chirotope
import Applications.Matroid.TropicalValuation

/-! # Annihilator images, a sign obstruction and boundary ranks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidComplementAnnihilator
open Applications.Matroid FieldPlucker Coefficients PluckerCoordinates

/-- The first failed bound, when present, survives exactly. -/
theorem hierarchy_gap {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    {r s m : ℕ} (p : PluckerCoordinates F E r) (a : (Fin r ⊕ Fin s) ≃ E) :
    ((p.signedComplement a).Bounded m ∧ ¬ (p.signedComplement a).Bounded (m+1)) ↔
      (p.Bounded m ∧ ¬ p.Bounded (m+1)) := by
  rw [signedComplement_bounded_iff,signedComplement_bounded_iff]

variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

theorem signed_image [LinearOrder k] [IsStrictOrderedRing k]
    (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    StrongCoefficientMatroid.map (SignTract.signMap k)
      (dual (StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv))) =
      (projectiveChirotope v hv).dual :=
  image_dual _ _

theorem tropical_image {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation k Γ) (P : StrongCoefficientMatroid k E r) :
    StrongCoefficientMatroid.map (TropicalValue.ofValuation v) (dual P) =
      (StrongCoefficientMatroid.map (TropicalValue.ofValuation v) P).dual :=
  image_dual _ _

theorem unsigned_fails :
    ![(1 : ℚ),1] ∉ dependencySpace (fun _ : Fin 2 => ![(1 : ℚ)]) ∧
    ![(-1 : ℚ),1] ∈ dependencySpace (fun _ : Fin 2 => ![(1 : ℚ)]) := by
  norm_num [mem_dependencySpace, Fin.sum_univ_two,Fin.forall_fin_one]

theorem empty_ground (P : StrongCoefficientMatroid ℚ (Fin 0) 0) :
    P.dual = dual P := tractDual_eq_dual _

theorem zero_rank :
    let P := StrongCoefficientMatroid.mk (rankZero (F := k) (E := E)) rankZero_strong
    P.dual = dual P := tractDual_eq_dual _

theorem full_rank (P : StrongCoefficientMatroid k E (Fintype.card E)) :
    P.dual = dual P := tractDual_eq_dual _

end Examples.MatroidComplementAnnihilator
