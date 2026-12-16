import Applications.Matroid.SignedChart
import Applications.Matroid.ProjectiveRatios

/-! # Projective chirotopes, signed circuits and realizable row signs -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Coefficients Coefficients.SignTract
variable {k l E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [Field l] [LinearOrder l] [IsStrictOrderedRing l] {r : ℕ}
  {v : E → Fin r → k} {u : E → Fin r → l}
  (hv : ∃ b, minor v b ≠ 0) (hu : ∃ b, minor u b ≠ 0)

/-- Signs of maximal minors modulo one global sign. -/
noncomputable def projectiveChirotope (v : E → Fin r → k) (hv : ∃ b, minor v b ≠ 0) :
    StrongCoefficientMatroid SignType E r :=
  StrongCoefficientMatroid.map (signMap k)
    (StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv))

theorem projectiveChirotope_eq_iff_replacements :
    projectiveChirotope v hv = projectiveChirotope u hu ↔
      (∀ b, minor v b ≠ 0 ↔ minor u b ≠ 0) ∧
      ∀ b, minor v b ≠ 0 → ∀ i e, signMap k (replacementChart (maximalMinors v hv) b e i) =
        signMap l (replacementChart (maximalMinors u hu) b e i) := by
  rw [projectiveChirotope,projectiveChirotope,StrongCoefficientMatroid.map_mk,
    StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.mk_eq_mk,
    PluckerCoordinates.scalarEquivalent_iff_ratios ((maximalMinors_strong v hv).map (signMap k)).exchange]
  simp only [PluckerCoordinates.map_apply,maximalMinors_apply,ne_eq,Hom.map_eq_zero_iff,
    replacementChart,map_div₀]

theorem projectiveChirotope_map (f : k →+* l) (hf : StrictMono f) :
    projectiveChirotope (fun e i ↦ f (v e i)) (mapped_minor_exists f v hv) =
      projectiveChirotope v hv := by
  rw [projectiveChirotope,projectiveChirotope,StrongCoefficientMatroid.map_mk,
    StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.mk_eq_mk]
  refine ⟨1,?_⟩
  ext b
  simp only [PluckerCoordinates.scale_apply,Units.val_one,one_mul,PluckerCoordinates.map_apply,
    maximalMinors_apply,minor_map,signMap_apply]
  rcases lt_trichotomy (minor v b) 0 with hn|hn|hn
  · rw [sign_eq_neg_one_iff.mpr hn,sign_eq_neg_one_iff.mpr (by simpa using hf hn)]
  · simp [hn]
  rw [sign_eq_one_iff.mpr hn,sign_eq_one_iff.mpr (by simpa using hf hn)]

variable [Fintype E]

theorem projectiveChirotope_eq_iff_signed_circuits :
    projectiveChirotope v hv = projectiveChirotope u hu ↔ IsSignedCircuit v = IsSignedCircuit u := by
  rw [projectiveChirotope_eq_iff_replacements]
  constructor
  · rintro ⟨hs,hr⟩
    rw [isSignedCircuit_eq_iff_dependency_signs,← rowSpace_orthogonal,← rowSpace_orthogonal]
    apply Set.Subset.antisymm
    · apply orthogonal_signs_subset
      exact minimal_row_sign_of_replacements hu hv (fun b ↦ (hs b).mpr)
        (fun b hb i e ↦ (hr b ((hs b).mpr hb) i e).symm)
    exact orthogonal_signs_subset (minimal_row_sign_of_replacements hv hu (fun b ↦ (hs b).mp) hr)
  intro he
  have h := row_signs_eq_of_signed_circuits he
  exact ⟨fun _ ↦ ⟨minor_ne_zero_of_row_signs hv hu h,minor_ne_zero_of_row_signs hu hv h.symm⟩,
    fun _ hb ↦ replacement_sign_of_row_signs hv hu h hb⟩

theorem projectiveChirotope_eq_iff_row_signs :
    projectiveChirotope v hv = projectiveChirotope u hu ↔
      signFamily (rowSpace v) = signFamily (rowSpace u) :=
  (projectiveChirotope_eq_iff_signed_circuits hv hu).trans (isSignedCircuit_eq_iff_row_signs v u)

include hv in
theorem signed_circuits_map (f : k →+* l) (hf : StrictMono f) :
    IsSignedCircuit (fun e i ↦ f (v e i)) = IsSignedCircuit v :=
  (projectiveChirotope_eq_iff_signed_circuits _ _).mp (projectiveChirotope_map hv f hf)

include hv in
theorem row_signs_map (f : k →+* l) (hf : StrictMono f) :
    signFamily (rowSpace (fun e i ↦ f (v e i))) = signFamily (rowSpace v) :=
  (projectiveChirotope_eq_iff_row_signs _ _).mp (projectiveChirotope_map hv f hf)

end Applications.Matroid.FieldPlucker
