import Applications.Matroid.DualSupport
import Applications.Matroid.Rescaling

/-! # Row spaces under relabelling and independent rescaling -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function
variable {E D : Type*}
section
variable {k : Type*} [CommSemiring k]

/-- Diagonal action on the ambient label coordinates. -/
def labelScale (t : E → kˣ) : (E → k) ≃ₗ[k] (E → k) :=
  LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.smulOfUnit (t i))

theorem labelScale_apply (t : E → kˣ) (x : E → k) (i : E) :
    labelScale t x i = (t i : k) * x i := rfl

end
variable {k : Type*} [Field k] {r : ℕ}

theorem rowSpace_rescale (v : E → Fin r → k) (t : E → kˣ) :
    rowSpace (t • v) = (rowSpace v).map (labelScale t).toLinearMap := by
  rw [rowSpace,rowSpace,Submodule.map_span,← range_comp]
  rfl

theorem rowSpace_relabel (v : E → Fin r → k) (e : E ≃ D) :
    rowSpace (v ∘ e.symm) = (rowSpace v).map (LinearEquiv.funCongrLeft k k e.symm).toLinearMap := by
  rw [rowSpace,rowSpace,Submodule.map_span,← range_comp]
  rfl

theorem relabel_full (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) (e : E ≃ D) :
    ∃ x, minor (v ∘ e.symm) x ≠ 0 := by
  obtain ⟨x,hx⟩ := hv
  exact ⟨e ∘ x,by simpa [minor,comp_def] using hx⟩

theorem maximalMinors_relabel (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) (e : E ≃ D) :
    maximalMinors (v ∘ e.symm) (relabel_full v hv e) = (maximalMinors v hv).relabel e := by
  ext
  rfl

variable [Fintype E]

theorem toSubspace_smul_val (t : E → kˣ) (P : StrongCoefficientMatroid k E r) :
    (toSubspace (t • P)).val = (toSubspace P).val.map (labelScale t).toLinearMap := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  have he : t • StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv) =
      StrongCoefficientMatroid.mk (maximalMinors (t • v) (rescale_full v hv t))
        (maximalMinors_strong _ _) := by
    rw [StrongCoefficientMatroid.smul_mk]
    exact StrongCoefficientMatroid.mk_eq_mk.mpr
      (by rw [maximalMinors_rescale v hv]; exact PluckerCoordinates.scalarEquivalent_refl _)
  rw [he,toSubspace_mk,toSubspace_mk,coordinateSubspace_minors,coordinateSubspace_minors]
  exact rowSpace_rescale v t

theorem toSubspace_relabel_val [Fintype D] (e : E ≃ D) (P : StrongCoefficientMatroid k E r) :
    (toSubspace (P.relabel e)).val =
      (toSubspace P).val.map (LinearEquiv.funCongrLeft k k e.symm).toLinearMap := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  have he : (StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv)).relabel e =
      StrongCoefficientMatroid.mk (maximalMinors (v ∘ e.symm) (relabel_full v hv e))
        (maximalMinors_strong _ _) := by
    rw [StrongCoefficientMatroid.relabel_mk]
    exact StrongCoefficientMatroid.mk_eq_mk.mpr
      (by rw [maximalMinors_relabel v hv]; exact PluckerCoordinates.scalarEquivalent_refl _)
  rw [he,toSubspace_mk,toSubspace_mk,coordinateSubspace_minors,coordinateSubspace_minors]
  exact rowSpace_relabel v e

end Applications.Matroid.FieldPlucker
