import Applications.Matroid.FieldOfDefinition
import Applications.Matroid.FieldTransport

/-! # Field of definition for a subspace up to diagonal coordinate scaling -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.RescalingClasses
open Coefficients ExchangeNormalization FieldPlucker
variable {E k K : Type*} [Fintype E] {M : _root_.Matroid E} {r : ℕ}
  [Field k] [Field K] (L : BasisListing M r)

/-- The descended subspace is extended by taking the span over the
larger field. The final diagonal automorphism acts on the fixed labels. -/
theorem subspace_descent_iff (f : k →+* K) (W : RankSubspace K E r)
    (hw : (ofSubspace W).native = M) :
    fieldOfDefinition L (ofRep (ofSubspace W) hw) ≤ f.fieldRange ↔
      ∃ (V : RankSubspace k E r) (t : E → Kˣ),
        (scalarExtend f V).val.map (labelScale t).toLinearMap = W.val := by
  rw [← field_descent_iff]
  constructor
  · rintro ⟨a,ha⟩
    induction a using Quotient.inductionOn with
    | _ P =>
      change map _ (ofRep P.val P.property) = _ at ha
      rw [map_ofRep] at ha
      obtain ⟨t,ht⟩ := eq_iff.mp ha.symm
      refine ⟨toSubspace P.val,t,?_⟩
      rw [← toSubspace_map,← toSubspace_smul_val,ht,toSubspace_ofSubspace]
  rintro ⟨V,t,ht⟩
  have he : t • StrongCoefficientMatroid.map (Hom.ofRingHom f) (ofSubspace V) =
      ofSubspace W := by
    apply subspaceEquiv.injective
    apply Subtype.ext
    change (toSubspace _).val = (toSubspace _).val
    rw [toSubspace_smul_val,toSubspace_map,toSubspace_ofSubspace,toSubspace_ofSubspace]
    exact ht
  have hv : (ofSubspace V).native = M := by
    rw [← hw,← he,StrongCoefficientMatroid.native_smul,StrongCoefficientMatroid.native_map]
  refine ⟨ofRep (ofSubspace V) hv,?_⟩
  rw [map_ofRep]
  exact (eq_iff.mpr ⟨t,he⟩).symm

end Applications.Matroid.RescalingClasses
