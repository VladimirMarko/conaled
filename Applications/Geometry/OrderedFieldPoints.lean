import Applications.Geometry.OrderedAffinePoints
import Applications.Matroid.FieldGrassmannian

/-! # Field points and row spaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory
universe u
namespace Applications.Matroid.PluckerBand
open Coefficients FieldPlucker
variable {E k K : Type u} [Field k] [Field K] {r : ℕ} [Fintype E]

def fieldPointEquiv : (BandScheme.affine k ⟶ geometry E r) ≃ RankSubspace k E r :=
  idyllPointEquiv.trans subspaceEquiv

theorem fieldPointEquiv_naturality (f : Hom k K) (g : BandScheme.affine k ⟶ geometry E r) :
    fieldPointEquiv (BandScheme.specMap f ≫ g) = scalarExtend f.toRingHom (fieldPointEquiv g) := by
  rw [fieldPointEquiv,Equiv.trans_apply,idyllPointEquiv_naturality]
  exact toSubspace_map_hom _ _

/-- The subspace convention has complementary quotient rank. -/
def grassmannianPointEquiv (hr : r ≤ Fintype.card E) :
    (BandScheme.affine k ⟶ geometry E r) ≃ Module.Grassmannian k (E → k) (Fintype.card E - r) :=
  fieldPointEquiv.trans (grassmannianEquiv hr)

section Minors
variable (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0)

omit [Fintype E] in
def minorTuple : Primitive k E r :=
  let p := strongEquiv.symm ⟨maximalMinors v hv,maximalMinors_strong v hv⟩
  ⟨p.val,(primitive_iff_nonzero _).mpr p.property⟩

omit [Fintype E] in
theorem minorTuple_apply (x : Fin r → E) : (minorTuple v hv).val.val x = minor v x := rfl

theorem fieldPointEquiv_minors :
    fieldPointEquiv (affinePointEquiv k E r (minorTuple v hv).toClass) = rowSubspace v hv := by
  rw [fieldPointEquiv,Equiv.trans_apply,idyllPointEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact coordinateSubspace_minors v hv

theorem fieldPointEquiv_normalize {j : Fin r → E} (h : minor v j ≠ 0) :
    let q := (minorTuple v hv).val.normalize j (isUnit_iff_ne_zero.mpr h)
    fieldPointEquiv (realize q) = rowSubspace v hv ∧
      ∀ i, q.val.val i = minor v i / minor v j := by
  intro q
  constructor
  · exact (congrArg fieldPointEquiv (affinePointEquiv_normalize (minorTuple v hv)
      (j := j) (isUnit_iff_ne_zero.mpr h)).symm).trans (fieldPointEquiv_minors v hv)
  intro i
  apply (eq_div_iff h).mpr
  let u := (isUnit_iff_ne_zero.mpr h).unit
  change ((↑u⁻¹ : k) * minor v i) * u.val = _
  rw [mul_comm _ (minor v i),mul_assoc,Units.inv_mul,mul_one]

theorem grassmannianPointEquiv_minors (hr : r ≤ Fintype.card E) :
    (grassmannianPointEquiv hr (affinePointEquiv k E r (minorTuple v hv).toClass)).toSubmodule =
      rowSpace v := by
  rw [grassmannianPointEquiv,Equiv.trans_apply,fieldPointEquiv_minors]
  rfl
end Minors

end Applications.Matroid.PluckerBand
