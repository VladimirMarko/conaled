import Applications.Matroid.FieldDuality
import Applications.Matroid.RowSupport

/-! # The native support of the field dual -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- Present a projective field system by any basis of its row subspace. -/
theorem exists_maximalMinors (P : StrongCoefficientMatroid k E r) :
    ∃ (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0),
      P = StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv) := by
  let W := toSubspace P
  let b := Module.finBasisOfFinrankEq k W.val W.property
  exact ⟨_,subspace_basis_minor W.val b,(ofSubspace_toSubspace P).symm.trans
    (ofSubspace_eq_basis W b)⟩

theorem native_isCocircuit_iff (P : StrongCoefficientMatroid k E r) (C : Set E) :
    P.native.IsCocircuit C ↔
      Minimal (fun S ↦ ∃ x ∈ (toSubspace P).val, x ≠ 0 ∧ support x = S) C := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  rw [toSubspace_mk,coordinateSubspace_minors]
  exact column_isCocircuit v hv C

theorem native_isCircuit_iff (P : StrongCoefficientMatroid k E r) (C : Set E) :
    P.native.IsCircuit C ↔
      Minimal (fun S ↦ ∃ x ∈ (toSubspace (dual P)).val, x ≠ 0 ∧ support x = S) C := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  rw [dual_minors]
  exact column_isCircuit v hv C

/-- Forgetting the field data commutes with duality on the fixed labels. -/
theorem native_dual (P : StrongCoefficientMatroid k E r) :
    (dual P).native = P.native✶ := by
  apply _root_.Matroid.dual_inj.mp
  rw [_root_.Matroid.dual_dual]
  apply _root_.Matroid.ext_isCircuit (by simp)
  intro C _
  rw [← _root_.Matroid.isCocircuit_def,native_isCocircuit_iff,native_isCircuit_iff]

end Applications.Matroid.FieldPlucker
