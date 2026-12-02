import Applications.Matroid.FieldRepresentation
import Mathlib.RingTheory.Grassmannian
/-! # Row spaces, dependencies and native Grassmannians

The native Grassmannian fixes quotient rank. Rank-r subspaces therefore give
quotient rank |E| − r, whereas dependencies of spanning columns give quotient
rank r. The direct subspace equivalence retains the bound r ≤ |E|.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}
/-- Keep the subspace and record its complementary quotient dimension. -/
noncomputable def toGrassmannian (W : RankSubspace k E r) :
    Module.Grassmannian k (E → k) (Fintype.card E - r) where
  toSubmodule := W.val
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    have h := Submodule.finrank_quotient_add_finrank W.val
    rw [W.property] at h
    simp only [Module.finrank_pi] at h
    simpa using (show Module.finrank k ((E → k) ⧸ W.val) = Fintype.card E - r by omega)
/-- Recover subspace rank from quotient rank using the explicit dimension bound. -/
noncomputable def ofGrassmannian (hr : r ≤ Fintype.card E)
    (N : Module.Grassmannian k (E → k) (Fintype.card E - r)) : RankSubspace k E r :=
  ⟨N.toSubmodule, by
    have h := N.rankAtStalk_eq (⟨⊥, inferInstance⟩ : PrimeSpectrum k)
    have hq : Module.finrank k ((E → k) ⧸ N.toSubmodule) = Fintype.card E - r := by
      simpa using h
    have hd := Submodule.finrank_quotient_add_finrank N.toSubmodule
    simp only [Module.finrank_pi] at hd
    omega⟩
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- Native Grassmannians use quotient rank; the inverse needs the rank bound. -/
noncomputable def grassmannianEquiv (hr : r ≤ Fintype.card E) :
    RankSubspace k E r ≃ Module.Grassmannian k (E → k) (Fintype.card E - r) where
  toFun := toGrassmannian
  invFun := ofGrassmannian hr
  left_inv _ := Subtype.ext rfl
  right_inv _ := Module.Grassmannian.ext rfl

/-- Linear combinations of the labelled columns, indexed by their coefficients. -/
def columnMap (v : E → Fin r → k) : (E → k) →ₗ[k] (Fin r → k) :=
  Matrix.mulVecLin (Matrix.of fun i e => v e i)

/-- Dependencies between the labelled columns. -/
def dependencySpace (v : E → Fin r → k) : Submodule k (E → k) :=
  (columnMap v).ker

@[simp] theorem mem_dependencySpace (v : E → Fin r → k) (x : E → k) :
    x ∈ dependencySpace v ↔ ∀ i, ∑ e, v e i * x e = 0 := by
  change columnMap v x = 0 ↔ _
  exact funext_iff

/-- A column dependency annihilates every row-space vector under the coordinate pairing. -/
theorem mem_dependencySpace_iff_rowSpace (v : E → Fin r → k) (x : E → k) :
    x ∈ dependencySpace v ↔ ∀ w ∈ rowSpace v, dotProduct w x = 0 := by
  rw [mem_dependencySpace]
  constructor
  · intro h w hw
    have hs : rowSpace v ≤ ((dotProductBilin k k).flip x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    exact hs hw
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)

theorem columnMap_surjective (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    Function.Surjective (columnMap v) :=
  (row_independent v hv).mulVec_surjective

/-- The dependency quotient is the column target when a maximal minor is nonzero. -/
noncomputable def dependencyQuotientEquiv (v : E → Fin r → k)
    (hv : ∃ x, minor v x ≠ 0) : ((E → k) ⧸ dependencySpace v) ≃ₗ[k] (Fin r → k) :=
  (columnMap v).quotKerEquivOfSurjective (columnMap_surjective v hv)

 theorem dependencySpace_finrank (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    Module.finrank k (dependencySpace v) = Fintype.card E - r := by
  have hq := (dependencyQuotientEquiv v hv).finrank_eq
  have hd := Submodule.finrank_quotient_add_finrank (dependencySpace v)
  simp only [Module.finrank_pi, Fintype.card_fin] at hq hd
  omega
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

@[simp] theorem toGrassmannian_submodule (W : RankSubspace k E r) :
    (toGrassmannian W).toSubmodule = W.val := rfl

@[simp] theorem ofGrassmannian_submodule (hr : r ≤ Fintype.card E)
    (N : Module.Grassmannian k (E → k) (Fintype.card E - r)) :
    (ofGrassmannian hr N).val = N.toSubmodule := rfl

/-- Strong projective field coordinates with the native quotient-rank convention. -/
noncomputable def coefficientGrassmannianEquiv (hr : r ≤ Fintype.card E) :
    StrongCoefficientMatroid k E r ≃
      Module.Grassmannian k (E → k) (Fintype.card E - r) :=
  subspaceEquiv.trans (grassmannianEquiv hr)

@[simp] theorem coefficientGrassmannianEquiv_minors (hr : r ≤ Fintype.card E)
    (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    (coefficientGrassmannianEquiv hr
      (StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv))).toSubmodule =
      rowSpace v := by
  change (toSubspace _).val = _
  rw [toSubspace_mk, coordinateSubspace_minors]
  rfl

/-- Equal row spaces have exactly the same column dependencies. -/
theorem dependencySpace_eq_of_rowSpace_eq {s : ℕ} (v : E → Fin r → k)
    (w : E → Fin s → k) (h : rowSpace v = rowSpace w) :
    dependencySpace v = dependencySpace w := by
  ext x
  simp only [mem_dependencySpace_iff_rowSpace, h]

/-- Unlike the row-space bridge, the dependency quotient has rank r itself. -/
noncomputable def dependencyGrassmannian (v : E → Fin r → k)
    (hv : ∃ x, minor v x ≠ 0) : Module.Grassmannian k (E → k) r where
  toSubmodule := dependencySpace v
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    have h := (dependencyQuotientEquiv v hv).finrank_eq
    simpa using h

@[simp] theorem dependencyGrassmannian_submodule (v : E → Fin r → k)
    (hv : ∃ x, minor v x ≠ 0) :
    (dependencyGrassmannian v hv).toSubmodule = dependencySpace v := rfl
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

@[simp] theorem coefficientGrassmannianEquiv_apply (hr : r ≤ Fintype.card E)
    (P : StrongCoefficientMatroid k E r) :
    coefficientGrassmannianEquiv hr P = toGrassmannian (subspaceEquiv P) := rfl

@[simp] theorem coefficientGrassmannianEquiv_symm_apply (hr : r ≤ Fintype.card E)
    (N : Module.Grassmannian k (E → k) (Fintype.card E - r)) :
    (coefficientGrassmannianEquiv hr).symm N = subspaceEquiv.symm (ofGrassmannian hr N) := rfl
end Applications.Matroid.FieldPlucker
