import Applications.Matroid.PositiveCircuits

/-! # Annihilator duality on projective field coordinates -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r s : ℕ}

namespace RankSubspace

/-- The dot-product annihilator. No choice of order on E is required. -/
def dual (W : RankSubspace k E r) : RankSubspace k E (Fintype.card E - r) :=
  ⟨W.val.orthogonalBilin (dotProductBilin k k),by
    let b := Module.finBasisOfFinrankEq k W.val W.property
    have h := dependencySpace_finrank _ (subspace_basis_minor W.val b)
    rwa [← rowSpace_orthogonal,rowSpace_subspaceBasis] at h⟩

theorem dual_rowSubspace (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    (rowSubspace v hv).dual.val = dependencySpace v :=
  rowSpace_orthogonal v

/-- The pairing is symmetric and nondegenerate, even when some
nonzero vectors pair to zero with themselves. -/
theorem dual_dual_val (W : RankSubspace k E r) : W.dual.dual.val = W.val := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx y hy
    change dotProduct y x = 0
    rw [dotProduct_comm]
    exact hy x hx
  rw [W.dual.dual.property,W.property,Nat.sub_sub_self W.rank_le_card]

end RankSubspace

/-- Duality transported along the row-subspace correspondence. -/
def dual (P : StrongCoefficientMatroid k E r) : StrongCoefficientMatroid k E (Fintype.card E - r) :=
  ofSubspace (toSubspace P).dual

theorem toSubspace_dual (P : StrongCoefficientMatroid k E r) :
    toSubspace (dual P) = (toSubspace P).dual :=
  toSubspace_ofSubspace _

theorem dual_minors (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    (toSubspace (dual (StrongCoefficientMatroid.mk (maximalMinors v hv)
      (maximalMinors_strong v hv)))).val = dependencySpace v := by
  rw [toSubspace_dual,toSubspace_mk,coordinateSubspace_minors,RankSubspace.dual_rowSubspace]

theorem toSubspace_castRank_val (h : r = s) (P : StrongCoefficientMatroid k E r) :
    (toSubspace (StrongCoefficientMatroid.castRank h P)).val = (toSubspace P).val := by
  subst s
  rfl

theorem dual_dual (P : StrongCoefficientMatroid k E r) :
    StrongCoefficientMatroid.castRank (Nat.sub_sub_self (toSubspace P).rank_le_card)
      (dual (dual P)) = P := by
  apply (subspaceEquiv (k := k) (E := E) (r := r)).injective
  apply Subtype.ext
  change (toSubspace _).val = (toSubspace P).val
  rw [toSubspace_castRank_val,toSubspace_dual,toSubspace_dual,RankSubspace.dual_dual_val]

end Applications.Matroid.FieldPlucker
