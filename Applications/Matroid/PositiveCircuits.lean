import Applications.Matroid.PositiveAlternative
import Applications.Matroid.SignedCircuits

/-! # Minimal certificates for the positive coordinate alternative -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {r : ℕ}

/-- Keep the specified positive coordinate while reducing support. -/
theorem positive_minimal_iff [Finite E] (W : Submodule k (E → k)) (e : E) :
    (∃ x, MinimalVector W x ∧ 0 ≤ x ∧ 0 < x e) ↔ ∃ x ∈ W, 0 ≤ x ∧ 0 < x e := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx.1,h⟩
  rintro ⟨x,hx,hn,he⟩
  obtain ⟨z,hz,hc,he'⟩ := exists_conformal_at hx (toFinite _) (mem_support.mpr he.ne')
  have hp (i : E) (hi : i ∈ support z) : 0 < z i :=
    ((div_pos_iff.mp (hc i hi)).resolve_right fun h ↦ (hn i).not_gt h.2).1
  refine ⟨z,hz,?_,hp _ he'⟩
  intro i
  by_cases h : z i = 0
  · exact h.ge
  exact (hp i h).le

variable [Fintype E]

theorem minimal_alternative (W : Submodule k (E → k)) (e : E) :
    (∃ x, MinimalVector W x ∧ 0 ≤ x ∧ 0 < x e) ↔
      ¬ ∃ y, MinimalVector (W.orthogonalBilin (dotProductBilin k k)) y ∧ 0 ≤ y ∧ 0 < y e := by
  rw [positive_minimal_iff,positive_minimal_iff,positive_alternative]

variable (v : E → Fin r → k)

omit [LinearOrder k] [IsStrictOrderedRing k] in
theorem rowSpace_orthogonal :
    (rowSpace v).orthogonalBilin (dotProductBilin k k) = dependencySpace v := by
  ext x
  exact (mem_dependencySpace_iff_rowSpace v x).symm

/-- A nonnegative circuit through e exists precisely when no nonnegative
row-space vector is positive at e. -/
theorem positive_circuit_iff (hv : ∃ b, minor v b ≠ 0) (e : E) :
    (∃ x ∈ dependencySpace v, (columnMatroid v hv).IsCircuit (support x) ∧ 0 ≤ x ∧ 0 < x e) ↔
      ¬ ∃ y ∈ rowSpace v, 0 ≤ y ∧ 0 < y e := by
  have h := iff_not_comm.mp (positive_alternative (rowSpace v) e)
  rw [rowSpace_orthogonal,← positive_minimal_iff] at h
  simp_rw [minimalVector_iff v hv,and_assoc] at h
  exact h

end Applications.Matroid.FieldPlucker
