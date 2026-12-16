import Applications.Matroid.PositiveSupport
import Applications.Matroid.PositiveCocircuits

/-! # Strict complementarity for rows and dependencies -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {r : ℕ} (v : E → Fin r → k)

/-- The maximal row support is covered by positive cocircuits. -/
theorem mem_positiveSupport_rowSpace [Finite E] (hv : ∃ b, minor v b ≠ 0) (i : E) :
    i ∈ positiveSupport (rowSpace v) ↔
      ∃ x ∈ rowSpace v, (columnMatroid v hv).IsCocircuit (support x) ∧ 0 ≤ x ∧ 0 < x i :=
  (positive_cocircuit_iff v hv i).symm

variable [Fintype E]

theorem positiveSupport_dependencySpace :
    positiveSupport (dependencySpace v) = (positiveSupport (rowSpace v))ᶜ := by
  rw [← rowSpace_orthogonal,positiveSupport_orthogonal]

theorem row_strict_complementarity :
    ∃ x ∈ rowSpace v, ∃ y ∈ dependencySpace v, 0 ≤ x ∧ 0 ≤ y ∧ ∀ i, 0 < x i + y i := by
  rw [← rowSpace_orthogonal]
  exact strict_complementarity (rowSpace v)

theorem strict_row_iff :
    (∃ x ∈ rowSpace v, ∀ i, 0 < x i) ↔ ¬ ∃ y ∈ dependencySpace v, 0 ≤ y ∧ y ≠ 0 := by
  rw [← rowSpace_orthogonal,strict_feasibility]

variable (hv : ∃ b, minor v b ≠ 0)

/-- The maximal dependency support is covered by positive circuits. -/
theorem mem_positiveSupport_dependencySpace (i : E) :
    i ∈ positiveSupport (dependencySpace v) ↔
      ∃ x ∈ dependencySpace v, (columnMatroid v hv).IsCircuit (support x) ∧ 0 ≤ x ∧ 0 < x i := by
  change (∃ x ∈ dependencySpace v, 0 ≤ x ∧ 0 < x i) ↔ _
  rw [← positive_minimal_iff]
  simp_rw [minimalVector_iff v hv,and_assoc]

end Applications.Matroid.FieldPlucker
