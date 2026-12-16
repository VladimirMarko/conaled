import Applications.Matroid.RowSupport
import Applications.Matroid.PositiveCircuits

/-! # A positive circuit or a positive cocircuit at each label -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function
variable {k E : Type*} [Field k] {r : ℕ} (v : E → Fin r → k) (hv : ∃ b, minor v b ≠ 0)

theorem minimal_row_iff [Finite E] (x : E → k) :
    MinimalVector (rowSpace v) x ↔ x ∈ rowSpace v ∧ (columnMatroid v hv).IsCocircuit (support x) := by
  rw [MinimalVector,column_isCocircuit]

variable [LinearOrder k] [IsStrictOrderedRing k]

theorem positive_cocircuit_iff [Finite E] (e : E) :
    (∃ y ∈ rowSpace v, (columnMatroid v hv).IsCocircuit (support y) ∧ 0 ≤ y ∧ 0 < y e) ↔
      ∃ y ∈ rowSpace v, 0 ≤ y ∧ 0 < y e := by
  rw [← positive_minimal_iff]
  simp_rw [minimal_row_iff v hv,and_assoc]

/-- At a fixed label the two positive alternatives are exhaustive
and mutually exclusive. The inequalities are on the actual vectors. -/
theorem circuit_cocircuit_alternative [Fintype E] (e : E) :
    (∃ x ∈ dependencySpace v, (columnMatroid v hv).IsCircuit (support x) ∧ 0 ≤ x ∧ 0 < x e) ↔
      ¬ ∃ y ∈ rowSpace v, (columnMatroid v hv).IsCocircuit (support y) ∧ 0 ≤ y ∧ 0 < y e := by
  rw [positive_circuit_iff,positive_cocircuit_iff v hv]

end Applications.Matroid.FieldPlucker
