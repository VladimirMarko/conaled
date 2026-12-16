import Applications.Matroid.BinaryDimension
import Applications.Matroid.DependencySupport

/-! # The circuit span is the dependency space of binary columns -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open FieldPlucker Function
variable {E : Type*} [Fintype E] {r : ℕ}
  (v : E → Fin r → ZMod 2) (hv : ∃ x, minor v x ≠ 0)

theorem circuit_dependency {C : Set E} (hc : (columnMatroid v hv).IsCircuit C) :
    C.indicator 1 ∈ dependencySpace v := by
  obtain ⟨x,hx,_,rfl⟩ := ((column_isCircuit v hv C).mp hc).prop
  have he : (support x).indicator 1 = x := by
    funext e
    rcases eq_zero_or_one (x e) with h | h <;> simp [mem_support,h]
  rwa [he]

theorem circuitSpan_eq_kernel :
    circuitSpan (columnMatroid v hv) = dependencySpace v := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨C,hc,rfl⟩
    exact circuit_dependency v hv hc
  · have h := finrank_native (StrongCoefficientMatroid.mk
      (maximalMinors v hv) (maximalMinors_strong v hv))
    rw [dependencySpace_finrank v hv,← Nat.card_eq_fintype_card]
    exact h.ge

theorem mem_circuitSpan_iff_rowSpace (x : E → ZMod 2) :
    x ∈ circuitSpan (columnMatroid v hv) ↔ ∀ w ∈ rowSpace v, dotProduct w x = 0 := by
  rw [circuitSpan_eq_kernel,mem_dependencySpace_iff_rowSpace]

end Applications.Matroid.Binary
