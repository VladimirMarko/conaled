import Applications.Matroid.CocircuitVectors
import Applications.Matroid.SignedChart
import Applications.Matroid.PositiveCocircuits

/-! # Cocircuit vectors of maximal minors are precisely the minimal rows -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function PluckerCoordinates
variable {k E : Type*} [Field k] [Finite E] {r : ℕ}

theorem mem_cocircuitVectors_iff_minimal_row (v : E → Fin r → k)
    (hv : ∃ b, minor v b ≠ 0) (x : E → k) :
    x ∈ (maximalMinors v hv).cocircuitVectors ↔ MinimalVector (rowSpace v) x := by
  let := Fintype.ofFinite E
  constructor
  · intro hx
    rw [minimal_row_iff v hv]
    refine ⟨?_,(cocircuitVectors_support (maximalMinors_strong v hv).weak _).mp ⟨x,hx,rfl⟩⟩
    obtain ⟨b,hb,i,a,rfl⟩ := hx
    exact (rowSpace v).smul_mem a.val (replacement_row_mem hv hb i)
  intro hx
  obtain ⟨b,hb,i,hz⟩ := minimal_row_basis hv hx
  have he := eq_smul_replacement_row hv hb hx.1 i hz
  have hn : x (b i) ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact hx.ne_zero he
  exact ⟨b,hb,i,Units.mk0 _ hn,he⟩

end Applications.Matroid.FieldPlucker
