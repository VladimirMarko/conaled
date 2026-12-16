import Applications.Matroid.MinimalVectors
import Applications.Matroid.BinaryKernel

/-! # Circuit decompositions of dependencies -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Function FieldPlucker
variable {E : Type*} {r : ℕ}

namespace FieldPlucker
variable {k : Type*} [Field k] [Fintype E] (v : E → Fin r → k) (hv : ∃ b, minor v b ≠ 0)

theorem minimalVector_iff (x : E → k) :
    MinimalVector (dependencySpace v) x ↔
      x ∈ dependencySpace v ∧ (columnMatroid v hv).IsCircuit (support x) := by
  rw [MinimalVector,column_isCircuit]

theorem dependency_decomposition {x : E → k} (hx : x ∈ dependencySpace v) :
    ∃ l : List (E → k), l.sum = x ∧ l.length ≤ (support x).ncard ∧
      ∀ y ∈ l, y ∈ dependencySpace v ∧ (columnMatroid v hv).IsCircuit (support y) ∧
        support y ⊆ support x := by
  obtain ⟨l,he,hn,h⟩ := minimal_decomposition hx (toFinite _)
  refine ⟨l,he,hn,fun y hy ↦ ?_⟩
  obtain ⟨hm,hs⟩ := h y hy
  exact ⟨hm.1,((minimalVector_iff v hv y).mp hm).2,hs⟩

theorem span_circuit_dependencies :
    Submodule.span k {x | x ∈ dependencySpace v ∧ (columnMatroid v hv).IsCircuit (support x)} =
      dependencySpace v := by
  simp_rw [← minimalVector_iff v hv]
  exact span_minimal_vectors _

end FieldPlucker

namespace Binary

/-- Over the two-element field subtraction clears every coordinate
of a summand supported inside the original support. -/
theorem support_sub_eq {x y : E → ZMod 2} (hs : support y ⊆ support x) :
    support (x - y) = support x \ support y := by
  ext e
  have h : y e ≠ 0 → x e ≠ 0 := fun hy ↦ hs hy
  rcases eq_zero_or_one (x e) with hx | hx <;>
    rcases eq_zero_or_one (y e) with hy | hy <;> simp_all [mem_support]

theorem disjoint_decomposition {W : Submodule (ZMod 2) (E → ZMod 2)}
    {x : E → ZMod 2} (hx : x ∈ W) (hf : (support x).Finite) :
    ∃ l : List (Set E), l.Pairwise Disjoint ∧ support x = ⋃ C ∈ l, C ∧
      ∀ C ∈ l, ∃ y, MinimalVector W y ∧ support y = C := by
  apply minimal_induction hx hf
  · exact ⟨[],by simp⟩
  rintro u _ _ y hy hs _ ⟨l,hp,he,hm⟩
  rw [support_sub_eq hs] at he
  refine ⟨support y :: l,List.pairwise_cons.mpr ⟨?_,hp⟩,?_,?_⟩
  · intro C hc
    have ht : C ⊆ support u \ support y := by
      rw [he]
      exact fun _ hi ↦ mem_iUnion₂.mpr ⟨C,hc,hi⟩
    exact disjoint_left.mpr fun _ h h' ↦ (ht h').2 h
  · simp only [List.mem_cons,iUnion_iUnion_eq_or_left]
    rw [← he,union_sdiff_cancel hs]
  · intro C hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨y,hy,rfl⟩
    exact hm C h

theorem disjoint_circuits [Fintype E] (v : E → Fin r → ZMod 2) (hv : ∃ b, minor v b ≠ 0)
    {x : E → ZMod 2} (hx : x ∈ dependencySpace v) :
    ∃ l : List (Set E), l.Pairwise Disjoint ∧ support x = ⋃ C ∈ l, C ∧
      ∀ C ∈ l, (columnMatroid v hv).IsCircuit C := by
  obtain ⟨l,hp,he,h⟩ := disjoint_decomposition hx (toFinite _)
  refine ⟨l,hp,he,fun C hc ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := h C hc
  exact ((minimalVector_iff v hv y).mp hy).2

end Binary
end Applications.Matroid
