import Applications.Matroid.Gram
import Applications.Matroid.DualSupport

/-! # Bicycles and parity of the number of bases -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open FieldPlucker Set
variable {E : Type*} {M : _root_.Matroid E}

/-- Vectors that are both cycles and cocycles. -/
def bicycleSpace (M : _root_.Matroid E) := circuitSpan M ⊓ circuitSpan M✶

section Presentation
variable [Fintype E] {r : ℕ}

theorem circuitSpan_native (P : StrongCoefficientMatroid (ZMod 2) E r) :
    circuitSpan P.native = (toSubspace P).dual.val := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  rw [toSubspace_mk,coordinateSubspace_minors,RankSubspace.dual_rowSubspace]
  exact circuitSpan_eq_kernel v hv

theorem circuitSpan_native_dual (P : StrongCoefficientMatroid (ZMod 2) E r) :
    circuitSpan P.native✶ = (toSubspace P).val := by
  rw [← native_dual,circuitSpan_native,toSubspace_dual,RankSubspace.dual_dual_val]

theorem circuitSpan_dual (hg : M.E = univ) (h : EvenIntersections M) :
    circuitSpan M✶ = (circuitSpan M).orthogonalBilin (dotProductBilin (ZMod 2) (ZMod 2)) := by
  obtain ⟨P,he⟩ := (exists_strong_iff M hg).mpr h
  rw [← he]
  rw [circuitSpan_native_dual,circuitSpan_native]
  exact (toSubspace P).dual_dual_val.symm

end Presentation

variable [Finite E]

theorem bicycleSpace_eq_bot_iff_odd (hg : M.E = univ) (h : EvenIntersections M) :
    bicycleSpace M = ⊥ ↔ Odd (Nat.card {B // M.IsBase B}) := by
  let := Fintype.ofFinite E
  obtain ⟨P,he⟩ := (exists_strong_iff M hg).mpr h
  rw [← he]
  unfold bicycleSpace
  rw [← disjoint_iff,disjoint_comm,circuitSpan_native_dual]
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  rw [toSubspace_mk,coordinateSubspace_minors]
  change Disjoint (rowSpace v) (circuitSpan (columnMatroid v hv)) ↔ _
  rw [circuitSpan_eq_kernel,← det_rowGram_ne_zero_iff v hv,det_rowGram_eq_card v hv,
    ne_eq,ZMod.natCast_eq_zero_iff_even,Nat.not_even_iff_odd]
  rfl

theorem isCompl_of_bicycleSpace_eq_bot (hg : M.E = univ) (h : EvenIntersections M)
    (hb : bicycleSpace M = ⊥) : IsCompl (circuitSpan M) (circuitSpan M✶) := by
  let := Fintype.ofFinite E
  have hd : Disjoint (circuitSpan M) (circuitSpan M✶) := disjoint_iff.mpr hb
  refine ⟨hd,codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩
  obtain ⟨P,he⟩ := (exists_strong_iff M hg).mpr h
  rw [← he]
  rw [circuitSpan_native,circuitSpan_native_dual,Module.finrank_pi,
    (toSubspace P).dual.property,(toSubspace P).property,
    Nat.sub_add_cancel (toSubspace P).rank_le_card]

/-- Unique decomposition includes both existence and uniqueness of the
ordered pair of summands, with addition taken in the ambient space. -/
theorem bicycleSpace_eq_bot_iff_unique (hg : M.E = univ) (h : EvenIntersections M) :
    bicycleSpace M = ⊥ ↔ ∀ x : E → ZMod 2,
      ∃! p : circuitSpan M × circuitSpan M✶, (p.1 : E → ZMod 2) + p.2 = x := by
  constructor
  · intro hb
    exact Submodule.existsUnique_add_of_isCompl_prod
      (isCompl_of_bicycleSpace_eq_bot hg h hb)
  intro hu
  rw [bicycleSpace,← disjoint_iff,Submodule.disjoint_def]
  intro x hx hy
  have he : ((⟨x,hx⟩,0) : circuitSpan M × circuitSpan M✶) = (0,⟨x,hy⟩) :=
    (hu x).unique (by simp) (by simp)
  exact congrArg (fun p : circuitSpan M × circuitSpan M✶ ↦ p.1.val) he

end Applications.Matroid.Binary
