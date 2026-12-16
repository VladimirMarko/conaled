import Applications.Matroid.BinaryCycles
import Examples.MatroidBinary

/-! # Circuit differences at a loop and on the four-point uniform line -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBinary
open Applications.Matroid Applications.Matroid.Coefficients Binary Set CountingTract
open scoped symmDiff

theorem pair_differences : CircuitDifferences (pair.native pair_strong.weak) :=
  (even_iff_differences _).mp ((strong_iff_even (pair.native_isBase pair_strong.weak)).mp pair_strong)

theorem loop_partition : CircuitPartition (pair.native pair_strong.weak) {2} := by
  have hx := indicator_mem pair_loop.isCircuit
  have h := (even_iff_partitions _).mp (even_of_differences pair_differences) _ hx
  rwa [support_indicator] at h

theorem empty_difference : CircuitPartition (pair.native pair_strong.weak) ∅ := by
  simpa using pair_differences.partition pair_loop.isCircuit pair_loop.isCircuit

theorem parallel_circuit : (pair.native pair_strong.weak).IsCircuit {0,1} := by
  rw [_root_.Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rw [← _root_.Matroid.not_indep_iff (by rw [pair.native_ground]; simp),pair.native_indep]
    rintro ⟨B,hb,hs⟩
    have h := ncard_le_ncard hs
    rw [ncard_pair (by decide : (0 : Fin 3) ≠ 1),hb.ncard] at h
    contradiction
  intro i hi
  apply _root_.Matroid.IsBase.indep
  rw [PluckerCoordinates.native_isBase,pair,PluckerCoordinates.rankOne_isBase]
  rcases hi with rfl | hi
  · exact ⟨1,by simp,by ext j; fin_cases j <;> simp⟩
  have : i = 1 := hi
  subst i
  exact ⟨0,by simp,by ext j; fin_cases j <;> simp⟩

/-- A difference can require several circuits. The whole ground
contains the loop as a proper circuit. -/
theorem multiple_circuits :
    CircuitPartition (pair.native pair_strong.weak) univ ∧
      ¬ (pair.native pair_strong.weak).IsCircuit univ := by
  have he : ({0,1} : Set (Fin 3)) ∆ {2} = univ := by
    ext i
    fin_cases i <;> simp [mem_symmDiff]
  refine ⟨he ▸ pair_differences.partition parallel_circuit pair_loop.isCircuit,fun hc ↦ ?_⟩
  have h := hc.eq_of_superset_isCircuit pair_loop.isCircuit (subset_univ _)
  have hz : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ mem_univ 0
  simp at hz

local instance : Fact (2 ≤ 3) := ⟨by decide⟩

private theorem two_indep {S : Set (Labels 1)} (hs : S.ncard = 2) :
    (four.native four_weak).Indep S := by
  obtain ⟨a,b,hne,rfl⟩ := ncard_eq_two.mp hs
  apply _root_.Matroid.IsBase.indep
  rw [PluckerCoordinates.native_isBase]
  refine ⟨![a,b],?_,four_full _ ?_⟩
  · ext i
    simp [eq_comm,or_comm]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hne,Ne.symm hne]

private theorem three_circuit {S : Set (Labels 1)} (hs : S.ncard = 3) :
    (four.native four_weak).IsCircuit S := by
  rw [_root_.Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rw [← _root_.Matroid.not_indep_iff (by rw [four.native_ground]; exact subset_univ S)]
    rw [four.native_indep]
    rintro ⟨B,hb,ht⟩
    have := ncard_le_ncard ht
    rw [hs,hb.ncard] at this
    contradiction
  intro i hi
  apply two_indep
  rw [ncard_sdiff_singleton_of_mem hi,hs]

theorem independent_difference :
    let M := four.native four_weak
    ∃ C D, M.IsCircuit C ∧ M.IsCircuit D ∧ (C ∆ D).ncard = 2 ∧ M.Indep (C ∆ D) := by
  let a : Labels 1 := Sum.inl 0
  let b : Labels 1 := Sum.inl 1
  let c : Labels 1 := Sum.inl 2
  let d : Labels 1 := Sum.inr 0
  have he : ({a,b,c} : Set (Labels 1)) ∆ {a,b,d} = {c,d} := by
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [mem_symmDiff,a,b,c,d]
  refine ⟨{a,b,c},{a,b,d},three_circuit (ncard_eq_three.mpr ⟨a,b,c,by decide,by decide,
    by decide,rfl⟩),three_circuit (ncard_eq_three.mpr ⟨a,b,d,by decide,by decide,by decide,rfl⟩),?_⟩
  rw [he]
  exact ⟨ncard_pair (by decide),two_indep (ncard_pair (by decide))⟩

theorem four_fails_differences : ¬ CircuitDifferences (four.native four_weak) := by
  obtain ⟨C,D,hc,hd,hn,hi⟩ := independent_difference
  intro h
  have hne : C ≠ D := fun he ↦ by simp [he] at hn
  obtain ⟨K,hk,hs⟩ := h hc hd hne
  exact hk.not_indep (hi.subset hs)

end Examples.MatroidBinary
