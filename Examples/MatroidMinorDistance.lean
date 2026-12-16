import Applications.Matroid.MinorDistance
import Examples.MatroidBinaryDistance

/-! # The two contributions to distance from an odd basis count -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidMinorDistance
open Applications.Matroid Binary FieldPlucker MatroidBicycleDimension MatroidFieldDuality Set Module
open scoped Matroid symmDiff
local notation "F" => ZMod 2

theorem line_rank : line.native.eRank.toNat = 1 := by
  rw [← finrank_circuitSpan_dual (native_even line),circuitSpan_native_dual]
  exact (toSubspace line).property

/-- Requiring both parallel labels costs one removal. The contraction has no bicycles. -/
theorem pure_nullity :
    (univ : Set Bool).ncard - (line.native.eRk univ).toNat = 1 ∧
    bicycleSpace (line.native ／ univ) = ⊥ ∧
    IsLeast {n | ∃ T, ((univ : Set Bool) ∆ T).ncard = n ∧ Odd (containingCount line.native T)} 1 := by
  have hr : (univ : Set Bool).ncard - (line.native.eRk univ).toNat = 1 := by
    rw [_root_.Matroid.eRk_eq_eRank (subset_univ _),line_rank,ncard_univ]
    simp
  have hb : bicycleSpace (line.native ／ univ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact funext fun i ↦ vanish_off_ground hx.1 (by simp)
  refine ⟨hr,hb,?_⟩
  have hd := least_containing_distance_contract line.native_ground (native_even line) univ
  rwa [hr,hb,finrank_bot,add_zero] at hd

theorem pure_rank_loss :
    line.native.eRank.toNat - (line.native ＼ univ).eRank.toNat = 1 ∧
    bicycleSpace (line.native ＼ univ) = ⊥ := by
  constructor
  · rw [line_rank,_root_.Matroid.delete_eq_restrict,_root_.Matroid.eRank_restrict,
      sdiff_univ,_root_.Matroid.eRk_empty]
    simp
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact funext fun i ↦ vanish_off_ground hx.1 (by simp)

theorem pure_bicycle :
    line.native.eRank.toNat - (line.native ＼ ∅).eRank.toNat = 0 ∧
    finrank F (bicycleSpace (line.native ＼ ∅)) = 1 := by
  rw [_root_.Matroid.delete_empty,MatroidBicycle.line_bicycle.1,rowSpace_finrank copies spanning]
  simp

theorem surviving_rank : (parallelPairs.native ＼ {0,1}).eRank.toNat = 1 := by
  have h := native_even parallelPairs
  have hs : ({0,1} : Set (Fin 4)) ⊆ parallelPairs.native.E := by simp
  rw [← finrank_circuitSpan_dual (h.delete hs),_root_.Matroid.dual_delete,
    circuitSpan_contract h.dual hs,circuitSpan_native_dual,parallelPairs,toSubspace_mk,
    coordinateSubspace_minors]
  let p : Fin 4 → F := ![0,0,1,1]
  let L := eraseCoordinates F ({0,1} : Set (Fin 4))
  change finrank F ((rowSpace pairs).map L) = 1
  have he : (rowSpace pairs).map L = Submodule.span F {p} := by
    rw [rowSpace,Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      fin_cases i
      · have hz : L (fun e ↦ pairs e 0) = 0 := by
          ext j; fin_cases j <;> simp [L,eraseCoordinates,pairs]
        exact hz.symm ▸ Submodule.zero_mem _
      have hp : L (fun e ↦ pairs e 1) = p := by
        ext j; fin_cases j <;> simp [L,eraseCoordinates,pairs,p]
      exact hp.symm ▸ Submodule.subset_span (mem_singleton p)
    rw [Submodule.span_singleton_le_iff_mem]
    apply Submodule.subset_span
    refine ⟨_,⟨1,rfl⟩,?_⟩
    ext j; fin_cases j <;> simp [L,eraseCoordinates,pairs,p]
  rw [he,finrank_span_singleton]
  exact fun hz ↦ one_ne_zero (congrFun hz 2)

/-- One rank lost to deletion and one bicycle in the remaining parallel pair. -/
theorem mixed :
    parallelPairs.native.eRank.toNat - (parallelPairs.native ＼ {0,1}).eRank.toNat = 1 ∧
    finrank F (bicycleSpace (parallelPairs.native ＼ {0,1})) = 1 := by
  have h := native_even parallelPairs
  have hr : parallelPairs.native.eRank.toNat = 2 := by
    rw [← finrank_circuitSpan_dual h,circuitSpan_native_dual]
    exact (toSubspace parallelPairs).property
  have hd := finrank_maskedRadical_delete parallelPairs.native_ground h {0,1}
  rw [MatroidBinaryDistance.lost_pair,hr,surviving_rank] at hd
  rw [hr,surviving_rank]
  constructor <;> omega

theorem mixed_distance :
    IsLeast {n | ∃ T, (({0,1} : Set (Fin 4)) ∆ T).ncard = n ∧
      Odd (avoidingCount parallelPairs.native T)} 2 := by
  have hd := least_avoiding_distance_delete parallelPairs.native_ground (native_even parallelPairs) {0,1}
  rw [mixed.1,mixed.2] at hd
  exact hd

end Examples.MatroidMinorDistance
