import Applications.Matroid.BinaryDistance
import Applications.Matroid.BinaryMinors

/-! # Distance to odd basis counts via deletion and contraction -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set Module FieldPlucker
open scoped _root_.Matroid symmDiff
variable {E : Type*} [Fintype E] {M : _root_.Matroid E}
  (hg : M.E = univ) (h : EvenIntersections M) (S : Set E)
local notation "F" => ZMod 2
include hg h

/-- The radical after projection is exactly the bicycle space of the
deletion, with zeros on deleted labels. -/
theorem map_maskedRadical_eq_bicycle :
    (maskedRadical (circuitSpan M✶) S).map (eraseCoordinates F S) = bicycleSpace (M ＼ S) := by
  have hs : S ⊆ M.E := by simp [hg]
  have hc : circuitSpan (M ＼ S) = circuitSpan M ⊓ LinearMap.ker (eraseCoordinates F Sᶜ) := by
    rw [_root_.Matroid.delete_eq_restrict,circuitSpan_restrict h sdiff_subset,hg,← compl_eq_univ_sdiff]
  have ho := circuitSpan_dual (M := M✶) (by simpa using hg) h.dual
  rw [_root_.Matroid.dual_dual] at ho
  rw [bicycleSpace,hc,_root_.Matroid.dual_delete,circuitSpan_contract h.dual hs]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,mem_maskedRadical,← ho] at hx
    refine ⟨⟨hx.2,?_⟩,⟨x,hx.1,rfl⟩⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    ext i
    by_cases hi : i ∈ S <;> simp [eraseCoordinates,hi]
  rintro ⟨⟨hy,_⟩,x,hx,rfl⟩
  refine ⟨x,?_,rfl⟩
  rw [SetLike.mem_coe,mem_maskedRadical,← ho]
  exact ⟨hx,hy⟩

theorem finrank_maskedRadical_delete :
    finrank F (maskedRadical (circuitSpan M✶) S) =
      M.eRank.toNat - (M ＼ S).eRank.toNat + finrank F (bicycleSpace (M ＼ S)) := by
  have hs : S ⊆ M.E := by simp [hg]
  rw [finrank_maskedRadical_eq,← map_maskedRadical,map_maskedRadical_eq_bicycle hg h,
    ← circuitSpan_contract h.dual hs,← _root_.Matroid.dual_delete,finrank_circuitSpan_dual h,
    finrank_circuitSpan_dual (h.delete hs)]

theorem finrank_maskedRadical_contract :
    finrank F (maskedRadical (circuitSpan M) S) =
      S.ncard - (M.eRk S).toNat + finrank F (bicycleSpace (M ／ S)) := by
  have hs : S ⊆ M✶.E := by simp [hg]
  have he := finrank_maskedRadical_delete (by simpa using hg) h.dual S
  rw [rank_loss_eq_nullity_dual hs,_root_.Matroid.dual_dual,← bicycleSpace_dual (M✶ ＼ S)] at he
  exact he

theorem least_avoiding_distance_delete :
    IsLeast {n | ∃ T, (S ∆ T).ncard = n ∧ Odd (avoidingCount M T)}
      (M.eRank.toNat - (M ＼ S).eRank.toNat + finrank F (bicycleSpace (M ＼ S))) := by
  rw [← finrank_maskedRadical_delete hg h]
  exact least_avoiding_distance hg h S

theorem least_containing_distance_contract :
    IsLeast {n | ∃ T, (S ∆ T).ncard = n ∧ Odd (containingCount M T)}
      (S.ncard - (M.eRk S).toNat + finrank F (bicycleSpace (M ／ S))) := by
  rw [← finrank_maskedRadical_contract hg h]
  exact least_containing_distance hg h S

end Applications.Matroid.Binary
