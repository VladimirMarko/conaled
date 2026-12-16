import Applications.Matroid.MaskedWithdrawal
import Applications.Matroid.MinorDistance
import Applications.Matroid.BinaryDelta

/-! # Withdrawing as few binary basis constraints as possible -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set Module Function FieldPlucker
open scoped _root_.Matroid symmDiff
variable {E : Type*} [Fintype E] {M : _root_.Matroid E}
  (hg : M.E = univ) (h : EvenIntersections M) (S T : Set E)
local notation "F" => ZMod 2
local notation "R" => maskedRadical (circuitSpan M✶) S
local notation "K" => R ⊓ LinearMap.ker (eraseCoordinates F S)
include hg h

theorem withdrawal_kernel :
    K = circuitSpan (M✶ ↾ S) := by
  rw [maskedRadical_inf_ker,circuitSpan_restrict h.dual (by simp [hg])]

theorem finrank_withdrawal_kernel :
    finrank F ↥(K) = M.eRank.toNat - (M ＼ S).eRank.toNat := by
  have hd := finrank_map_add_inf_ker R (eraseCoordinates F S)
  rw [map_maskedRadical_eq_bicycle hg h,finrank_maskedRadical_delete hg h] at hd
  omega

theorem least_avoiding_withdrawal :
    IsLeast {n | ∃ T, (S \ T).ncard = n ∧ Odd (avoidingCount M T)}
      (M.eRank.toNat - (M ＼ S).eRank.toNat) := by
  simp_rw [odd_avoidingCount_iff_nondegenerateOff hg h]
  rw [← finrank_withdrawal_kernel hg h]
  exact least_withdrawal _ _

theorem exists_closest_avoiding_min_withdrawal :
    ∃ T, (Odd (avoidingCount M T) ∧
      (S ∆ T).ncard = M.eRank.toNat - (M ＼ S).eRank.toNat + finrank F (bicycleSpace (M ＼ S))) ∧
      (S \ T).ncard = M.eRank.toNat - (M ＼ S).eRank.toNat := by
  have he := exists_closest_min_withdrawal (circuitSpan M✶) S
  simp_rw [← odd_avoidingCount_iff_nondegenerateOff hg h,finrank_withdrawal_kernel hg h,
    finrank_maskedRadical_delete hg h] at he
  exact he

/-- The bicycle matroid uses all labels. The deleted labels are zero
coordinates and cannot occur in a coordinate basis. -/
theorem closest_avoiding_min_withdrawal_iff :
    ((Odd (avoidingCount M T) ∧
      (S ∆ T).ncard = M.eRank.toNat - (M ＼ S).eRank.toNat + finrank F (bicycleSpace (M ＼ S))) ∧
      (S \ T).ncard = M.eRank.toNat - (M ＼ S).eRank.toNat) ↔
    Bijective (readCoordinates (circuitSpan (M✶ ↾ S)) (S \ T)) ∧
      (bicycleMatroid (M ＼ S)).IsBase (T \ S) := by
  have he := closest_min_withdrawal_iff (circuitSpan M✶) S T
  rw [← odd_avoidingCount_iff_nondegenerateOff hg h,finrank_withdrawal_kernel hg h,
    finrank_maskedRadical_delete hg h,withdrawal_kernel hg h,map_maskedRadical_eq_bicycle hg h] at he
  rw [bicycleMatroid_isBase]
  exact he

theorem least_containing_withdrawal :
    IsLeast {n | ∃ T, (S \ T).ncard = n ∧ Odd (containingCount M T)}
      (S.ncard - (M.eRk S).toNat) := by
  have he := least_avoiding_withdrawal (by simpa using hg) h.dual S
  rw [rank_loss_eq_nullity_dual (M := M✶) (by simp [hg]),_root_.Matroid.dual_dual] at he
  simp_rw [containingCount_eq_dual hg]
  exact he

theorem exists_closest_containing_min_withdrawal :
    ∃ T, (Odd (containingCount M T) ∧
      (S ∆ T).ncard = S.ncard - (M.eRk S).toNat + finrank F (bicycleSpace (M ／ S))) ∧
      (S \ T).ncard = S.ncard - (M.eRk S).toNat := by
  have he := exists_closest_avoiding_min_withdrawal (by simpa using hg) h.dual S
  rw [rank_loss_eq_nullity_dual (M := M✶) (by simp [hg]),_root_.Matroid.dual_dual,
    ← bicycleSpace_dual (M✶ ＼ S)] at he
  simp_rw [containingCount_eq_dual hg]
  exact he

theorem closest_containing_min_withdrawal_iff :
    ((Odd (containingCount M T) ∧
      (S ∆ T).ncard = S.ncard - (M.eRk S).toNat + finrank F (bicycleSpace (M ／ S))) ∧
      (S \ T).ncard = S.ncard - (M.eRk S).toNat) ↔
    Bijective (readCoordinates (circuitSpan (M ↾ S)) (S \ T)) ∧
      (bicycleMatroid (M ／ S)).IsBase (T \ S) := by
  have he := closest_avoiding_min_withdrawal_iff (by simpa using hg) h.dual S T
  rw [rank_loss_eq_nullity_dual (M := M✶) (by simp [hg]),_root_.Matroid.dual_dual,
    bicycleMatroid_isBase,← bicycleSpace_dual (M✶ ＼ S)] at he
  rw [containingCount_eq_dual hg,bicycleMatroid_isBase]
  exact he

end Applications.Matroid.Binary
