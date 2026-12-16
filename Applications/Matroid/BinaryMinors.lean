import Applications.Matroid.BinaryCycles
import Applications.Matroid.BicycleDimension
import Applications.Matroid.MaskedProjection
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! # Binary cycle spaces under restriction and contraction -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set Module FieldPlucker
open scoped _root_.Matroid
variable {E : Type*} {M : _root_.Matroid E} {S : Set E}
local notation "F" => ZMod 2

/-- Lifting each circuit suffices for this inclusion even without binary representability. -/
theorem circuitSpan_contract_le (M : _root_.Matroid E) (S : Set E) :
    circuitSpan (M ／ S) ≤ (circuitSpan M).map (eraseCoordinates F S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  change (M ／ S).IsCircuit C at hC
  obtain ⟨D,hD,hCD,hDS⟩ := hC.exists_subset_isCircuit_of_contract
  refine ⟨_,indicator_mem hD,?_⟩
  have hs : C ⊆ M.E \ S := hC.subset_ground
  ext i
  by_cases hi : i ∈ S
  · have hn : i ∉ C := fun hc ↦ (hs hc).2 hi
    simp [eraseCoordinates,hi,hn]
  have he : i ∈ D ↔ i ∈ C := ⟨fun hd ↦ (hDS hd).resolve_right hi,fun hc ↦ hCD hc⟩
  by_cases hc : i ∈ C <;> simp [eraseCoordinates,hi,indicator,he,hc]

theorem circuitSpan_restrict_le (hs : S ⊆ M.E) :
    circuitSpan (M ↾ S) ≤ circuitSpan M ⊓ LinearMap.ker (eraseCoordinates F S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨hc,ht⟩ := (_root_.Matroid.restrict_isCircuit_iff hs).mp hC
  exact ⟨indicator_mem hc,(mem_ker_eraseCoordinates S).mpr (by rwa [support_indicator])⟩

variable [Finite E]

private theorem rank_ne_top (M : _root_.Matroid E) : M.eRank ≠ ⊤ :=
  M.eRank_ne_top_iff.mpr inferInstance

theorem corank_dual (M : _root_.Matroid E) : M✶.E.ncard - M✶.eRank.toNat = M.eRank.toNat := by
  have h := congrArg ENat.toNat M.eRank_add_eRank_dual
  rw [ENat.toNat_add (rank_ne_top M) (rank_ne_top M✶),← ncard_def] at h
  rw [_root_.Matroid.dual_ground,← h,Nat.add_sub_cancel]

theorem finrank_circuitSpan_dual (h : EvenIntersections M) :
    finrank F (circuitSpan M✶) = M.eRank.toNat :=
  ((even_iff_finrank _).mp h.dual).trans (corank_dual M)

theorem rank_loss_eq_nullity_dual (hs : S ⊆ M.E) :
    M.eRank.toNat - (M ＼ S).eRank.toNat = S.ncard - (M✶.eRk S).toNat := by
  have h := congrArg ENat.toNat (M.eRk_dual_add_eRank S hs)
  rw [ENat.toNat_add (show M✶.eRk S ≠ ⊤ from rank_ne_top (M✶ ↾ S)) (rank_ne_top M),
    ENat.toNat_add (show M.eRk (M.E \ S) ≠ ⊤ from rank_ne_top (M ＼ S)) (Set.encard_ne_top_iff.mpr (Set.toFinite S)),← ncard_def] at h
  rw [_root_.Matroid.delete_eq_restrict,_root_.Matroid.eRank_restrict]
  omega

/-- The lower bounds from restriction and contraction exhaust the
available dimension. Both circuit-span inclusions become equalities. -/
private theorem split_cocycles (h : EvenIntersections M) (hs : S ⊆ M.E) :
    (circuitSpan M✶).map (eraseCoordinates F S) = circuitSpan (M ＼ S)✶ ∧
    circuitSpan M✶ ⊓ LinearMap.ker (eraseCoordinates F S) = circuitSpan (M✶ ↾ S) ∧
    finrank F (circuitSpan (M ＼ S)✶) = (M ＼ S).eRank.toNat := by
  let := Fintype.ofFinite E
  have ha := circuitSpan_contract_le M✶ S
  rw [← _root_.Matroid.dual_delete] at ha
  have hb := circuitSpan_restrict_le (M := M✶) (S := S) hs
  have hl := Submodule.finrank_mono ha
  have hk := Submodule.finrank_mono hb
  have hx := corank_le_finrank (M ＼ S)✶
  rw [corank_dual] at hx
  have hy := corank_le_finrank (M✶ ↾ S)
  rw [show (M✶ ↾ S).E = S by rfl,_root_.Matroid.eRank_restrict,← rank_loss_eq_nullity_dual hs] at hy
  have he := finrank_map_add_inf_ker (circuitSpan M✶) (eraseCoordinates F S)
  rw [finrank_circuitSpan_dual h] at he
  exact ⟨(Submodule.eq_of_le_of_finrank_le ha (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_le hb (by omega)).symm,by omega⟩

theorem EvenIntersections.delete (h : EvenIntersections M) (hs : S ⊆ M.E) :
    EvenIntersections (M ＼ S) := by
  have hd : EvenIntersections (M ＼ S)✶ :=
    (even_iff_finrank _).mpr ((split_cocycles h hs).2.2.trans (corank_dual _).symm)
  have he := hd.dual
  rwa [_root_.Matroid.dual_dual] at he

theorem EvenIntersections.contract (h : EvenIntersections M) (hs : S ⊆ M.E) :
    EvenIntersections (M ／ S) :=
  (h.dual.delete hs).dual

theorem circuitSpan_contract (h : EvenIntersections M) (hs : S ⊆ M.E) :
    circuitSpan (M ／ S) = (circuitSpan M).map (eraseCoordinates F S) := by
  have he := (split_cocycles h.dual hs).1
  rw [_root_.Matroid.dual_dual] at he
  exact he.symm

theorem circuitSpan_restrict (h : EvenIntersections M) (hs : S ⊆ M.E) :
    circuitSpan (M ↾ S) = circuitSpan M ⊓ LinearMap.ker (eraseCoordinates F S) := by
  have he := (split_cocycles h.dual hs).2.1
  rw [_root_.Matroid.dual_dual] at he
  exact he.symm

end Applications.Matroid.Binary
