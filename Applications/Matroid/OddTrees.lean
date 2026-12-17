import Applications.Matroid.ReducedIncidence
import Applications.Matroid.ExecutableMask

/-! # Minimum signed cost with an odd number of surviving spanning trees -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set FieldPlucker ColumnReduction Optimization

/-- The scan measures dimension even when the columns fail to span. -/
theorem ColumnReduction.orderedBasis_length {k E : Type*} [Field k] [DecidableEq k]
    {r : ℕ} (v : E → Fin r → k) (xs : List E) :
    (orderedBasis v xs).length = Module.finrank k (Submodule.span k (v '' labels xs)) := by
  classical
  let B := labels (orderedBasis v xs)
  have ht : B = ↑(orderedBasis v xs).toFinset := by ext; simp [B]
  let := (show B.Finite by rw [ht]; exact Finset.finite_toSet _).fintype
  have hi : LinearIndependent k (fun i : B ↦ v i) := orderedBasis_indep v xs
  have hr : range (fun i : B ↦ v i) = v '' B := range_domRestrict _ _
  rw [← (orderedBasis_span v xs).2,← hr,finrank_span_eq_card hi,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,ht,ncard_coe_finset]
  exact (List.toFinset_card_of_nodup (orderedBasis_nodup v xs)).symm

namespace Graphic
variable {E : Type*} {n : ℕ} (g : E → Fin (n+1) × Fin (n+1))

/-- Each labelled edge set contributes once, independent of any ordering. -/
noncomputable def avoidingTrees (S : Set E) : ℕ :=
  Nat.card {B // Tree g B ∧ Disjoint B S}

theorem avoidingTrees_eq [Fintype E] (hc : Connected g univ) (S : Set E) :
    avoidingTrees g S = avoidingCount (graphicMatroid g hc) S := by
  unfold avoidingTrees avoidingCount
  simp_rw [isBase_iff_tree]

theorem no_trees (hn : ¬ Connected g univ) (S : Set E) : avoidingTrees g S = 0 := by
  have : IsEmpty {B // Tree g B ∧ Disjoint B S} := by
    refine ⟨fun B ↦ hn fun a b ↦ ?_⟩
    exact Reach.lift g (equivalence g univ) (fun _ _ ↦ edge g (mem_univ _)) (B.property.1.1 a b)
  simp [avoidingTrees]

variable [DecidableEq E] (w : E → ℤ) (xs : List E)

/-- Check connectivity by rank before optimizing. A covering list may
repeat an ID. Distinct IDs with identical endpoints are separate choices. -/
def oddTreeMask : Option (List E) :=
  if (orderedBasis (incidence g) xs).length = n then some (optimalMask (incidence g) w xs)
  else none

variable (hc : ∀ e, e ∈ xs)
include hc

omit [DecidableEq E] in
theorem rank_test :
    (orderedBasis (incidence g) xs).length = n ↔ Connected g univ := by
  rw [orderedBasis_length,show labels xs = univ by ext; simp [hc],← span_eq_top_iff]
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by simpa using h)
  intro h
  rw [h]
  simp

theorem oddTreeMask_none : oddTreeMask g w xs = none ↔ ¬ Connected g univ := by
  simp [oddTreeMask,rank_test g xs hc]

theorem oddTreeMask_optimal [Fintype E] {ys : List E} (hy : oddTreeMask g w xs = some ys) :
    ys.Nodup ∧ labels ys ∈ minimizers {T | Odd (avoidingTrees g T)} (labelCost w) := by
  unfold oddTreeMask at hy
  split at hy
  next h =>
    have hg := (rank_test g xs hc).mp h
    cases hy
    simp_rw [avoidingTrees_eq g hg]
    exact ⟨optimalMask_nodup _ _ _,optimalMask_odd w xs hc _ ((connected_iff_full g).mp hg)⟩
  contradiction

end Graphic
end Applications.Matroid
