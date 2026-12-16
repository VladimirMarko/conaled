import Applications.Matroid.LowRankRelations

/-! # Rank and corank bounds for the relation indices -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {r n m : ℕ}

/-- The short tuple uses n distinct labels. At most the remaining labels
can contribute to the difference, and at most n + 2 can occur in x. -/
theorem index_bound [Finite E] (x : Fin (n+2) → E) {y : Fin n → E}
    (hy : Function.Injective y) :
    (range x \ range y).ncard ≤ min (n+2) (Nat.card E - n) := by
  apply le_min
  · apply (ncard_le_ncard sdiff_subset (finite_range x)).trans
    rw [← image_univ]
    exact (ncard_image_le).trans (by simp)
  have h := (ncard_sdiff_add_ncard (range x) (range y)).trans_le
    (ncard_le_card (range x ∪ range y))
  rw [ncard_range_of_injective hy,Nat.card_fin] at h
  omega

variable {p : PluckerCoordinates F E r}

theorem Bounded.strong_of_rank_lt (h : p.Bounded m) (hr : r < m) : p.Strong :=
  p.bounded_rank_succ_iff.mp (h.mono hr)

theorem Bounded.strong_of_corank_lt [Finite E] (h : p.Bounded m)
    (hc : Nat.card E - r < m) : p.Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    apply p.bounded_rank_succ_iff.mp
    apply (p.bounded_iff_injective _).mpr
    intro x y _ hy _ _
    exact h x y ((index_bound x hy).trans (by omega))

/-- Failure after bound m requires rank and corank both at least m. -/
theorem Bounded.strong_of_card_lt [Finite E] (h : p.Bounded m)
    (hc : Nat.card E < 2*m) : p.Strong := by
  by_cases hr : r < m
  · exact h.strong_of_rank_lt hr
  exact h.strong_of_corank_lt (by omega)

theorem ThreeTerm.strong_of_card_le_five [Finite E] (h : p.ThreeTerm)
    (hc : Nat.card E ≤ 5) : p.Strong :=
  (p.bounded_three_iff.mpr h).strong_of_card_lt (by omega)

end Applications.Matroid.PluckerCoordinates
