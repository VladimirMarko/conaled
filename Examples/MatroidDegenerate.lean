import Applications.Matroid.LowRankRelations
import Applications.Matroid.InitialCoefficients
import Applications.Matroid.PluckerChartField

/-! # Sharpness of automatic cancellation in the signed pair tract -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidDegenerate
open Applications.Matroid Applications.Matroid.Coefficients
open Applications.Matroid.PluckerCharts.FieldChart

/-- Give all six increasing pairs value one. The initial tract admits
opposite pairs but no null family with three nonzero terms. -/
def ones : PluckerCoordinates InitialTract.Carrier (Fin 4) 2 :=
  alternating (fun _ ↦ 1) .p12 rfl

theorem two : ones.Bounded 2 := ones.bounded_two

theorem duplicate_long : NullFamily (ones.relationTerms ![0,1,0] ![2]) := by
  apply ones.null_of_repeated_long
  intro h
  exact (by decide : (0 : Fin 3) ≠ 2) (h (a₁ := 0) (a₂ := 2) rfl)

theorem nonnull_three : ¬ NullFamily (ones.relationTerms ![0,1,3] ![2]) := by
  rw [relationTerms_iff]
  intro h
  have he : (fun i ↦ ones (pair i)) = (fun _ ↦ 1) :=
    funext (ordered_pair (fun _ ↦ (1 : InitialTract.Carrier)))
  rw [he] at h
  have hc := SignedPairNull.nonzeroCount_le_two h
  change nonzeroCount ((1 * 1 : InitialTract.Carrier) ::ₘ
    Tract.epsilon * 1 * 1 ::ₘ 1 * 1 ::ₘ 0) ≤ 2 at hc
  simp [nonzeroCount_cons] at hc

theorem not_threeTerm : ¬ ones.ThreeTerm := by
  intro h
  exact nonnull_three ((ones.strong_iff_threeTerm_of_rank_le_two le_rfl).mpr h _ _)

theorem repeated_tail (p : PluckerCoordinates InitialTract.Carrier ℕ 3) :
    NullFamily (p.relationTerms ![0,1,2,3] ![4,4]) := by
  apply p.null_of_repeated_tail
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h (a₁ := 0) (a₂ := 1) rfl)

theorem empty (p : PluckerCoordinates InitialTract.Carrier Empty 0) : p.Strong :=
  p.strong_of_rank_le_one (by decide)

theorem line (p : PluckerCoordinates InitialTract.Carrier ℕ 1) : p.Strong :=
  p.strong_of_rank_le_one le_rfl

end Examples.MatroidDegenerate
