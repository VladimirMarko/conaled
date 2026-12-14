import Applications.Matroid.RescalingStabilizer
import Examples.MatroidColumns
import Examples.MatroidRescaling

/-! # Diagonal, isolated and exchangeable labels -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Examples.MatroidStabilizer
open Set Applications.Matroid Applications.Matroid.FieldPlucker
open Examples.MatroidColumns Examples.MatroidRescaling Examples.MatroidCoefficients

theorem line_basis (i : Fin 2) : (line 1).native.IsBase {i} := by
  change (lineCoordinates 1).IsBase {i}
  refine ⟨fun _ ↦ i, by simp, ?_⟩
  fin_cases i <;> norm_num [lineCoordinates, PluckerCoordinates.rankOne]

theorem connected (i j : Fin 2) : component (line 1).native i = component (line 1).native j := by
  by_cases h : i = j
  · rw [h]
  apply component_eq_of_exchange
  exact ⟨{i}, line_basis i, rfl, Ne.symm h, by simpa using line_basis j⟩

theorem diagonal_only (t : Fin 2 → ℚˣ) :
    t • line 1 = line 1 ↔ ∀ i, t i = t 0 := by
  rw [StrongCoefficientMatroid.smul_eq_iff]
  exact ⟨fun h i ↦ h.eq (connected i 0), fun h i j _ ↦ (h i).trans (h j).symm⟩

example : (fun _ : Fin 2 ↦ (-1 : ℚˣ)) • line 1 = line 1 ∧
    (lineCoordinates 1).rescale (fun _ ↦ -1) ≠ lineCoordinates 1 := by
  refine ⟨(diagonal_only _).mpr (fun _ ↦ rfl), ?_⟩
  intro h
  have he := congrArg (fun p : PluckerCoordinates ℚ (Fin 2) 1 ↦ p ![0]) h
  norm_num [lineCoordinates, PluckerCoordinates.rankOne] at he

def mixed := StrongCoefficientMatroid.mk (maximalMinors columns full)
  (maximalMinors_strong columns full)

private theorem minor_pair (x : Fin 2 → Fin 4) :
    minor columns x = columns (x 0) 0 * columns (x 1) 1 -
      columns (x 0) 1 * columns (x 1) 0 :=
  Matrix.det_fin_two (Matrix.of fun i j ↦ columns (x i) j)

theorem mixed_bases (B : Set (Fin 4)) :
    mixed.native.IsBase B ↔ B = {1,3} ∨ B = {2,3} := by
  change (maximalMinors columns full).IsBase B ↔ _
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [maximalMinors_apply, minor_pair] at hx
    have hr : range x = {x 0, x 1} := by
      ext i
      simp [Fin.exists_fin_two, eq_comm]
    rw [hr]
    generalize x 0 = i at *
    generalize x 1 = j at *
    fin_cases i <;> fin_cases j <;> norm_num [columns, pair_comm] at *
  · rintro (rfl | rfl)
    · exact ⟨![1,3], by ext; simp [or_comm],
        by rw [maximalMinors_apply, minor_pair]; norm_num [columns]⟩
    · exact ⟨![2,3], by ext; simp [or_comm],
        by rw [maximalMinors_apply, minor_pair]; norm_num [columns]⟩

example : mixed.native.IsLoop 0 := (column_loop columns full 0).mpr
  (by funext i; fin_cases i <;> rfl)

example : mixed.native.IsColoop 3 := by
  apply Matroid.isColoop_iff_forall_mem_isBase.mpr
  intro B hb
  rcases (mixed_bases B).mp hb with rfl | rfl <;> simp

theorem mixed_stabilizer (t : Fin 4 → ℚˣ) : t • mixed = mixed ↔ t 1 = t 2 := by
  constructor
  · intro h
    apply (mixed.smul_eq_iff t).mp h
    refine ⟨{1,3}, (mixed_bases _).mpr (.inl rfl), by simp, by simp, ?_⟩
    rw [mixed_bases]
    right
    ext i
    fin_cases i <;> simp
  · intro h
    apply (mixed.smul_eq_iff_product t).mpr
    refine ⟨t 2 * t 3, fun B hb ↦ ?_⟩
    rcases (mixed_bases B).mp hb with rfl | rfl <;> simp [labelProduct, h]

example (t : Fin 4 → ℚˣ) (P : StrongCoefficientMatroid ℚ (Fin 4) 0) :
    ConstantOnExchanges P.native t := (P.smul_eq_iff t).mp (Subsingleton.elim _ _)

example (P : StrongCoefficientMatroid ℚ (Fin 0) 0) :
    Subsingleton (MulAction.stabilizer (Fin 0 → ℚˣ) P) := inferInstance

def signChange : MulAction.stabilizer (Fin 4 → ℚˣ) mixed :=
  ⟨fun i ↦ if i = 0 then -1 else 1, (mixed_stabilizer _).mpr rfl⟩

example : (StrongCoefficientMatroid.relabel (Equiv.swap 0 1) mixed).stabilizerEquiv
    (mixed.stabilizerRelabel (Equiv.swap 0 1) signChange)
    (component _ 1) = -1 := by
  have h := mixed.stabilizerEquiv_relabel (Equiv.swap 0 1) signChange
    (component mixed.native 0)
  change (StrongCoefficientMatroid.relabel (Equiv.swap 0 1) mixed).stabilizerEquiv _
    (component _ (Equiv.swap 0 1 0)) = (-1 : ℚˣ) at h
  rwa [Equiv.swap_apply_left] at h

open Applications.Matroid.Coefficients

/-- A map of coefficients can collapse distinct stabilizer elements. -/
example : signChange ≠ 1 ∧ mixed.stabilizerMap (Krasner.support ℚ) signChange = 1 := by
  constructor
  · intro h
    have he := congrArg (fun t : MulAction.stabilizer (Fin 4 → ℚˣ) mixed ↦ (t.val 0 : ℚ)) h
    change (-1 : ℚ) = 1 at he
    norm_num at he
  · apply Subtype.ext
    funext i
    apply Units.ext
    change Krasner.support ℚ (↑(if i = 0 then (-1 : ℚˣ) else 1) : ℚ) = 1
    split <;> simp [Krasner.support_apply, Krasner.supportMap]

end Examples.MatroidStabilizer
