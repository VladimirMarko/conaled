import Applications.Matroid.WeakFieldRecovery
import Examples.MatroidWeakField

/-! # Weak reconstruction in characteristic two and at rank boundaries -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWeakFieldRecovery
open Applications.Matroid Applications.Matroid.FieldPlucker MatroidCoefficients

/-- An arbitrary weak system with the six given rows on one chart must
vanish on the last three columns in characteristic two. -/
theorem binary_pair_sums (p : PluckerCoordinates (ZMod 2) (Fin 6) 3) (hp : p.Weak)
    (hb : p ![0,1,2] ≠ 0) (h : replacementChart p ![0,1,2] = sixColumns (ZMod 2)) :
    p ![3,4,5] = 0 := by
  have hm := minor_replacement p hp hb ![3,4,5]
  rw [h] at hm
  have hz : minor (sixColumns (ZMod 2)) ![3,4,5] = 0 := by
    change (Matrix.of (fun i j ↦ sixColumns (ZMod 2) (![3,4,5] i) j)).det = 0
    rw [Matrix.det_fin_three]
    decide
  rw [hz, eq_div_iff hb, zero_mul] at hm
  exact hm.symm

/-- The chart hypothesis above has an actual witness. -/
theorem six_chart (k : Type*) [Field k] :
    replacementChart (sixCoordinates k) ![0,1,2] = sixColumns k := by
  have hb : ∀ i j : Fin 3, sixColumns k (![0,1,2] i) j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  funext e i
  rw [replacementChart, sixCoordinates, maximalMinors_apply, maximalMinors_apply,
    minor_update _ hb, sixColumns_minor, div_one]

theorem infinite_parallel : MatroidWeakField.binary.Strong :=
  (weak_iff_strong _).mp MatroidWeakField.binary_weak

theorem sparse_subspace :
    (weakSubspaceEquiv (WeakCoefficientMatroid.mk (sixCoordinates (ZMod 2))
      (sixCoordinates_strong _).weak)).val = rowSpace (sixColumns (ZMod 2)) := by
  have hb : sixCoordinates (ZMod 2) ![0,1,2] ≠ 0 := by
    rw [sixCoordinates, maximalMinors_apply, sixColumns_minor]
    exact one_ne_zero
  rw [weakSubspaceEquiv_mk _ _ hb]
  change rowSpace _ = _
  rw [six_chart]

theorem empty_ground :
    weakSubspaceEquiv (WeakCoefficientMatroid.mk
      (PluckerCoordinates.rankZero (F := ℚ) (E := Fin 0))
      PluckerCoordinates.rankZero_strong.weak) = ⟨⊥,by simp⟩ := by
  rw [weakSubspaceEquiv, Equiv.trans_apply, weakStrongEquiv_mk]
  rfl

theorem full_rank :
    weakSubspaceEquiv (ofSubspace (⟨⊤,by simp⟩ : RankSubspace ℚ (Fin 3) 3)).toWeak =
      ⟨⊤,by simp⟩ := by
  rw [weakSubspaceEquiv, Equiv.trans_apply, weakStrongEquiv_toWeak]
  exact toSubspace_ofSubspace _

theorem excess_rank : IsEmpty (WeakCoefficientMatroid ℚ (Fin 3) 4) := by
  refine ⟨fun M ↦ ?_⟩
  have h := (weakSubspaceEquiv M).rank_le_card
  norm_num at h

end Examples.MatroidWeakFieldRecovery
