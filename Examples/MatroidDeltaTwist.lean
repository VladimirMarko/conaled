import Applications.Matroid.DeltaOptimization
import Applications.Matroid.BinaryDelta
import Applications.Matroid.BinaryDistance
import Examples.MatroidFieldDuality

/-! # Why symmetric exchange needs all starting sets -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidDeltaTwist
open Applications.Matroid FieldPlucker Binary Set Optimization
open scoped symmDiff Matroid

def endpoints (D : Set (Fin 3)) : Prop := D = ∅ ∨ D = univ

theorem empty_start : IsChangeMatroid endpoints ∅ (Matroid.loopyOn univ) := by
  refine ⟨rfl,?_,fun _ _ ↦ ⟨∅,by simp,empty_subset _⟩⟩
  intro B hb
  rw [Matroid.loopyOn_isBase_iff] at hb
  left
  rw [hb,symmDiff_self]; rfl

theorem minimum_at_empty (D : Set (Fin 3)) :
    (Matroid.loopyOn univ).IsBase D ↔ D ∈ minimizers {U | endpoints U} ncard := by
  have he := empty_start.isBase_iff D
  simpa only [show ∀ U : Set (Fin 3), ∅ ∆ U = U by intro U; ext; grind] using he

theorem exchange_fails : ¬ IsDeltaMatroid endpoints := by
  intro h
  obtain ⟨f,_,hf⟩ := h.2 (S := ∅) (T := univ) (Or.inl rfl) (Or.inr rfl) 0 (by simp [mem_symmDiff])
  have he : (∅ : Set (Fin 3)) ∆ {0,f} = {0,f} := by ext; grind
  rw [he] at hf
  rcases hf with hf|hf
  · have hz : (0 : Fin 3) ∈ ({0,f} : Set (Fin 3)) := by simp
    simp [hf] at hz
  have ha := hf.symm.subset (mem_univ 1)
  have hb := hf.symm.subset (mem_univ 2)
  simp at ha hb
  grind

theorem no_minimum_description :
    ¬ ∀ S : Set (Fin 3), ∃ M : Matroid (Fin 3), M.E = univ ∧
      (∀ D, M.IsBase D ↔ D ∈ minimizers {U | endpoints (S ∆ U)} ncard) ∧
      ∀ T, endpoints T → ∃ B, M.IsBase B ∧ B ⊆ S ∆ T :=
  fun h ↦ exchange_fails (isDeltaMatroid_iff_minimum_changes.mpr h)

theorem nonempty_delta : IsDeltaMatroid (fun S : Set Bool ↦ S.Nonempty) := by
  refine ⟨⟨univ,univ_nonempty⟩,?_⟩
  intro S T hs ht e he
  by_cases hh : (S ∆ {e}).Nonempty
  · exact ⟨e,he,by simpa using hh⟩
  have hz := Set.symmDiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hh)
  obtain ⟨f,hf⟩ := ht
  refine ⟨f,by grind,f,?_⟩
  grind

theorem proper_change :
    (nonempty_delta.changeMatroid ∅).IsBase {true} ∧
      ({true} : Set Bool) ⊂ univ ∧ twist (fun S ↦ S.Nonempty) (∅ : Set Bool) univ := by
  rw [IsDeltaMatroid.changeMatroid_isBase]
  refine ⟨⟨⟨true,by grind⟩,?_⟩,⟨subset_univ _,fun h ↦ by have := h (mem_univ false); simp at this⟩,
    true,by grind⟩
  intro U hu
  change ({true} : Set Bool).ncard ≤ U.ncard
  rw [ncard_singleton]
  apply (ncard_pos (Set.toFinite U)).mpr
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,by grind⟩

theorem greedy_nonempty :
    ∃ T : Set Bool, T ∈ minimizers {U | U.Nonempty} (labelCost (fun _ ↦ 1)) ∧
      (nonempty_delta.changeMatroid ∅).IsBase T := by
  classical
  have ht := nonempty_delta.greedy_minimizer (fun _ ↦ 1) [false,true]
    (by decide) (by intro i; cases i <;> decide)
  generalize (_ : Set Bool) ∆ _ = T at ht
  refine ⟨T,ht,?_⟩
  have hb := (nonempty_delta.minimizer_iff_of_nonzero (fun _ ↦ 1) (by simp) T).mp ht
  have hn : negativeLabels (fun _ : Bool ↦ 1) = ∅ := by ext; simp [negativeLabels]
  rw [hn,show ∅ ∆ T = T by ext; grind] at hb
  exact hb.1

theorem free_superset :
    ∃ B ∈ minimizers {B | (nonempty_delta.changeMatroid ∅).IsBase B} (labelCost (fun _ ↦ 0)),
      B ⊆ (univ : Set Bool) := by
  have h : (univ : Set Bool) ∈ minimizers {U | U.Nonempty} (labelCost (fun _ ↦ 0)) := by
    refine ⟨univ_nonempty,?_⟩
    intro U _
    change labelCost (fun _ ↦ 0) (univ : Set Bool) ≤ labelCost (fun _ ↦ 0) U
    simp [labelCost]
  have he := (nonempty_delta.minimizer_iff (fun _ ↦ 0) univ).mp h
  have hn : negativeLabels (fun _ : Bool ↦ 0) = ∅ := by ext; simp [negativeLabels]
  rw [hn] at he
  obtain ⟨_,B,hb,_⟩ := he
  exact ⟨B,by simpa using hb,subset_univ B⟩

open MatroidFieldDuality in
theorem empty_mask_bicycle :
    (nondegenerateOff_delta (circuitSpan line.native✶)).changeMatroid ∅ = bicycleMatroid line.native := by
  rw [changeMatroid_eq_coordinateMatroid,maskedRadical_empty_eq_bicycle line.native_ground (native_even line)]
  apply Matroid.ext_isBase
  · rfl
  intro B _
  rw [coordinateMatroid_isBase,bicycleMatroid_isBase]

end Examples.MatroidDeltaTwist
