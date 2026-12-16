import Applications.Matroid.GreedyBasis
import Applications.Optimization.Basic

/-! # Signed costs relative to the negative labels -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Optimization
open scoped symmDiff
def negativeLabels {E : Type*} (w : E → ℤ) : Set E := {i | w i < 0}

variable {E : Type*} [Fintype E] (w : E → ℤ)
local notation "N" => negativeLabels w
local notation "absWeight" => fun i ↦ |w i|

theorem labelCost_signed (T : Set E) :
    labelCost w T = labelCost w N + labelCost absWeight (N ∆ T) := by
  unfold labelCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : w i < 0
  · by_cases ht : i ∈ T <;> simp [negativeLabels,indicator,mem_symmDiff,hn,ht,abs_of_neg hn]
  by_cases ht : i ∈ T <;> simp [negativeLabels,indicator,mem_symmDiff,hn,ht,abs_of_nonneg (not_lt.mp hn)]

omit [Fintype E] in
private theorem abs_indicator_mono {B D : Set E} (h : B ⊆ D) (i : E) :
    B.indicator absWeight i ≤ D.indicator absWeight i := by
  by_cases hb : i ∈ B
  · simp [hb,h hb]
  by_cases hd : i ∈ D <;> simp [hb,hd]

theorem labelCost_abs_mono {B D : Set E} (h : B ⊆ D) : labelCost absWeight B ≤ labelCost absWeight D :=
  Finset.sum_le_sum fun i _ ↦ abs_indicator_mono w h i

theorem labelCost_abs_eq_iff {B D : Set E} (h : B ⊆ D) :
    labelCost absWeight B = labelCost absWeight D ↔ ∀ i ∈ D \ B, w i = 0 := by
  unfold labelCost
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦ abs_indicator_mono w h i)]
  constructor
  · intro he i hi
    simpa [hi.1,hi.2] using (he i (Finset.mem_univ i)).symm
  intro hz i _
  by_cases hb : i ∈ B
  · simp [hb,h hb]
  by_cases hd : i ∈ D
  · simp [hd,hb,hz i ⟨hd,hb⟩]
  simp [hd,hb]

variable {M : _root_.Matroid E} {A : Set (Set E)}
  (feasible : ∀ B, M.IsBase B → negativeLabels w ∆ B ∈ A)
  (cover : ∀ T ∈ A, ∃ B, M.IsBase B ∧ B ⊆ negativeLabels w ∆ T)
include feasible cover

/-- A minimum basis change stays optimal after adding zero-cost changes
exactly when the resulting target is feasible. -/
theorem signed_minimizer_iff (T : Set E) :
    T ∈ minimizers A (labelCost w) ↔ T ∈ A ∧
      ∃ B ∈ minimizers {B | M.IsBase B} (labelCost absWeight), B ⊆ N ∆ T ∧
        ∀ i ∈ (N ∆ T) \ B, w i = 0 := by
  constructor
  · rintro ⟨ht,hm⟩
    obtain ⟨B,hb,hs⟩ := cover T ht
    have hl (C) (hc : M.IsBase C) : labelCost absWeight (N ∆ T) ≤ labelCost absWeight C := by
      have hu := hm (feasible C hc)
      change labelCost w T ≤ labelCost w (N ∆ C) at hu
      rwa [labelCost_signed w T,labelCost_signed w (N ∆ C),symmDiff_symmDiff_cancel_left,
        add_le_add_iff_left] at hu
    have hu := labelCost_abs_mono w hs
    exact ⟨ht,B,⟨hb,fun C hc ↦ hu.trans (hl C hc)⟩,hs,
      (labelCost_abs_eq_iff w hs).mp (le_antisymm hu (hl B hb))⟩
  rintro ⟨ht,B,⟨_,hm⟩,hs,hz⟩
  refine ⟨ht,?_⟩
  intro U hu
  obtain ⟨C,hc,hd⟩ := cover U hu
  change labelCost w T ≤ labelCost w U
  rw [labelCost_signed w T,labelCost_signed w U,← (labelCost_abs_eq_iff w hs).mpr hz]
  exact add_le_add_right ((hm (show C ∈ {B | M.IsBase B} from hc)).trans (labelCost_abs_mono w hd)) _

theorem signed_minimizer_of_basis {B : Set E}
    (hb : B ∈ minimizers {B | M.IsBase B} (labelCost absWeight)) :
    N ∆ B ∈ minimizers A (labelCost w) := by
  rw [signed_minimizer_iff w feasible cover,symmDiff_symmDiff_cancel_left]
  exact ⟨feasible B hb.1,B,hb,Subset.rfl,by simp⟩

theorem signed_minimizer_iff_of_nonzero (hn : ∀ i, w i ≠ 0) (T : Set E) :
    T ∈ minimizers A (labelCost w) ↔ N ∆ T ∈ minimizers {B | M.IsBase B} (labelCost absWeight) := by
  constructor
  · intro ht
    obtain ⟨_,B,hb,hs,hz⟩ := (signed_minimizer_iff w feasible cover T).mp ht
    have he : B = N ∆ T := Subset.antisymm hs fun i hi ↦ by
      by_contra h
      exact hn i (hz i ⟨hi,h⟩)
    rwa [← he]
  intro hb
  have he := signed_minimizer_of_basis w feasible cover hb
  rwa [symmDiff_symmDiff_cancel_left] at he

end Applications.Matroid
