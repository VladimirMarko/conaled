import Applications.Matroid.TrellisBackup
import Applications.Matroid.Geometric

/-! # Minimum weights and simplicity for binary parity checks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker SyndromeDecoder Submodule Module Set Function
open scoped _root_.Matroid

variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- A dual distance lower bound excludes loops and parallel elements.
The hypothesis is meaningful even for the zero dual code. -/
theorem simple_of_dual_weight (C : Submodule k (E → k))
    (h : ∀ w ∈ codeDual C, w ≠ 0 → 3 ≤ (support w).ncard) :
    IsSimple (coordinateMatroid C) := by
  classical
  let b := finBasis k C
  let v := fun e i => (b i).val e
  have hv := subspace_basis_minor C b
  have hm : coordinateMatroid C = columnMatroid v hv := by
    unfold coordinateMatroid
    rw [ofSubspace_eq_basis (⟨C,rfl⟩ : RankSubspace k E (finrank k C)) b]
    rfl
  have he : dependencySpace v = codeDual C := by
    rw [← rowSpace_orthogonal,show rowSpace v = C from rowSpace_subspaceBasis C b]
  rw [hm]
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    rw [column_closure,image_empty,span_empty,mem_bot] at hx
    let w : E → k := Pi.single x 1
    have hw : w ∈ codeDual C := by
      rw [← he,mem_dependencySpace_iff_sum]
      simp [w,Pi.single_apply,ite_smul,hx]
    have hn : w ≠ 0 := fun e =>
      (one_ne_zero : (1 : k) ≠ 0) (by simpa [w] using congrFun e x)
    have hs : support w ⊆ {x} := by
      intro y hy
      by_contra hxy
      exact hy (by simp [w,show y ≠ x from hxy])
    have hu := (h w hw hn).trans (ncard_le_ncard hs)
    simp at hu
  intro x hx
  refine Subset.antisymm ?_ ((columnMatroid v hv).subset_closure _ (singleton_subset_iff.mpr hx))
  intro y hy
  by_contra hn
  have hxy : y ≠ x := hn
  rw [column_closure,image_singleton,mem_span_singleton] at hy
  obtain ⟨c,hc⟩ := hy
  let w : E → k := Pi.single y 1 - Pi.single x c
  have hw : w ∈ codeDual C := by
    rw [← he,mem_dependencySpace_iff_sum]
    simp [w,sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul,hc]
  have hw0 : w ≠ 0 := fun e =>
      (one_ne_zero : (1 : k) ≠ 0) (by simpa [w,Pi.single_apply,hxy] using congrFun e y)
  have hs : support w ⊆ {y,x} := by
    intro z hz
    by_contra hh
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hh
    exact hz (by simp [w,hh])
  have hu := (h w hw hw0).trans (ncard_le_ncard hs)
  rw [ncard_pair hxy] at hu
  omega

theorem check_weight {v : E → Fin r → Bit} (hv : Injective v) (hz : ∀ x, v x ≠ 0)
    (w : E → Bit) (hw : w ∈ dependencySpace v) (hn : w ≠ 0) :
    3 ≤ (support w).ncard := by
  classical
  have hm := (mem_dependencySpace_iff_sum _ _).mp hw
  have hs (S : Finset E) (he : support w = ↑S) : ∑ x ∈ S, v x = 0 := by
    have hb (x : E) (hx : x ∈ S) : w x = 1 := by
      have h : w x ≠ 0 := show x ∈ support w by rwa [he]
      exact (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ h
    rw [← Finset.sum_subset (Finset.subset_univ S)] at hm
    · exact (Finset.sum_congr rfl (fun x hx => by rw [hb x hx,one_smul])).symm.trans hm
    intro x _ hx
    have h : w x = 0 := notMem_support.mp (by rwa [he])
    rw [h,zero_smul]
  by_contra! ht
  have hp : (support w).ncard ≠ 0 :=
    fun h => hn (support_eq_empty_iff.mp ((ncard_eq_zero (by toFinite_tac)).mp h))
  rcases (show (support w).ncard = 1 ∨ (support w).ncard = 2 by omega) with h|h
  · obtain ⟨x,hx⟩ := ncard_eq_one.mp h
    exact hz x (by simpa using hs {x} (by simpa using hx))
  obtain ⟨x,y,hxy,he⟩ := ncard_eq_two.mp h
  have h := hs {x,y} (by simpa using he)
  rw [Finset.sum_pair hxy] at h
  exact hxy (hv (funext fun i => CharTwo.add_eq_zero.mp
    (show v x i + v y i = 0 from congrFun h i)))

theorem simple_pair {v : E → Fin (r+1) → Bit} (hv : Injective v) (hz : ∀ x, v x ≠ 0)
    (h : Thick v) :
    IsSimple (coordinateMatroid (dependencySpace v)) ∧
      IsSimple (coordinateMatroid (dependencySpace v))✶ := by
  have he : codeDual (dependencySpace v) = rowSpace v := by
    rw [← rowSpace_orthogonal]
    exact codeDual_twice _
  constructor
  · apply simple_of_dual_weight
    rw [he]
    exact fun _ hw hn => (show 3 ≤ 4 by decide).trans (h.dual_weight hw hn)
  rw [← coordinateMatroid_codeDual]
  apply simple_of_dual_weight
  rw [codeDual_twice]
  exact check_weight hv hz

end Applications.Matroid.TrellisOrder
