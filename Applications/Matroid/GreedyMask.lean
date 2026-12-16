import Applications.Matroid.MaskCost
import Applications.Matroid.CoordinateSplit
import Applications.Matroid.RowSupport

/-! # Optimizing masked pairings via the coordinate matroid of the radical -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Function Module Optimization
open scoped symmDiff
variable {k E : Type*} [Field k] [Fintype E] (W : Submodule k (E → k))

/-- The matroid whose bases are coordinate systems for W. -/
def coordinateMatroid : _root_.Matroid E :=
  (ofSubspace (⟨W,rfl⟩ : RankSubspace k E (finrank k W))).native

theorem coordinateMatroid_isBase (B : Set E) :
    (coordinateMatroid W).IsBase B ↔ Bijective (readCoordinates W B) :=
  isBase_ofSubspace_iff B _

theorem coordinateMatroid_spanning (D : Set E) :
    (coordinateMatroid W).Spanning D ↔ Injective (readCoordinates W D) := by
  let b := finBasis k W
  let v := fun e i ↦ (b i).val e
  have hv := subspace_basis_minor W b
  have hm : coordinateMatroid W = columnMatroid v hv := by
    unfold coordinateMatroid
    rw [ofSubspace_eq_basis (⟨W,rfl⟩ : RankSubspace k E (finrank k W)) b]
    rfl
  have he := not_spanning_iff_row v hv Dᶜ
  rw [compl_compl,show rowSpace v = W from rowSpace_subspaceBasis W b] at he
  rw [hm,injective_read_iff]
  apply not_iff_not.mp
  rw [he]
  push Not
  constructor
  · rintro ⟨x,hx,hn,hs⟩
    exact ⟨x,hx,fun i hi ↦ notMem_support.mp fun hu ↦ hs hu hi,hn⟩
  rintro ⟨x,hx,hz,hn⟩
  exact ⟨x,hx,hn,fun i hi hd ↦ hi (hz i hd)⟩

variable (S : Set E)
local notation "maskMatroid" => coordinateMatroid (maskedRadical W S)

theorem feasible_basis_change (B : Set E) (hb : (maskMatroid).IsBase B) : NondegenerateOff W (S ∆ B) := by
  apply feasible_of_bijective_read (S := S)
  rw [symmDiff_symmDiff_cancel_left]
  exact (coordinateMatroid_isBase _ _).mp hb

theorem exists_basis_change (T : Set E) (ht : NondegenerateOff W T) :
    ∃ B, (maskMatroid).IsBase B ∧ B ⊆ S ∆ T :=
  ((coordinateMatroid_spanning _ _).mpr (injective_read_of_feasible S ht)).exists_isBase_subset

variable (w : E → ℤ)
local notation "N" => negativeLabels w
local notation "G" => coordinateMatroid (maskedRadical W (negativeLabels w))

theorem minimizer_iff (T : Set E) :
    T ∈ minimizers {U | NondegenerateOff W U} (labelCost w) ↔ NondegenerateOff W T ∧
      ∃ B ∈ minimizers {B | (G).IsBase B} (labelCost (fun i ↦ |w i|)),
        B ⊆ N ∆ T ∧ ∀ i ∈ (N ∆ T) \ B, w i = 0 :=
  signed_minimizer_iff w (feasible_basis_change W N) (exists_basis_change W N) T

theorem minimizer_iff_of_nonzero (hn : ∀ i, w i ≠ 0) (T : Set E) :
    T ∈ minimizers {U | NondegenerateOff W U} (labelCost w) ↔
      N ∆ T ∈ minimizers {B | (G).IsBase B} (labelCost (fun i ↦ |w i|)) :=
  signed_minimizer_iff_of_nonzero w (feasible_basis_change W N) (exists_basis_change W N) hn T

/-- Start with the negative labels and toggle a greedy basis.
The coordinate matroid's independence predicate is used classically. -/
def greedyMask (xs : List E) : Set E := by
  classical
  exact N ∆ greedyScan G ∅ xs

theorem greedyMask_minimizer (xs : List E) (hs : xs.Pairwise (fun i j ↦ |w i| ≤ |w j|))
    (hc : ∀ i, i ∈ xs) :
    greedyMask W w xs ∈ minimizers {T | NondegenerateOff W T} (labelCost w) := by
  classical
  have h := greedyScan_empty_minimum (M := G) (fun i ↦ |w i|) xs hs (fun i _ ↦ hc i)
  exact signed_minimizer_of_basis w (feasible_basis_change W N) (exists_basis_change W N)
    ⟨h.1,fun B hb ↦ h.2 B hb⟩

end Applications.Matroid.FieldPlucker
