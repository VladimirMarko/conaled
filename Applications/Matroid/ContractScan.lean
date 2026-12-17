import Applications.Matroid.ColumnReduction
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! # Greedy scans after contracting a block of columns -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Set
open scoped _root_.Matroid
variable {k I E : Type*} [Field k] {r : ℕ}
local notation "leftBlock" => range (Sum.inl : I → I ⊕ E)
local notation "rightLabel" => (Sum.inr : E → I ⊕ E)

private theorem separate (S : Set E) : Disjoint leftBlock (rightLabel '' S) := by
  rw [disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨e,_,h⟩
  cases h

/-- Scan the left block first, then project the selected labels onto
the right block. The first block may contain dependencies. -/
def contractScan [DecidableEq k] (v : I ⊕ E → Fin r → k) (is : List I) (xs : List E) :
    List E :=
  (orderedBasis v (is.map Sum.inl ++ xs.map Sum.inr)).filterMap Sum.getRight?

variable {M : _root_.Matroid (I ⊕ E)} {N : _root_.Matroid E}

private theorem scan_cons {A : Type*} (P : _root_.Matroid A) [DecidablePred P.Indep]
    (a : A) (s : Set A) (l : List A) : greedyScan P s (a :: l) =
      greedyScan P (if P.Indep (insert a s) then insert a s else s) l := rfl

private theorem scan_right [DecidablePred M.Indep] [DecidablePred N.Indep]
    (h : N = (M ／ leftBlock).comap rightLabel)
    {B} (hb : M.IsBasis B leftBlock) (S : Set E) (xs : List E) :
    greedyScan M (rightLabel '' S ∪ B) (xs.map Sum.inr) =
      rightLabel '' greedyScan N S xs ∪ B := by
  induction xs generalizing S with
  | nil => rfl
  | cons e xs ih =>
    have he : N.Indep (insert e S) ↔ M.Indep (insert (Sum.inr e) (rightLabel '' S ∪ B)) := by
      rw [h,_root_.Matroid.comap_indep_iff,and_iff_left Sum.inr_injective.injOn,
        hb.contract_indep_iff_of_disjoint (separate _),image_insert_eq,insert_union]
    rw [List.map_cons,scan_cons,scan_cons]
    by_cases hh : N.Indep (insert e S)
    · rw [ite_eq_left hh,ite_eq_left (he.mp hh),← insert_union,← image_insert_eq,ih]
    rw [ite_eq_right hh,ite_eq_right (mt he.mpr hh),ih]

theorem contractScan_eq [Finite I] [Finite E] [DecidableEq k] (v : I ⊕ E → Fin r → k)
    (hv : ∃ b, minor v b ≠ 0) [DecidablePred N.Indep]
    (h : N = (columnMatroid v hv ／ leftBlock).comap rightLabel)
    (is : List I) (hc : ∀ i, i ∈ is) (xs : List E) :
    labels (contractScan v is xs) = greedyScan N ∅ xs := by
  classical
  let l : List (I ⊕ E) := is.map Sum.inl
  have hl : labels l = leftBlock := by ext z; simp [l,hc,mem_range]
  have hb : (columnMatroid v hv).IsBasis (labels (orderedBasis v l)) leftBlock := by
    obtain ⟨hs,he⟩ := orderedBasis_span v l
    rw [hl] at hs he
    apply ((column_indep v hv _).mpr (orderedBasis_indep v l)).isBasis_of_subset_of_subset_closure hs
    intro z hz
    rw [column_closure,he]
    exact Submodule.subset_span (mem_image_of_mem _ hz)
  have hs (ys) : labels (orderedBasis v ys) = greedyScan (columnMatroid v hv) ∅ ys := by
    simpa using orderedBasis_append v hv [] ys (by simp)
  have ht := scan_right h hb ∅ xs
  rw [image_empty,empty_union] at ht
  have he : labels (orderedBasis v (l ++ xs.map Sum.inr)) =
      rightLabel '' greedyScan N ∅ xs ∪ labels (orderedBasis v l) := by
    rw [← ht,hs,hs]
    exact List.foldl_append
  ext e
  have hn : Sum.inr e ∉ labels (orderedBasis v l) := by
    intro ha
    obtain ⟨_,h'⟩ := hb.subset ha
    cases h'
  have hm := Set.ext_iff.mp he (Sum.inr e)
  rw [mem_union,or_iff_left hn,Sum.inr_injective.mem_set_image] at hm
  rw [← hm,mem_labels,contractScan,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,he'⟩
    cases a with
    | inl => cases he'
    | inr => cases he'; exact ha
  exact fun ha ↦ ⟨Sum.inr e,ha,rfl⟩

end Applications.Matroid.ColumnReduction
