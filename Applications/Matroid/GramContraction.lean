import Applications.Matroid.GreedyMask
import Applications.Matroid.MaskedGram
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! # The coordinate matroid of the masked radical by Gram contraction -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Function
open scoped _root_.Matroid
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}
  (v : E → Fin r → k) (S : Set E) (hv : ∃ x, minor v x ≠ 0)
local notation "block" => range (Sum.inl : Fin r → Fin r ⊕ E)
local notation "label" => (Sum.inr : E → Fin r ⊕ E)

/-- The symmetric Gram block followed by the original columns. -/
def gramAugment : Fin r ⊕ E → Fin r → k := Sum.elim (maskedGram v S) v

include hv in
theorem gramAugment_full : ∃ x, minor (gramAugment v S) x ≠ 0 := by
  obtain ⟨x,hx⟩ := hv
  exact ⟨Sum.inr ∘ x,hx⟩

/-- Vanishing on the Gram block says exactly that the row on the
original columns pairs to zero off S with every other row. -/
theorem gram_vanish_iff (L : (Fin r → k) →ₗ[k] k) :
    (∀ i, L (maskedGram v S i) = 0) ↔ (L ∘ v) ∈ maskedRadical (rowSpace v) S := by
  change _ ↔ (L ∘ v) ∈ rowSpace v ∧ Sᶜ.indicator (L ∘ v) ∈
    Submodule.orthogonalBilin (dotProductBilin k k) (rowSpace v)
  rw [and_iff_right (show L ∘ v ∈ rowSpace v from linear_row_mem v L),rowSpace_orthogonal,mem_dependencySpace]
  apply forall_congr'
  intro i
  have he : maskedGram v S i = ∑ e, (Sᶜ.indicator v e i) • v e := by
    ext j
    simp [maskedGram,Matrix.mul_apply,Finset.sum_apply]
  rw [he,map_sum]
  apply Iff.of_eq
  apply congrArg (· = (0 : k))
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ S <;> simp [h]

section General
variable {I : Type*} [Finite I] (a : I ⊕ E → Fin r → k) (ha : ∃ x, minor a x ≠ 0)
  (W : Submodule k (E → k))
  (h : ∀ x, x ∈ W ↔ ∃ L : (Fin r → k) →ₗ[k] k,
    (∀ i, L (a (.inl i)) = 0) ∧ ∀ e, L (a (.inr e)) = x e)
local notation "lefts" => range (Sum.inl : I → I ⊕ E)
local notation "rights" => (Sum.inr : E → I ⊕ E)

include h in
theorem block_spanning_iff (D : Set E) :
    (columnMatroid a ha).Spanning (rights '' D ∪ lefts) ↔
      Injective (readCoordinates W D) := by
  have hn := not_spanning_iff_row a ha (rights '' D ∪ lefts)ᶜ
  rw [compl_compl] at hn
  apply not_iff_not.mp
  rw [hn,injective_read_iff]
  push Not
  constructor
  · rintro ⟨x,hx,hne,hs⟩
    obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear _ _).mp hx
    have hz (e) (he : e ∈ rights '' D ∪ lefts) : x e = 0 :=
      notMem_support.mp fun hu ↦ hs hu he
    have hi (i) : x (.inl i) = 0 := hz _ (Or.inr (mem_range_self i))
    refine ⟨x ∘ rights,(h _).mpr ⟨L,fun i ↦ (hL _).trans (hi i),fun e ↦ hL _⟩,
      fun e he ↦ hz _ (Or.inl (mem_image_of_mem _ he)),?_⟩
    intro he
    apply hne
    funext z
    cases z with
    | inl i => exact hi i
    | inr e => exact congrFun he e
  rintro ⟨x,hx,hz,hne⟩
  obtain ⟨L,hi,hL⟩ := (h x).mp hx
  refine ⟨_,linear_row_mem a L,?_,?_⟩
  · intro h0
    exact hne (funext fun e ↦ (hL e).symm.trans (congrFun h0 (.inr e)))
  rintro _ ha' (⟨e,he,rfl⟩ | ⟨i,rfl⟩)
  · exact ha' ((hL e).trans (hz e he))
  exact ha' (hi i)

omit [Finite I] [Fintype E] in
private theorem restrict_right {M : _root_.Matroid (I ⊕ E)}
    (hg : M.E = range rights) (D : Set E) :
    (M.comap rights).Spanning D ↔ M.Spanning (rights '' D) := by
  have hs : (M.comap rights).E = univ := by
    change rights ⁻¹' M.E = univ
    rw [hg]
    simp
  rw [_root_.Matroid.spanning_iff,hs,_root_.Matroid.comap_closure_eq,
    and_iff_left (subset_univ _),_root_.Matroid.spanning_iff_closure_eq (by rw [hg]; exact image_subset_range _ _)]
  constructor
  · intro h
    refine Subset.antisymm (M.closure_subset_ground _) ?_
    rw [hg]
    rintro _ ⟨e,rfl⟩
    exact show e ∈ rights ⁻¹' M.closure (rights '' D) from h.symm ▸ mem_univ e
  intro h
  rw [h,hg]
  simp

include h in
/-- Contracting the left block represents the coordinate matroid of the
restrictions of rows that vanish on the block. -/
theorem coordinateMatroid_contract :
    coordinateMatroid W = (columnMatroid a ha ／ lefts).comap rights := by
  let M := columnMatroid a ha
  have hM : M.E = univ := by simp [M,columnMatroid]
  have hg : (M ／ lefts).E = range rights := by
    rw [_root_.Matroid.contract_ground,hM]
    ext z
    cases z <;> simp
  apply _root_.Matroid.ext_spanning
  · change _ = rights ⁻¹' (M ／ lefts).E
    rw [hg]
    simp [coordinateMatroid]
  intro D _
  have hd : Disjoint (rights '' D) lefts := by
    rw [disjoint_left]
    rintro _ ⟨e,_,rfl⟩ ⟨i,h⟩
    cases h
  rw [coordinateMatroid_spanning,restrict_right hg,
    _root_.Matroid.contract_spanning_iff (by rw [hM]; exact subset_univ _),
    and_iff_left hd,block_spanning_iff a ha W h]

end General

private theorem gram_rows (x : E → k) :
    x ∈ maskedRadical (rowSpace v) S ↔ ∃ L : (Fin r → k) →ₗ[k] k,
      (∀ i, L (gramAugment v S (.inl i)) = 0) ∧ ∀ e, L (gramAugment v S (.inr e)) = x e := by
  constructor
  · intro hx
    obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear v x).mp hx.1
    have he : L ∘ v = x := funext hL
    exact ⟨L,(gram_vanish_iff v S L).mpr (he.symm ▸ hx),hL⟩
  rintro ⟨L,hi,hL⟩
  rw [← show L ∘ v = x from funext hL]
  exact (gram_vanish_iff v S L).mp hi

/-- A coordinate read distinguishes the radical exactly when the
corresponding original columns together with the Gram block span. -/
theorem gram_spanning_iff (D : Set E) :
    (columnMatroid (gramAugment v S) (gramAugment_full v S hv)).Spanning
      (label '' D ∪ block) ↔ Injective (readCoordinates (maskedRadical (rowSpace v) S) D) :=
  block_spanning_iff _ _ _ (gram_rows v S) D

/-- Contract the Gram block and pull back along the inclusion of
the original labels, removing the contracted labels from the ambient type. -/
theorem coordinateMatroid_maskedRadical :
    coordinateMatroid (maskedRadical (rowSpace v) S) =
      (columnMatroid (gramAugment v S) (gramAugment_full v S hv) ／ block).comap label :=
  coordinateMatroid_contract _ _ _ (gram_rows v S)

end Applications.Matroid.FieldPlucker
