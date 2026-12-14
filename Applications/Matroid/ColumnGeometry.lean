import Applications.Matroid.FieldRepresentation
import Applications.Matroid.Simplification

/-! # Linear observations of the native matroid of maximal minors -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Module Coefficients
variable {k E : Type*} [Field k] {r : ℕ} (v : E → Fin r → k)

theorem minor_ne_zero_iff (x : Fin r → E) :
    minor v x ≠ 0 ↔ LinearIndependent k (v ∘ x) := by
  let A : Matrix (Fin r) (Fin r) k := Matrix.of (fun i j ↦ v (x i) j)
  change A.det ≠ 0 ↔ LinearIndependent k A.row
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

variable (hv : ∃ x, minor v x ≠ 0)
include hv in
theorem span_columns : Submodule.span k (range v) = ⊤ := by
  obtain ⟨x, hx⟩ := hv
  have h := (minor_ne_zero_iff v x).mp hx
  apply top_unique
  have ht : Submodule.span k (range (v ∘ x)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card h]
    simp
  exact ht.ge.trans (Submodule.span_mono (range_comp_subset_range _ _))

variable [Finite E]

/-- Keep the labels, even when two of them carry the same vector. -/
abbrev columnMatroid := (maximalMinors v hv).native (maximalMinors_strong v hv).weak

theorem column_indep (I : Set E) :
    (columnMatroid v hv).Indep I ↔ LinearIndepOn k v I := by
  rw [columnMatroid, PluckerCoordinates.native_indep]
  constructor
  · rintro ⟨_, ⟨x, rfl, hx⟩, hI⟩
    have h := (minor_ne_zero_iff v x).mp hx
    exact ((linearIndepOn_range_iff (Function.Injective.of_comp h.injective) v).mpr h).mono hI
  · intro h
    let B := h.extend (subset_univ I)
    have hB : LinearIndepOn k v B := h.linearIndepOn_extend _
    have hs : Submodule.span k (v '' B) = ⊤ := by
      dsimp only [B]
      rw [h.span_image_extend_eq_span_image, image_univ, span_columns v hv]
    have hli : LinearIndependent k (fun i : B ↦ v i) := hB
    have hr : range (fun i : B ↦ v i) = v '' B := by
      exact range_domRestrict _ _
    let b := Module.Basis.mk hli (by rw [hr, hs])
    let e := (b.indexEquiv (Pi.basisFun k (Fin r))).symm
    let x : Fin r → E := fun i ↦ (e i).val
    refine ⟨B, ⟨x, ?_, (minor_ne_zero_iff v x).mpr (hli.comp e e.injective)⟩,
      h.subset_extend _⟩
    change range (Subtype.val ∘ e) = B
    rw [range_comp, Equiv.range_eq_univ, image_univ, Subtype.range_val]

private theorem indep_closure {I : Set E} (h : (columnMatroid v hv).Indep I) (x : E) :
    x ∈ (columnMatroid v hv).closure I ↔ v x ∈ Submodule.span k (v '' I) := by
  by_cases hx : x ∈ I
  · exact iff_of_true ((columnMatroid v hv).mem_closure_of_mem hx h.subset_ground)
      (Submodule.subset_span (mem_image_of_mem _ hx))
  rw [h.mem_closure_iff', column_indep, linearIndepOn_insert hx]
  simp only [columnMatroid, PluckerCoordinates.native_ground, mem_univ, true_and,
    (column_indep v hv I).mp h, hx, imp_false, not_not]

theorem basis_span {I X : Set E} (h : (columnMatroid v hv).IsBasis I X) :
    Submodule.span k (v '' I) = Submodule.span k (v '' X) := by
  refine le_antisymm (Submodule.span_mono (image_mono h.subset)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (indep_closure v hv h.indep x).mp (h.subset_closure hx)

theorem column_closure (X : Set E) (x : E) :
    x ∈ (columnMatroid v hv).closure X ↔ v x ∈ Submodule.span k (v '' X) := by
  obtain ⟨I, hi⟩ := (columnMatroid v hv).exists_isBasis X (subset_univ _)
  rw [← hi.closure_eq_closure, ← basis_span v hv hi, indep_closure v hv hi.indep]

theorem column_rank (X : Set E) :
    (columnMatroid v hv).eRk X = Module.finrank k (Submodule.span k (v '' X)) := by
  obtain ⟨I, hi⟩ := (columnMatroid v hv).exists_isBasis X (subset_univ _)
  let := Fintype.ofFinite I
  have hli : LinearIndependent k (fun i : I ↦ v i) := (column_indep v hv I).mp hi.indep
  have hr : range (fun i : I ↦ v i) = v '' I := range_domRestrict _ _
  rw [← hi.encard_eq_eRk, ← basis_span v hv hi, ← hr, finrank_span_eq_card hli,
    encard, ENat.card_eq_coe_fintype_card]

theorem column_loop (x : E) : (columnMatroid v hv).IsLoop x ↔ v x = 0 := by
  change x ∈ (columnMatroid v hv).closure ∅ ↔ _
  rw [column_closure]
  simp

theorem column_parallel (x y : {e // (columnMatroid v hv).IsNonloop e}) :
    Flat.parallelClass (columnMatroid v hv) x = Flat.parallelClass (columnMatroid v hv) y ↔
      Submodule.span k {v x.val} = Submodule.span k {v y.val} := by
  have h (a b : {e // (columnMatroid v hv).IsNonloop e}) :
      Flat.parallelClass (columnMatroid v hv) a = Flat.parallelClass (columnMatroid v hv) b ↔
        Submodule.span k {v a.val} ≤ Submodule.span k {v b.val} := by
    rw [Flat.parallelClass_eq_iff, column_closure, image_singleton,
      Submodule.span_le, singleton_subset_iff]
    rfl
  exact ⟨fun he ↦ le_antisymm ((h _ _).mp he) ((h _ _).mp he.symm),
    fun he ↦ (h _ _).mpr he.le⟩

variable (c : E → kˣ)

include hv in
omit [Finite E] in
theorem rescale_full : ∃ x, minor (c • v) x ≠ 0 := by
  obtain ⟨x, hx⟩ := hv
  exact ⟨x, (minor_ne_zero_iff _ _).mpr (((minor_ne_zero_iff v x).mp hx).units_smul (c ∘ x))⟩

theorem rescale_matroid : columnMatroid (c • v) (rescale_full v hv c) = columnMatroid v hv := by
  apply _root_.Matroid.ext_indep
  · rfl
  intro I _
  rw [column_indep, column_indep]
  exact LinearIndependent.units_smul_iff (fun i : I ↦ v i) (fun i : I ↦ c i)

omit [Finite E] in
theorem rescale_line (e : E) :
    Submodule.span k {(c • v) e} = Submodule.span k {v e} :=
  Submodule.span_singleton_smul_eq (c e).isUnit (v e)

omit [Finite E] in
theorem maximalMinors_rescale :
    maximalMinors (c • v) (rescale_full v hv c) = (maximalMinors v hv).rescale c := by
  ext x
  rw [maximalMinors_apply, PluckerCoordinates.rescale_apply, maximalMinors_apply, Units.coe_prod]
  exact Matrix.det_mul_column (fun i ↦ (c (x i) : k))
    (Matrix.of fun i j ↦ v (x i) j)

end Applications.Matroid.FieldPlucker
