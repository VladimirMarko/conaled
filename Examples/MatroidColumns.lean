import Applications.Matroid.ProjectiveColumns

/-! # A spanning configuration missing the diagonal line -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Examples.MatroidColumns
open Set Applications.Matroid Applications.Matroid.FieldPlucker

def columns : Fin 4 → Fin 2 → ℚ := ![![0,0], ![1,0], ![2,0], ![0,1]]

theorem full : ∃ x, minor columns x ≠ 0 := by
  refine ⟨![1,3], ?_⟩
  change Matrix.det (Matrix.of (fun i j : Fin 2 ↦ columns (![1,3] i) j)) ≠ 0
  rw [Matrix.det_fin_two]
  norm_num [columns]

abbrev configuration := columnMatroid columns full

example : configuration.IsLoop 0 :=
  (column_loop columns full 0).mpr (by funext i; fin_cases i <;> rfl)

private theorem positive (i : Fin 4) (h : i ≠ 0) : configuration.IsNonloop i := by
  refine ⟨mt (column_loop columns full i).mp ?_, mem_univ _⟩
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  fin_cases i <;> norm_num [columns] at *

def first : {i // configuration.IsNonloop i} := ⟨1, positive 1 (by decide)⟩
def twice : {i // configuration.IsNonloop i} := ⟨2, positive 2 (by decide)⟩

theorem parallel :
    Flat.parallelClass configuration first = Flat.parallelClass configuration twice := by
  rw [column_parallel]
  have h : columns twice.val = (2 : ℚ) • columns first.val := by
    funext i
    fin_cases i <;> norm_num [columns, first, twice]
  rw [h, Submodule.span_singleton_smul_eq (by norm_num : IsUnit (2 : ℚ))]

example : (projectiveEquiv columns full (Flat.parallelClass configuration twice)).val =
    Submodule.span ℚ {columns 1} := by
  rw [← parallel, projectiveEquiv_class]
  rfl

example : configuration.eRk univ = 2 := by
  rw [column_rank, image_univ, span_columns columns full]
  simp

def diagonal := Submodule.span ℚ {(![1,1] : Fin 2 → ℚ)}

theorem diagonal_ne_bot : diagonal ≠ ⊥ := by
  rw [diagonal, Ne, Submodule.span_singleton_eq_bot]
  intro h
  norm_num at *

theorem diagonal_only_zero (i : Fin 4) (h : columns i ∈ diagonal) : columns i = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have he := congrFun hc 0
  have hf := congrFun hc 1
  fin_cases i
  · funext j; fin_cases j <;> rfl
  all_goals norm_num [columns] at he hf; linarith

theorem diagonal_missing : diagonal ∉ Generated columns := by
  rintro ⟨X, hx⟩
  apply diagonal_ne_bot
  rw [← hx, columnSpan, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  change columns i ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ))
  rw [Submodule.mem_bot]
  apply diagonal_only_zero
  rw [← hx]
  exact Submodule.subset_span (mem_image_of_mem _ hi)

example : diagonal ∉ Points columns := by
  rintro ⟨i, hi⟩
  exact i.property (diagonal_only_zero _ (by rw [← hi]; exact Submodule.subset_span rfl))

def scale (i : Fin 4) : ℚˣ := if i = 1 then -1 else 1

example : columnMatroid (scale • columns) (rescale_full columns full scale) = configuration :=
  rescale_matroid _ _ _

example : Submodule.span ℚ {(scale • columns) 1} = Submodule.span ℚ {columns 1} :=
  rescale_line columns scale 1

def zeros : Bool → Fin 0 → ℚ := fun _ _ ↦ 0

theorem zero_full : ∃ x, minor zeros x ≠ 0 :=
  ⟨Fin.elim0, by rw [minor_ne_zero_iff]; exact linearIndependent_empty_type⟩

example : (columnMatroid zeros zero_full).closure ∅ = univ := by
  ext i
  rw [column_closure]
  exact iff_of_true (by rw [Subsingleton.elim (zeros i) 0]; exact zero_mem _) (mem_univ _)

theorem not_global :
    ¬ (maximalMinors (scale • columns) (rescale_full columns full scale)).ScalarEquivalent
      (maximalMinors columns full) := by
  rw [maximalMinors_rescale columns full scale]
  rintro ⟨u, hu⟩
  have h (x : Fin 2 → Fin 4) := congrArg (fun p : PluckerCoordinates ℚ (Fin 4) 2 ↦ p x) hu
  have h1 := h ![1,3]
  have h2 := h ![2,3]
  have minor_formula (x : Fin 2 → Fin 4) :
      minor columns x = columns (x 0) 0 * columns (x 1) 1 -
        columns (x 0) 1 * columns (x 1) 0 :=
    Matrix.det_fin_two (Matrix.of fun i j ↦ columns (x i) j)
  norm_num [PluckerCoordinates.rescale_apply, PluckerCoordinates.scale_apply,
    Fin.prod_univ_two, scale, minor_formula] at h1 h2
  norm_num [columns] at h1 h2
  rw [h2] at h1
  norm_num at h1

example : (generatedIso columns full ⊤).val = ⊤ := by
  change columnSpan columns (Flat.carrier configuration ⊤) = _
  rw [Flat.carrier_top]
  change columnSpan columns univ = _
  rw [columnSpan, image_univ, span_columns columns full]

end Examples.MatroidColumns
