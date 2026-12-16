import Applications.Matroid.Chirotope

/-! # Global sign, reorientation and ordered extension -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidChirotope
open Applications.Matroid FieldPlucker Coefficients.SignTract Set

/-- Two parallel columns and a loop. -/
def line : Fin 3 → Fin 1 → ℚ := ![![1],![1],![0]]
def reversed (e : Fin 3) (i : Fin 1) := -line e i
def reoriented : Fin 3 → Fin 1 → ℚ := ![![1],![-1],![0]]

theorem minor_one (v : Fin 3 → Fin 1 → ℚ) (b : Fin 1 → Fin 3) : minor v b = v (b 0) 0 := by
  change (Matrix.of (fun i j ↦ v (b i) j)).det = _
  rw [Matrix.det_fin_one]
  rfl

theorem full : ∃ b, minor line b ≠ 0 := ⟨![0],by rw [minor_one]; decide⟩
theorem reversed_full : ∃ b, minor reversed b ≠ 0 := ⟨![0],by rw [minor_one]; decide⟩
theorem reoriented_full : ∃ b, minor reoriented b ≠ 0 := ⟨![0],by rw [minor_one]; decide⟩

/-- Multiplying the only row by −1 changes the raw sign but cancels
in every replacement ratio. -/
theorem global_sign :
    signMap ℚ (minor line ![0]) ≠ signMap ℚ (minor reversed ![0]) ∧
    projectiveChirotope line full = projectiveChirotope reversed reversed_full := by
  constructor
  · simp [minor_one,reversed,line,signMap_apply]
  rw [projectiveChirotope_eq_iff_replacements]
  simp [replacementChart,minor_one,reversed]

theorem native_unchanged : columnMatroid line full = columnMatroid reoriented reoriented_full := by
  refine Matroid.ext_isBase (M₁ := columnMatroid line full) (M₂ := columnMatroid reoriented reoriented_full)
    (by simp [columnMatroid]) ?_
  intro B _
  simp only [columnMatroid,PluckerCoordinates.native_isBase,PluckerCoordinates.IsBase,
    maximalMinors_apply,minor_one]
  apply exists_congr
  intro b
  generalize b 0 = e
  fin_cases e <;> simp [line,reoriented]

theorem changed_signs :
    projectiveChirotope line full ≠ projectiveChirotope reoriented reoriented_full ∧
    IsSignedCircuit line ≠ IsSignedCircuit reoriented ∧
    signFamily (rowSpace line) ≠ signFamily (rowSpace reoriented) := by
  have hn : projectiveChirotope line full ≠ projectiveChirotope reoriented reoriented_full := by
    intro he
    have hr := ((projectiveChirotope_eq_iff_replacements full reoriented_full).mp he).2
      ![0] (by rw [minor_one]; decide) 0 1
    simp [replacementChart,minor_one,line,reoriented,signMap_apply] at hr
  exact ⟨hn,mt (projectiveChirotope_eq_iff_signed_circuits full reoriented_full).mpr hn,
    mt (projectiveChirotope_eq_iff_row_signs full reoriented_full).mpr hn⟩

theorem real_extension :
    IsSignedCircuit (fun e i ↦ (line e i : ℝ)) = IsSignedCircuit line ∧
    signFamily (rowSpace (fun e i ↦ (line e i : ℝ))) = signFamily (rowSpace line) :=
  ⟨signed_circuits_map full (Rat.castHom ℝ) Rat.cast_strictMono,
    row_signs_map full (Rat.castHom ℝ) Rat.cast_strictMono⟩

theorem empty_rank (v : Fin 2 → Fin 0 → ℚ) (hv : ∃ b, minor v b ≠ 0)
    (u : Fin 2 → Fin 0 → ℝ) (hu : ∃ b, minor u b ≠ 0) :
    IsSignedCircuit v = IsSignedCircuit u := by
  rw [← projectiveChirotope_eq_iff_signed_circuits hv hu,projectiveChirotope,projectiveChirotope,
    StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.mk_eq_mk]
  exact PluckerCoordinates.rank_zero_scalarEquivalent _ _

def axes (e i : Fin 2) : ℚ := if e = i then 1 else 0

theorem axes_full : ∃ b, minor axes b ≠ 0 := by
  refine ⟨id,?_⟩
  change (Matrix.of (fun i j : Fin 2 ↦ axes i j)).det ≠ 0
  rw [Matrix.det_fin_two]
  simp [axes]

/-- Both labels are coloops. Repeating either one still gives zero. -/
theorem full_rank (i : Fin 2) :
    (maximalMinors axes axes_full).map (signMap ℚ) ![i,i] = 0 ∧
    ¬ ∃ X, IsSignedCircuit axes X := by
  constructor
  · exact ((maximalMinors axes axes_full).map (signMap ℚ)).repeated _ 0 1 (by decide) rfl
  rintro ⟨_,x,hx,_⟩
  have hz : dependencySpace axes = ⊥ := by
    rw [← Submodule.finrank_eq_zero,dependencySpace_finrank axes axes_full]
    simp
  exact hx.ne_zero (by simpa [hz] using hx.1)

end Examples.MatroidChirotope
