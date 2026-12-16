module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Cauchy–Binet with one ordering per contributing subset -/

public section

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Function Equiv Finset Matrix
variable {R n E ι : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype E]
  (A : Matrix n E R) (B : Matrix E n R)

/-- Expand one determinant, retaining the order of the chosen columns. -/
private theorem ordered_expansion :
    det (A * B) = ∑ f : n → E, det (A.submatrix id f) * ∏ i, B (f i) i := by
  simp only [det_apply',mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_mul]
  simp only [prod_mul_distrib,submatrix_apply,id_eq,mul_assoc]

/-- Representatives must be injective, have distinct ranges, and cover
each nonzero maximal minor of A. Zero minors may be omitted. The order
chosen for each range is shared by both determinants. -/
theorem cauchy_binet [Fintype ι] (t : ι → n → E) (ht : ∀ i, Injective (t i))
    (hr : Injective fun i ↦ Set.range (t i))
    (hc : ∀ f : n → E, det (A.submatrix id f) ≠ 0 → ∃ i, Set.range f = Set.range (t i)) :
    det (A * B) = ∑ i, det (A.submatrix id (t i)) * det (B.submatrix (t i) id) := by
  classical
  let order : ι × Perm n → n → E := fun p ↦ t p.1 ∘ p.2
  have hi : Injective order := by
    rintro ⟨i,σ⟩ ⟨j,τ⟩ he
    change t i ∘ σ = t j ∘ τ at he
    have hij : i = j := hr ((σ.surjective.range_comp _).symm.trans
      ((congrArg Set.range he).trans (τ.surjective.range_comp _)))
    subst j
    have : σ = τ := Equiv.ext fun k ↦ ht i (congrFun he k)
    rw [this]
  rw [ordered_expansion]
  let term := fun f : n → E ↦ det (A.submatrix id f) * ∏ i, B (f i) i
  have hs : ∑ f, term f = ∑ f ∈ univ.image order, term f := by
    symm
    apply sum_subset (subset_univ _)
    intro f _ hf
    suffices hz : det (A.submatrix id f) = 0 by simp [term,hz]
    by_contra hn
    have hfi : Injective f := by
      intro i j he
      by_contra hne
      exact hn (det_zero_of_column_eq hne (by simp [he]))
    obtain ⟨i,he⟩ := hc f hn
    let σ : Perm n := ((Equiv.ofInjective f hfi).trans (Set.equivOfEq he)).trans
      (Equiv.ofInjective (t i) (ht i)).symm
    exact hf (mem_image.mpr ⟨(i,σ),mem_univ _,funext fun _ ↦
      Equiv.apply_ofInjective_symm (ht i) _⟩)
  rw [hs,sum_image hi.injOn,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [det_apply' (B.submatrix _ _),mul_sum]
  apply sum_congr rfl
  intro σ _
  change det ((A.submatrix id (t i)).submatrix id σ) * (∏ j, B (t i (σ j)) j) = _
  rw [det_permute']
  simp only [submatrix_apply,id_eq,mul_assoc,mul_left_comm]

end Applications.Matroid
