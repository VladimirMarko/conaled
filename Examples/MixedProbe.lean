import Applications.Orbifolds.MixedProbe

/-! The axes agree on a nonzero mixed product and zero. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MixedProbe
open CategoryTheory Orbifolds.FormalTangents Orbifolds.MixedProbe

example : first ^ 2 = 0 ∧ second ^ 2 = 0 := by
  simp [first,second,pow_two,TrivSqZeroExt.inl_mul_inl]

private theorem product : first * second = mixed 1 := by
  simp only [first,second,mixed,DualNumber.eps,TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_one]

private theorem nonzero : first * second ≠ 0 := by
  rw [product]
  exact fun e => one_ne_zero (α := ℝ) (congrArg (fun z : W => z.snd.snd) e)

example : (first + second)^2 = mixed 2 ∧ forget ((first + second)^2) = 0 := by
  have h : (first + second)^2 = mixed 2 := by
    simp only [pow_two,add_mul,mul_add,mul_comm second first,product]
    simp [first,second,TrivSqZeroExt.inl_mul_inl,mixed,add_smul,show (2 : ℝ) = 1+1 by norm_num]
  exact ⟨h,by rw [h]; rfl⟩

example : leftAxis (forget first) = DualNumber.eps ∧
    rightAxis (forget first) = 0 ∧ leftAxis (forget second) = 0 ∧
    rightAxis (forget second) = DualNumber.eps := by
  simp only [leftAxis,rightAxis,TrivSqZeroExt.ext_iff,TrivSqZeroExt.fst_map,
    TrivSqZeroExt.snd_map]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : ∃ x y : chart ⟶ line, x ≠ y ∧
    change (LinearMap.fst ℝ ℝ ℝ) ≫ includeAxes ≫ x =
      change (LinearMap.fst ℝ ℝ ℝ) ≫ includeAxes ≫ y ∧
    change (LinearMap.snd ℝ ℝ ℝ) ≫ includeAxes ≫ x =
      change (LinearMap.snd ℝ ℝ ℝ) ≫ includeAxes ≫ y := by
  refine ⟨read.symm (first * second),read.symm 0,
    fun h => nonzero (read.symm.injective h),(restrictions _ _).mpr ?_⟩
  apply (value _).injective
  rw [restrict_axes,restrict_axes,Equiv.apply_symm_apply,Equiv.apply_symm_apply,product]
  rfl

end Examples.MixedProbe
