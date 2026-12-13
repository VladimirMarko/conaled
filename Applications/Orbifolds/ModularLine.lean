import Applications.Orbifolds.Equivariant
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic.Ring

/-! The standard lattice at τ has periods (τ,1). Multiplication by the Möbius
denominator takes periods at gτ back to periods at τ. The forward action on
the complex line uses the inverse linear map. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Matrix UpperHalfPlane CategoryTheory
open scoped MatrixGroups
namespace Orbifolds.ModularLine

variable (g h : SL(2, ℤ)) (τ : ℍ)

/-- Pull back the line from gτ to τ. -/
def pull : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (denom g τ) (denom_ne_zero g τ)

theorem pull_apply (z : ℂ) : pull g τ z = denom g τ * z := rfl

@[simp] theorem pull_one (z : ℂ) : pull 1 τ z = z := by
  simp [pull_apply]

theorem pull_mul (z : ℂ) : pull (g * h) τ z = pull h τ (pull g (h • τ) z) := by
  have cocycle : denom (g * h : SL(2, ℤ)) τ = denom g ↑(h • τ) * denom h τ := by
    simpa [σ] using denom_cocycle_σ g h τ
  rw [pull_apply, cocycle, pull_apply, pull_apply, mul_comm _ (denom h τ), mul_assoc]

theorem pull_inv (z : ℂ) : pull g⁻¹ (g • τ) z = (pull g τ).symm z := by
  apply (pull g τ).injective
  rw [← pull_mul, inv_mul_cancel, pull_one, LinearEquiv.apply_symm_apply]

/-- The actual period map on integer row vectors. -/
def period : (Fin 2 → ℤ) →ₗ[ℤ] ℂ where
  toFun v := v 0 * (τ : ℂ) + v 1
  map_add' v w := by simp only [Pi.add_apply, Int.cast_add]; ring
  map_smul' n v := by simp [zsmul_eq_mul]; ring

theorem period_injective : Function.Injective (period τ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (v 0 : ℂ) * (τ : ℂ) + v 1 = 0 at hv
  have hi := congrArg Complex.im hv
  have h : v 0 = 0 := by simpa [τ.im_ne_zero] using hi
  have k : v 1 = 0 := by simpa [h] using hv
  funext i
  fin_cases i
  · exact h
  · exact k

/-- The integral change of coordinates is right multiplication by g.
The inverse comes from the inverse matrix over the integers. -/
def coordinates : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := v ᵥ* g.val
  invFun v := v ᵥ* (g⁻¹).val
  left_inv v := by
    dsimp only
    rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
    simp
  right_inv v := by
    dsimp only
    rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp
  map_add' _ _ := add_vecMul _ _ _
  map_smul' _ _ := smul_vecMul _ _ _

theorem pull_period (v : Fin 2 → ℤ) :
    pull g τ (period (g • τ) v) = period τ (coordinates g v) := by
  have num_eq : denom g τ * ↑(g • τ) = ((g 0 0 : ℤ) : ℂ) * τ + g 0 1 := by
    rw [ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp), mul_div_cancel₀ _ (denom_ne_zero _ _)]
    rfl
  change denom g τ * ((v 0 : ℂ) * ↑(g • τ) + v 1) =
    (((v ᵥ* g.val) 0 : ℤ) : ℂ) * τ + (v ᵥ* g.val) 1
  rw [mul_add, mul_left_comm, num_eq, ModularGroup.denom_apply]
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  ring

/-- Pullback identifies the two integral period lattices. -/
theorem mem_lattice_iff (z : ℂ) :
    pull g τ z ∈ LinearMap.range (period τ) ↔ z ∈ LinearMap.range (period (g • τ)) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := (coordinates g).surjective v
    exact ⟨w, (pull g τ).injective ((pull_period g τ w).trans hv)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨coordinates g v, (pull_period g τ v).symm⟩

/-- The total space has the fiber action inverse to the pullback. -/
@[ext] structure Point where
  base : ℍ
  fiber : ℂ

instance : MulAction SL(2, ℤ) Point where
  smul a p := ⟨a • p.base, (pull a p.base).symm p.fiber⟩
  one_smul p := by
    change Point.mk ((1 : SL(2, ℤ)) • p.base) ((pull 1 p.base).symm p.fiber) = p
    apply Point.ext
    · exact one_smul SL(2, ℤ) p.base
    · exact (LinearEquiv.symm_apply_eq _).mpr (pull_one _ _).symm
  mul_smul a b p := by
    apply Point.ext
    · exact mul_smul a b p.base
    · change (pull (a * b) p.base).symm p.fiber =
        (pull a (b • p.base)).symm ((pull b p.base).symm p.fiber)
      rw [LinearEquiv.symm_apply_eq, pull_mul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]

@[simp] theorem smul_base (p : Point) : (g • p).base = g • p.base := rfl

theorem smul_fiber (p : Point) : (g • p).fiber = (pull g p.base).symm p.fiber := rfl

theorem smul_fiber_eq_div (p : Point) :
    (g • p).fiber = p.fiber / denom g p.base := by
  rw [smul_fiber, LinearEquiv.symm_apply_eq, pull_apply,
    mul_div_cancel₀ _ (denom_ne_zero _ _)]

/-- A period carried forward has the inverse change of integral coordinates. -/
theorem smul_period (v : Fin 2 → ℤ) :
    (g • Point.mk τ (period τ v)).fiber = period (g • τ) ((coordinates g).symm v) := by
  change (pull g τ).symm (period τ v) = _
  rw [LinearEquiv.symm_apply_eq, pull_period, LinearEquiv.apply_symm_apply]

/-- The projection retains the entire matrix label even when it acts trivially
on the base. -/
def projection : ActionCategory SL(2, ℤ) Point ⥤ ActionCategory SL(2, ℤ) ℍ :=
  actionFunctor (MonoidHom.id _) Point.base smul_base

/-- A lift of an arrow to two specified points exists exactly when the
target vector pulls back to the source vector, and is then unique. -/
def liftEquiv (p q : ActionCategory SL(2, ℤ) Point) :
    (p ⟶ q) ≃ {f : projection.obj p ⟶ projection.obj q //
      pull f.hom p.back.base q.back.fiber = p.back.fiber} where
  toFun f := ⟨projection.map f, by
    have hf : (show SL(2, ℤ) from f.hom) • p.back = q.back := f.map_val
    change pull f.hom p.back.base q.back.fiber = p.back.fiber
    rw [← hf, smul_fiber, LinearEquiv.apply_symm_apply]⟩
  invFun f := Functor.Elements.homMk f.val.hom (by
    change (show SL(2, ℤ) from f.val.hom) • p.back = q.back
    apply Point.ext
    · exact f.val.map_val
    · exact (LinearEquiv.symm_apply_eq _).mpr f.property.symm)
  left_inv _ := by apply Functor.Elements.Hom.ext; rfl
  right_inv _ := by apply Subtype.ext; apply Functor.Elements.Hom.ext; rfl

theorem pull_neg_one (z : ℂ) : pull (-1) τ z = -z := by
  rw [pull_apply, ModularGroup.denom_apply]
  simp

theorem central_action (p : Point) :
    (-1 : SL(2, ℤ)) • p = ⟨p.base, -p.fiber⟩ := by
  apply Point.ext
  · rw [smul_base, ModularGroup.SL_neg_smul, one_smul]
  · rw [smul_fiber, LinearEquiv.symm_apply_eq, pull_neg_one, neg_neg]

/-- The central isotropy arrow of the upper half-plane. -/
def centralLoop : (τ : ActionCategory SL(2, ℤ) ℍ) ⟶ (τ : ActionCategory SL(2, ℤ) ℍ) :=
  Functor.Elements.homMk (-1 : SL(2, ℤ)) (by
    change (-1 : SL(2, ℤ)) • τ = τ
    rw [ModularGroup.SL_neg_smul, one_smul])

theorem centralLoop_ne_id : centralLoop τ ≠ 𝟙 _ := by
  intro h
  have he := congrArg (fun f => pull f.hom τ 1) h
  change pull (-1) τ 1 = pull 1 τ 1 at he
  rw [pull_neg_one, pull_one] at he
  norm_num at he

/-- Recover the action of the central loop on every fiber via the
comparison. In particular the lift from 1 ends at -1. -/
theorem centralLoop_lifts_iff (z w : ℂ) :
    (∃ f : (Point.mk τ z : ActionCategory SL(2, ℤ) Point) ⟶
        (Point.mk τ w : ActionCategory SL(2, ℤ) Point), projection.map f = centralLoop τ) ↔
      w = -z := by
  constructor
  · rintro ⟨f, hf⟩
    have he : pull (projection.map f).hom τ w = z := (liftEquiv _ _ f).property
    rw [hf] at he
    change pull (-1) τ w = z at he
    rw [pull_neg_one] at he
    exact neg_eq_iff_eq_neg.mp he
  · rintro rfl
    refine ⟨(liftEquiv _ _).symm ⟨centralLoop τ, ?_⟩, rfl⟩
    change pull (-1) τ (-z) = z
    rw [pull_neg_one, neg_neg]

example : ¬ ∃ f : (Point.mk τ 1 : ActionCategory SL(2, ℤ) Point) ⟶
    (Point.mk τ 1 : ActionCategory SL(2, ℤ) Point), projection.map f = centralLoop τ := by
  rw [centralLoop_lifts_iff]
  norm_num

/-- S exchanges the two periods and changes the sign of the first. -/
example (m n : ℤ) :
    pull ModularGroup.S τ (period (ModularGroup.S • τ) ![m, n]) = period τ ![n, -m] := by
  rw [pull_period]
  congr 1
  funext i
  fin_cases i <;> simp [coordinates, ModularGroup.S]

end Orbifolds.ModularLine
