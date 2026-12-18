import Applications.AD.Rectangle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Applications.Incremental.Arithmetic

/-! Nonzero, tangent and irreversible edits. -/
noncomputable section
namespace Examples.IndependentScale
open scoped ContDiff
open CategoryTheory Applications.AD Rectangle
open SquareKit.SmoothAlgebra

example (s t : ℝ) : Edit.changeScale ℝ s t ⋙ Edit.action t (DMap.ofSmooth Real.exp Real.contDiff_exp) =
    Edit.action (s*t) (DMap.ofSmooth Real.exp Real.contDiff_exp) ⋙ Edit.changeScale ℝ s t :=
  Edit.natural _ _ _

example (t : ℝ) (ht : t ≠ 0) (x y z : Edit.Space ℝ t) (a : x ⟶ y) (b : y ⟶ z) :
    a ≫ b = (Edit.pair ht x z).symm () := ((Edit.pair ht x z).symm_apply_apply (a ≫ b)).symm

example (x : Edit.Space ℝ 0) (a b : x ⟶ x) :
    Edit.loops x (a ≫ b) = Edit.delta a + Edit.delta b := Edit.loops_comp x a b

theorem product :
    mixed (f := fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.mul contDiff_snd)
      2 3 (1,2) (1,0) (0,1) (1,0) = 6 := by
  rw [corners _ (by norm_num) (by norm_num)]
  norm_num

theorem product_probe :
    mixed multiplication.property 0 0 ![1,2] ![1,0] ![0,1] ![1,0] = 3 := by
  rw [probe]
  let z := MixedEvaluation.pack ![(1:ℝ),2] ![1,0] ![0,1] ![1,0]
  change DualTower.top (DualTower.run 2 multiplication z) = _
  have h : DualTower.run 2 multiplication z = z 0 * z 1 := by
    exact @Structure.multiplication (DualNumber (DualNumber ℝ)) _ _
      (@DualExtension.smoothStructure (DualNumber ℝ) _ _ DualExtension.smoothStructure) z
  rw [h]
  change ((z 0 * z 1).snd.snd) = 3
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_add,smul_eq_mul,op_smul_eq_mul]
  norm_num [z, MixedEvaluation.pack, TrivSqZeroExt.fst, TrivSqZeroExt.snd]

theorem exponential (x : ℝ) :
    mixed Real.contDiff_exp 0 0 x 1 1 1 = Real.exp x + Real.exp x := by
  rw [both_zero]
  have e : fderiv ℝ Real.exp = fun y => Real.exp y • (1 : ℝ →L[ℝ] ℝ) := by
    funext y
    rw [(Real.hasDerivAt_exp y).hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  have hd := ((Real.hasDerivAt_exp x).hasFDerivAt.smul_const (1 : ℝ →L[ℝ] ℝ)).fderiv
  unfold SecondOrder.second
  rw [e, hd]
  simp

example : ContinuousAt (fun p : ℝ × ℝ × ℝ => step Real.contDiff_exp p.1 p.2) (0,0,1) :=
  joint _ _ _

open Incremental

/-- Monotone counter updates act on a retained input. The next update
cannot lower the counter even though the boundary equation always holds. -/
def count : Incremental.Map (additive ℕ) (additive ℕ) := ident _

theorem no_reverse (x : ℕ) :
    count.Regular ∧ ∀ d : ℕ,
      let r := Stateful.ofMap count
      r.observe (r.replay (r.init x) [1,d]) ≠ x := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro d
  dsimp only
  rw [show (Stateful.ofMap count).observe
        ((Stateful.ofMap count).replay ((Stateful.ofMap count).init x) [1,d]) = _ from
        (Stateful.ofMap_laws count).replay x _ rfl [1,d]]
  change x + 1 + d ≠ x
  omega

end Examples.IndependentScale
