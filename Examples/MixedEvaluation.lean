import Applications.AD.MixedEvaluation

/-! Mixed responses of independent and repeated inputs. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MixedEvaluation
open Orbifolds.MixedProbe Applications.AD.MixedEvaluation SquareKit.SmoothAlgebra
open Applications.AD.SecondOrder

attribute [local instance] DualExtension.smoothStructure

private def square : Operation 1 := substitute multiplication (fun _ => projection 0)

private theorem square_eval (z : Fin 1 → W) : augmentation.eval z square = z 0 * z 0 := by
  rw [square,compose]
  simp only [augmentation.agrees, Structure.projection, Structure.multiplication]

example : (augmentation.eval (fun _ => first + Orbifolds.MixedProbe.second) square).snd.snd = 2 := by
  rw [square_eval,mixed_mul]
  norm_num [first,Orbifolds.MixedProbe.second]

/-- At x=3 the Hessian contributes 2 and the transported mixed input contributes 12. -/
example : twice square.val square.property
    (((fun _ => 3),(fun _ => 1)),((fun _ => 1),(fun _ => 2))) = ((9,6),(6,14)) := by
  rw [← tangent,square_eval]
  change ((3*3,3*1+1*3),(3*1+1*3,(3*2+1*1)+(1*1+2*3))) =
    (((9 : ℝ),(6 : ℝ)),((6 : ℝ),(14 : ℝ)))
  norm_num

example : (augmentation.eval ![first,Orbifolds.MixedProbe.second] multiplication).snd.snd = 1 := by
  rw [augmentation.agrees,Structure.multiplication,mixed_mul]
  norm_num [first,Orbifolds.MixedProbe.second]

example (c : ℝ) : (augmentation.eval Fin.elim0 (constant 0 c)).snd.snd = 0 := by
  rw [augmentation.agrees,Structure.constant]
  rfl

end Examples.MixedEvaluation
