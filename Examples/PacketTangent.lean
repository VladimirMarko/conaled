import Examples.PacketScale
import Examples.TangentStages

/-! Test the same update at the second tangent stage and after projection. -/
noncomputable section
namespace PacketScale
open Orbifolds Orbifolds.ProbeTangent Examples.TangentStages
open Applications.AD.Rectangle
open SquareKit SmoothAlgebra
attribute [local instance] DualExtension.smoothStructure

/-- One more tangent step, using the old dual number as scalar. -/
def twice (z : MixedProbe.W) : MixedProbe.W :=
  let r := output .tangent z.fst z.snd
  ⟨r.1,r.2⟩

theorem twice_eq (z : MixedProbe.W) : twice z = z*z*z := by
  rw [twice,pair]
  apply TrivSqZeroExt.ext
  · rfl
  · change (Applications.AD.ScaledCompiler.Mode.tangent.product (z.fst*z.fst) z.fst
      (Applications.AD.ScaledCompiler.Mode.tangent.product z.fst z.fst z.snd z.snd) z.snd) = _
    simp only [Applications.AD.ScaledCompiler.Mode.product,TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mul,smul_eq_mul,op_smul_eq_mul]

theorem stage (z : MixedProbe.W) :
    twice z = (Orbifolds.TangentStages.tangent.map (Orbifolds.TangentStages.tangent.map cube)).hom.app real z := twice_eq z

theorem analytic (z : MixedProbe.W) :
    (twice z).snd.snd = Applications.AD.Rectangle.mixed smooth 0 0
      z.fst.fst z.fst.snd z.snd.fst z.snd.snd := by
  rw [stage,Examples.TangentStages.mixed,repeated]

theorem projects (z : MixedProbe.W) :
    MixedProbe.forget (twice z) =
      MixedProbe.forget z * MixedProbe.forget z * MixedProbe.forget z := by
  rw [twice_eq,map_mul,map_mul]

def vertical (w : ℝ) := VerticalFamilies.assemble
  (Examples.VerticalFamilies.pairAt 1 w) (SmoothAlgebra.generator 0)

theorem lost :
    ¬ ∃ recover : MixedProbe.Axes → ℝ, ∀ w,
      recover (MixedProbe.forget (twice (vertical w))) = (twice (vertical w)).snd.snd := by
  rintro ⟨f,h⟩
  have eq : MixedProbe.forget (vertical 0) = MixedProbe.forget (vertical 1) :=
    (Examples.VerticalFamilies.collision 1).2
  have he := (h 0).symm
  rw [projects,eq,← projects,h] at he
  rw [analytic,analytic,repeated,repeated] at he
  simp only [vertical,Examples.VerticalFamilies.coefficient,TrivSqZeroExt.fst,TrivSqZeroExt.snd] at he
  norm_num at he


open DeferredFold

/-- Even at a pause between successive cubes the axes can be computed
without choosing any mixed coefficient. -/
theorem iterate_axes (t : Machine Unit MixedProbe.W) (ns : List Nat) :
    Sum.map MixedProbe.forget (project MixedProbe.forget)
      (resume (fun z _ => twice z) t ns) =
    resume (fun z _ => z*z*z) (project MixedProbe.forget t) ns :=
  DeferredFold.transport _ _ _ (fun z _ => projects z) _ _

end PacketScale
end
