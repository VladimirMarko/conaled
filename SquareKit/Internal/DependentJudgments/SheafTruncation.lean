import SquareKit.Internal.DependentJudgments.Truncation.Theory
import SquareKit.Internal.DependentJudgments.SheafPi
import SquareKit.SplitSheafTruncation

/-! The truncation source capability uses the sheaf local-image eliminator. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def truncCapability (Base : Sheaf J (Type w)) (Fiber : Ty Base) :
    Internal.DependentJudgments.Truncation.Capability (structuralModel Base Fiber) where
  proposition := IsProposition
  trunc := trunc
  trunc_proposition := trunc_proposition
  intro A := ⟨truncIntro A⟩
  intro_over A := ULift.ext (truncIntro_projection A)
  eliminate A B hB t := ⟨truncRec A B hB t.down⟩
  beta A B hB t := by
    have hh := truncRec_beta A B hB t.down
    apply heq_of_eq
    exact ULift.ext (eq_of_heq hh)
end SquareKit.SplitSheaf
