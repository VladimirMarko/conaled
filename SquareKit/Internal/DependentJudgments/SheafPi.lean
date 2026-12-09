import SquareKit.Internal.DependentJudgments.Pi.Theory
import SquareKit.Internal.DependentJudgments.SheafSigma
import SquareKit.Internal.DependentJudgments.SheafModel
import SquareKit.SplitSheafPi

/-! Dependent-function source rules interpreted by actual sheaf families. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def piCapability (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base) :
    Internal.DependentJudgments.Pi.Capability (structuralModel Base Fiber) where
  pi := SplitSheafPi.pi
  lam A _ t := ⟨SplitSheafPi.lam A t.down⟩
  unlam A _ t := ⟨SplitSheafPi.unlam A t.down⟩
  beta A _ t := ULift.ext (SplitSheafPi.beta A t.down)
  eta A _ t := ULift.ext (SplitSheafPi.eta A t.down)
def piStable (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base) :
    Internal.DependentJudgments.Pi.Stable (structuralModel Base Fiber) where
  toCapability := piCapability Base Fiber
  pi_sub A B σ := SplitSheafPi.substitution A B σ.down
  lam_sub A B t σ := by
    apply HEq.symm
    apply (heq_of_eq (congrArg ULift.up (SplitSheafPi.lam_substitution A t.down σ.down).symm)).trans
    exact ulift_transport_heq _ _
end SquareKit.SplitSheaf
