import SquareKit.Internal.DependentJudgments.Proposition.Stability
import SquareKit.Internal.DependentJudgments.SheafPredicateCode
import SquareKit.Internal.DependentJudgments.Proposition.Authoring
import SquareKit.SplitSheafIsProposition

/-! The sheaf interpreter supplies the source proposition bridge. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def propositionCapability (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base) :
    Internal.DependentJudgments.Proposition.Capability (structuralModel Base Fiber)
      (piCapability Base Fiber) (truncCapability Base Fiber) where
  witness A hA := ⟨propositionWitness A hA⟩
  recognize A t := proposition_recognize A t.down
  pi_proposition A B hB := pi_proposition A B hB
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def propositionStable (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base) :
    Internal.DependentJudgments.Proposition.Stable (structuralModel Base Fiber)
      (piStable Base Fiber) (truncStable Base Fiber) where
  toCapability := propositionCapability Base Fiber
  witness_sub A hA σ := by
    apply (ulift_transport_heq (propositionType_sub A σ.down)
      (tmSub (propositionWitness A hA) σ.down)).symm.trans
    exact heq_of_eq (congrArg ULift.up (propositionWitness_sub A hA σ.down))
end SquareKit.SplitSheaf
