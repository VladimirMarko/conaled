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
