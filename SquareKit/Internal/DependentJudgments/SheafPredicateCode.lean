import SquareKit.Internal.DependentJudgments.PredicateCode.Theory
import SquareKit.Internal.DependentJudgments.SheafTruncation
import SquareKit.SplitSheafPredicateCode

/-! Source predicate codes interpreted by the actual sheaf classifier. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def predicateCodeCapability (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base) :
    Internal.DependentJudgments.PredicateCode.Capability (structuralModel Base Fiber)
      (truncCapability Base Fiber) where
  codes := predicateCodes
  holds A c := holdsType A c.down
  collect A B := ⟨collectType A B⟩
  holds_proposition A c := holdsType_proposition A c.down
  holds_collect := holdsType_collect
end SquareKit.SplitSheaf
