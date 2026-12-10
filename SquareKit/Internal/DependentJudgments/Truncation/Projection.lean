import SquareKit.Internal.DependentJudgments.Truncation.Reindexing

/-! Source projection preservation for truncation and decoded predicate families. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Truncation.Reindexing
/-- The base projection certificate is retained by the stable theory. -/
def introOverDerivation : Derivation theory (List.ofFn Truncation.introOverRule.premise)
    Truncation.introOverRule.conclusion := retain.transport Truncation.introOverDerivation

/-- The existing naturality square is available alongside projection preservation. -/
def introSubDerivation : Derivation theory (List.ofFn introSubRule.premise)
    introSubRule.conclusion := by
  simpa only [theory, rule] using
    (RuleInterpretation.axiomDerivation theory (.inr .introSub))
end Truncation.Reindexing

end SquareKit.Internal.DependentJudgments
