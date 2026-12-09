import SquareKit.Internal.DependentJudgments.PredicateCode.Stability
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

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Base : Sheaf J (Type (max u v))) (Fiber : Ty Base)
def predicateCodeStable : Internal.DependentJudgments.PredicateCode.Stable (structuralModel Base Fiber)
    (truncCapability Base Fiber) where
  toCapability := predicateCodeCapability Base Fiber
  codes_sub A σ := SheafPredicateCode.predicateFamily_substitution A σ.down
  holds_sub A c σ c' h := by
    have hc : c'.down = SheafPredicateCode.substitute A c.down σ.down := by
      have hu := ulift_transport_heq
        (SheafPredicateCode.predicateFamily_substitution A σ.down) (tmSub c.down σ.down)
      exact congrArg ULift.down (eq_of_heq (h.trans hu.symm))
    change tySub (holdsType A c.down) (lift A σ.down) = holdsType (tySub A σ.down) c'.down
    rw [hc]
    exact holdsType_sub A c.down σ.down
  collect_sub A B σ := by
    change HEq (ULift.up (tmSub (collectType A B) σ.down))
      (ULift.up (collectType (tySub A σ.down) (tySub B (lift A σ.down))))
    have h := collectType_sub A B σ.down
    exact (ulift_transport_heq (SheafPredicateCode.predicateFamily_substitution A σ.down)
      (tmSub (collectType A B) σ.down)).symm.trans (heq_of_eq (congrArg ULift.up h))
end SquareKit.SplitSheaf
