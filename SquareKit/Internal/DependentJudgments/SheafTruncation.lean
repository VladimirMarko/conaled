import SquareKit.Internal.DependentJudgments.Truncation.Stability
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

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Base : Sheaf J (Type w)) (Fiber : Ty Base)
theorem truncComparison_eq {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (σ : Δ ⟶ Γ) :
    (Internal.DependentJudgments.Truncation.comparison (structuralModel Base Fiber)
      (truncCapability Base Fiber) A ⟨σ⟩ (trunc_sub A σ)).down = truncMap A σ := by
  ext U x
  apply proposition_projection (trunc A) (trunc_proposition A) U
  have h := Internal.DependentJudgments.Truncation.comparison_projection (structuralModel Base Fiber)
    (truncCapability Base Fiber) A ⟨σ⟩ (trunc_sub A σ)
  have hp := congrArg ULift.down h
  exact congrArg (fun k => k.hom.app U x) hp

def truncStable : Internal.DependentJudgments.Truncation.Stable (structuralModel Base Fiber) where
  toCapability := truncCapability Base Fiber
  proposition_sub A hA σ := proposition_sub A hA σ.down
  trunc_sub A σ := trunc_sub A σ.down
  intro_sub A σ := by
    apply ULift.ext
    change truncIntro (tySub A σ.down) ≫
      (Internal.DependentJudgments.Truncation.comparison (structuralModel Base Fiber)
        (truncCapability Base Fiber) A σ (trunc_sub A σ.down)).down =
      lift A σ.down ≫ truncIntro A
    erw [truncComparison_eq Base Fiber A σ.down]
    exact truncIntro_natural A σ.down
  eliminate_sub A B hB t σ t' _ := by
    have he := Internal.DependentJudgments.Truncation.eliminate_sub_type (structuralModel Base Fiber)
      (truncCapability Base Fiber) A B σ (trunc_sub A σ.down)
    apply (cast_heq (congrArg ((structuralModel Base Fiber).Section _) he) _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (proposition_sub _ (proposition_sub B hB σ.down) _)).elim _ _
end SquareKit.SplitSheaf
