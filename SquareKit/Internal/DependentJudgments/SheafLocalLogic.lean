import SquareKit.Internal.DependentJudgments.LocalLogic.Stability
import SquareKit.Internal.DependentJudgments.SheafProposition
import SquareKit.Internal.DependentJudgments.LocalLogic.Theory
import SquareKit.SplitSheafLogic

/-! The actual sheaf capabilities interpret guarded local logic. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def localLogicCapability (Base : Sheaf J (Type w)) (Fiber : Ty Base) :
    Internal.DependentJudgments.LocalLogic.Capability (structuralModel Base Fiber) (truncCapability Base Fiber) where
  falseType := falseType
  false_proposition _ := falseType_proposition
  falseEliminate D hD := ⟨falseEliminate D hD⟩
  join := localOr
  join_proposition := localOr_proposition
  left A B := ⟨localOrLeft A B⟩
  right A B := ⟨localOrRight A B⟩
  left_over A B := ULift.ext (localOrLeft_projection A B)
  right_over A B := ULift.ext (localOrRight_projection A B)
  eliminate A B D hD a b := ⟨localOrEliminate A B D hD a.down b.down⟩
  betaLeft A B D hD a b := heq_of_eq (ULift.ext (eq_of_heq (localOrEliminate_left A B D hD a.down b.down)))
  betaRight A B D hD a b := heq_of_eq (ULift.ext (eq_of_heq (localOrEliminate_right A B D hD a.down b.down)))
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Base : Sheaf J (Type w)) (Fiber : Ty Base)
theorem reindexComparison_down {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (B : Ty Δ) (σ : Δ ⟶ Γ)
    (h : tySub A σ = B) :
    ((structuralModel Base Fiber).reindexComparison A B ⟨σ⟩ h).down =
      eqToHom (congrArg extension h.symm) ≫ lift A σ := by
  cases h
  rfl

def localLogicStable : Internal.DependentJudgments.LocalLogic.Stable (structuralModel Base Fiber)
    (truncStable Base Fiber) where
  toCapability := localLogicCapability Base Fiber
  false_sub σ := falseType_sub σ.down
  join_sub A B σ := localOr_sub A B σ.down
  left_sub A B σ := by
    apply ULift.ext
    change localOrLeft (tySub A σ.down) (tySub B σ.down) ≫
      ((structuralModel Base Fiber).reindexComparison _ _ σ _).down = lift A σ.down ≫ localOrLeft A B
    erw [reindexComparison_down Base Fiber]
    exact localOrLeft_natural A B σ.down
  right_sub A B σ := by
    apply ULift.ext
    change localOrRight (tySub A σ.down) (tySub B σ.down) ≫
      ((structuralModel Base Fiber).reindexComparison _ _ σ _).down = lift B σ.down ≫ localOrRight A B
    erw [reindexComparison_down Base Fiber]
    exact localOrRight_natural A B σ.down
  eliminate_sub A B D hD a b σ a' b' _ _ := by
    have he := (structuralModel Base Fiber).reindexComparison_subTy (localOr A B) D
      (localOr (tySub A σ.down) (tySub B σ.down)) σ (localOr_sub A B σ.down)
    apply (cast_heq (congrArg ((structuralModel Base Fiber).Section _) he) _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (proposition_sub _ (proposition_sub D hD σ.down) _)).elim _ _
  falseEliminate_sub D hD σ := by
    have he := (structuralModel Base Fiber).reindexComparison_subTy (falseType _) D
      (falseType _) σ (falseType_sub σ.down)
    apply (cast_heq (congrArg ((structuralModel Base Fiber).Section _) he) _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (proposition_sub _ (proposition_sub D hD σ.down) _)).elim _ _
end SquareKit.SplitSheaf
