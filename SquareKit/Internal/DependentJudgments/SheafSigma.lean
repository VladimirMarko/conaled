import SquareKit.SplitSheafSigma
import SquareKit.Internal.DependentJudgments.SheafStructural
import SquareKit.Internal.DependentJudgments.Sigma.Stability

/-! Split sheaf sums satisfy the structural Sigma capability and its stability laws. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sigmaCapability (Base : Sheaf J (Type w)) (Fiber : Ty Base) :
    Internal.DependentJudgments.Sigma.Capability (structuralModel Base Fiber) where
  sigma := sigma
  pack A B := ⟨(sigmaIso A B).inv⟩
  unpack A B := ⟨(sigmaIso A B).hom⟩
  pack_over _ _ := rfl
  unpack_pack _ _ := rfl
  pack_unpack _ _ := rfl
def sigmaStable (Base : Sheaf J (Type w)) (Fiber : Ty Base) :
    Internal.DependentJudgments.Sigma.Stable (structuralModel Base Fiber) where
  toCapability := sigmaCapability Base Fiber
  sigma_sub _ _ _ := rfl
  pack_sub _ _ _ := rfl
end SquareKit.SplitSheaf
