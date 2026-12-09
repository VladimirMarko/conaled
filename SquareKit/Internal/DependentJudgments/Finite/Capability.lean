import SquareKit.Internal.DependentJudgments.Pi.Capability
import SquareKit.Internal.DependentJudgments.LocalLogic.Capability

/-! Finite equality and zero/singleton boundaries are scoped to the indexed finite family. -/
namespace SquareKit.Internal.DependentJudgments.Finite
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (P : Pi.Capability M)
  (T : Truncation.Capability M) (L : LocalLogic.Capability M T)
def decisionType {Γ : M.Context} (A : M.Family Γ) (x y : M.Section Γ A) : M.Family Γ :=
  L.join (M.identity A x y) (P.pi (M.identity A x y)
    (M.subTy (L.falseType Γ) (M.weaken Γ (M.identity A x y))))
structure Capability where
  numeral : ∀ (Γ : M.Context), Nat → M.Section Γ (M.base Γ)
  zeroFalse : ∀ Γ, M.Section (M.extend Γ (M.fiber (numeral Γ 0)))
    (M.subTy (L.falseType Γ) (M.weaken Γ (M.fiber (numeral Γ 0))))
  onePoint : ∀ Γ, M.Section Γ (M.fiber (numeral Γ 1))
  one_proposition : ∀ Γ, T.proposition (M.fiber (numeral Γ 1))
  identity_proposition : ∀ {Γ} (n : M.Section Γ (M.base Γ)) (x y : M.Section Γ (M.fiber n)),
    T.proposition (M.identity (M.fiber n) x y)
  decide : ∀ {Γ} (n : M.Section Γ (M.base Γ)) (x y : M.Section Γ (M.fiber n)),
    M.Section Γ (decisionType M P T L (M.fiber n) x y)
end SquareKit.Internal.DependentJudgments.Finite
