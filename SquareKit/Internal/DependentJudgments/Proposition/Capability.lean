import SquareKit.Internal.DependentJudgments.Pi.Capability
import SquareKit.Internal.DependentJudgments.Truncation.Capability

/-! Pairwise identity terms characterize the proposition judgment. Dependent-function proposition closure is an explicit additional requirement. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (P : Pi.Capability M)
abbrev duplicate {Γ : M.Context} (A : M.Family Γ) := M.subTy A (M.weaken Γ A)
abbrev body {Γ : M.Context} (A : M.Family Γ) :=
  M.identity (M.subTy (duplicate M A) (M.weaken (M.extend Γ A) (duplicate M A)))
    (M.subTm (M.genericVariable Γ A) (M.weaken (M.extend Γ A) (duplicate M A)))
    (M.genericVariable (M.extend Γ A) (duplicate M A))
abbrev isPropType {Γ : M.Context} (A : M.Family Γ) :=
  P.pi A (P.pi (duplicate M A) (body M A))
structure Capability (T : Truncation.Capability M) where
  witness : ∀ {Γ} (A : M.Family Γ), T.proposition A → M.Section Γ (isPropType M P A)
  recognize : ∀ {Γ} (A : M.Family Γ), M.Section Γ (isPropType M P A) → T.proposition A
  pi_proposition : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
    T.proposition B → T.proposition (P.pi A B)


end SquareKit.Internal.DependentJudgments.Proposition
