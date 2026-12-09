import SquareKit.Internal.PathTransport.InterpretationMaps

/-! Truncation eliminates only into families satisfying the proposition condition. -/
namespace SquareKit.Internal.DependentJudgments.Truncation
open PathTransport.Typed
universe u
structure Capability (M : StructuralModel.{u}) where
  proposition : {Γ : M.Context} → M.Family Γ → Prop
  trunc : {Γ : M.Context} → M.Family Γ → M.Family Γ
  trunc_proposition : ∀ {Γ} (A : M.Family Γ), proposition (trunc A)
  intro : ∀ {Γ} (A : M.Family Γ), M.Substitution (M.extend Γ A) (M.extend Γ (trunc A))
  intro_over : ∀ {Γ} (A : M.Family Γ),
    M.compSub (M.weaken Γ (trunc A)) (intro A) = M.weaken Γ A
  eliminate : ∀ {Γ} (A B : M.Family Γ), proposition B →
    M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A)) →
    M.Section (M.extend Γ (trunc A)) (M.subTy B (M.weaken Γ (trunc A)))
  beta : ∀ {Γ} (A B : M.Family Γ) (hB : proposition B)
    (t : M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A))),
    HEq (M.subTm (eliminate A B hB t) (intro A)) t

end SquareKit.Internal.DependentJudgments.Truncation
