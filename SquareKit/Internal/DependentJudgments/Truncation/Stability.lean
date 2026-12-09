import SquareKit.Internal.DependentJudgments.Truncation.Capability
import SquareKit.Internal.PathTransport.Comprehension

/-! Contextual truncation laws retain the exact comparison of comprehension domains. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Truncation
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (T : Capability M)
def comparison {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (h : M.subTy (T.trunc A) σ = T.trunc (M.subTy A σ)) :
    M.Substitution (M.extend Δ (T.trunc (M.subTy A σ))) (M.extend Γ (T.trunc A)) :=
  M.reindexComparison (T.trunc A) (T.trunc (M.subTy A σ)) σ h
theorem comparison_projection {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (h : M.subTy (T.trunc A) σ = T.trunc (M.subTy A σ)) :
    M.compSub (M.weaken Γ (T.trunc A)) (comparison M T A σ h) =
      M.compSub σ (M.weaken Δ (T.trunc (M.subTy A σ))) := by
  exact M.reindexComparison_projection _ _ _ _

theorem branch_sub_type {Γ Δ : M.Context} (A B : M.Family Γ) (σ : M.Substitution Δ Γ) :
    M.subTy (M.subTy B (M.weaken Γ A)) (M.lift A σ) =
      M.subTy (M.subTy B σ) (M.weaken Δ (M.subTy A σ)) := by
  rw [M.subTy_comp,M.weaken_lift,←M.subTy_comp]

structure Stable extends Capability M where
  proposition_sub : ∀ {Γ Δ} (A : M.Family Γ), proposition A →
    ∀ σ : M.Substitution Δ Γ, proposition (M.subTy A σ)
  trunc_sub : ∀ {Γ Δ} (A : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.subTy (trunc A) σ = trunc (M.subTy A σ)
  intro_sub : ∀ {Γ Δ} (A : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.compSub (comparison M toCapability A σ (trunc_sub A σ)) (intro (M.subTy A σ)) =
      M.compSub (intro A) (M.lift A σ)
  eliminate_sub : ∀ {Γ Δ} (A B : M.Family Γ) (hB : proposition B)
    (t : M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A))) (σ : M.Substitution Δ Γ)
    (t' : M.Section (M.extend Δ (M.subTy A σ))
      (M.subTy (M.subTy B σ) (M.weaken Δ (M.subTy A σ)))),
    HEq t' (M.subTm t (M.lift A σ)) →
    HEq (M.subTm (eliminate A B hB t) (comparison M toCapability A σ (trunc_sub A σ)))
      (eliminate (M.subTy A σ) (M.subTy B σ) (proposition_sub B hB σ) t')

theorem eliminate_sub_type {Γ Δ : M.Context} (A B : M.Family Γ) (σ : M.Substitution Δ Γ)
    (h : M.subTy (T.trunc A) σ = T.trunc (M.subTy A σ)) :
    M.subTy (M.subTy B (M.weaken Γ (T.trunc A))) (comparison M T A σ h) =
      M.subTy (M.subTy B σ) (M.weaken Δ (T.trunc (M.subTy A σ))) := by
  rw [M.subTy_comp,comparison_projection,←M.subTy_comp]
end SquareKit.Internal.DependentJudgments.Truncation
