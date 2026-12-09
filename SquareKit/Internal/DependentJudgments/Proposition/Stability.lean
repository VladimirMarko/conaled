import SquareKit.Internal.DependentJudgments.Proposition.Capability
import SquareKit.Internal.DependentJudgments.Truncation.Stability

/-! The pairwise-identity type reindexes by the existing Pi and comprehension laws.
Only naturality of the selected proposition witness is an extra capability. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (P : Pi.Stable M)

theorem duplicate_sub {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ) :
    M.subTy (duplicate M A) (M.lift A σ) = duplicate M (M.subTy A σ) := by
  unfold duplicate
  rw [M.subTy_comp,M.weaken_lift,←M.subTy_comp]

theorem body_sub {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ) :
    HEq (M.subTy (body M A) (M.lift (duplicate M A) (M.lift A σ))) (body M (M.subTy A σ)) := by
  have hd := duplicate_sub M A σ
  have hctx := congrArg (M.extend (M.extend Δ (M.subTy A σ))) hd
  have hw := M.weaken_heq rfl (heq_of_eq hd)
  unfold body
  rw [M.identity_sub]
  apply M.identity_heq hctx
  · apply (heq_of_eq (M.weaken_lift_type (duplicate M A) (M.lift A σ))).trans
    exact M.subTy_heq rfl hctx (heq_of_eq hd) hw
  · apply (M.subTm_comp (M.genericVariable Γ A) (M.weaken (M.extend Γ A) (duplicate M A))
      (M.lift (duplicate M A) (M.lift A σ))).trans
    apply (M.subTm_heq rfl rfl HEq.rfl HEq.rfl (heq_of_eq (M.weaken_lift (duplicate M A) (M.lift A σ)))).trans
    apply (M.subTm_comp (M.genericVariable Γ A) (M.lift A σ)
      (M.weaken (M.extend Δ (M.subTy A σ)) (M.subTy (duplicate M A) (M.lift A σ)))).symm.trans
    exact M.subTm_heq rfl hctx (heq_of_eq hd) (M.variable_lift A σ) hw
  · exact (M.variable_lift (duplicate M A) (M.lift A σ)).trans (M.variable_heq rfl (heq_of_eq hd))

theorem isPropType_sub {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ) :
    M.subTy (isPropType M P.toCapability A) σ = isPropType M P.toCapability (M.subTy A σ) := by
  unfold isPropType
  rw [P.pi_sub,P.pi_sub]
  congr 1
  congr 1
  · exact duplicate_sub M A σ
  · exact body_sub M A σ
structure Stable (T : Truncation.Stable M) extends Capability M P.toCapability T.toCapability where
  witness_sub : ∀ {Γ Δ} (A : M.Family Γ) (hA : T.proposition A) (σ : M.Substitution Δ Γ),
    HEq (M.subTm (witness A hA) σ) (witness (M.subTy A σ) (T.proposition_sub A hA σ))
end SquareKit.Internal.DependentJudgments.Proposition
