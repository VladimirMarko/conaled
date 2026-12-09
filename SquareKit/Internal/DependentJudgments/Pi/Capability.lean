import SquareKit.Internal.PathTransport.InterpretationMaps

/-! Dependent functions as inverse abstraction and application operations.
Substitution stability is a separate requirement. -/
namespace SquareKit.Internal.DependentJudgments.Pi
open PathTransport.Typed
universe u
structure Capability (M : StructuralModel.{u}) where
  pi : {Γ : M.Context} → (A : M.Family Γ) → M.Family (M.extend Γ A) → M.Family Γ
  lam : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
    M.Section (M.extend Γ A) B → M.Section Γ (pi A B)
  unlam : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
    M.Section Γ (pi A B) → M.Section (M.extend Γ A) B
  beta : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)) t,
    unlam A B (lam A B t) = t
  eta : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)) t,
    lam A B (unlam A B t) = t

structure Stable (M : StructuralModel.{u}) extends Capability M where
  pi_sub : ∀ {Γ Δ} (A : M.Family Γ) (B : M.Family (M.extend Γ A))
    (σ : M.Substitution Δ Γ),
    M.subTy (pi A B) σ = pi (M.subTy A σ) (M.subTy B (M.lift A σ))
  lam_sub : ∀ {Γ Δ} (A : M.Family Γ) (B : M.Family (M.extend Γ A))
    (t : M.Section (M.extend Γ A) B) (σ : M.Substitution Δ Γ),
    HEq (M.subTm (lam A B t) σ)
      (lam (M.subTy A σ) (M.subTy B (M.lift A σ)) (M.subTm t (M.lift A σ)))

end SquareKit.Internal.DependentJudgments.Pi
