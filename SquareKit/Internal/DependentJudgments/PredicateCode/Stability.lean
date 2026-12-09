import SquareKit.Internal.DependentJudgments.PredicateCode.Capability

/-! Predicate-code substitution retains the transport of the code family. -/
namespace SquareKit.Internal.DependentJudgments.PredicateCode
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (T : Truncation.Capability M)
structure Stable extends Capability M T where
  codes_sub : ∀ {Γ Δ} (A : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.subTy (codes A) σ = codes (M.subTy A σ)
  holds_sub : ∀ {Γ Δ} (A : M.Family Γ) (c : M.Section Γ (codes A)) (σ : M.Substitution Δ Γ)
    (c' : M.Section Δ (codes (M.subTy A σ))),
    HEq c' (M.subTm c σ) → M.subTy (holds A c) (M.lift A σ) = holds (M.subTy A σ) c'
  collect_sub : ∀ {Γ Δ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)) (σ : M.Substitution Δ Γ),
    HEq (M.subTm (collect A B) σ) (collect (M.subTy A σ) (M.subTy B (M.lift A σ)))
end SquareKit.Internal.DependentJudgments.PredicateCode
