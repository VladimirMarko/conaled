import SquareKit.Internal.DependentJudgments.Truncation.Capability

/-! Predicate codes classify local inhabitation of dependent families. -/
namespace SquareKit.Internal.DependentJudgments.PredicateCode
open PathTransport.Typed
universe u
structure Capability (M : StructuralModel.{u}) (T : Truncation.Capability M) where
  codes : {Γ : M.Context} → M.Family Γ → M.Family Γ
  holds : ∀ {Γ} (A : M.Family Γ), M.Section Γ (codes A) → M.Family (M.extend Γ A)
  collect : ∀ {Γ} (A : M.Family Γ), M.Family (M.extend Γ A) → M.Section Γ (codes A)
  holds_proposition : ∀ {Γ} (A : M.Family Γ) (c : M.Section Γ (codes A)),
    T.proposition (holds A c)
  holds_collect : ∀ {Γ} (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
    holds A (collect A B) = T.trunc B

end SquareKit.Internal.DependentJudgments.PredicateCode
