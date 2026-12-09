import SquareKit.Internal.DependentJudgments.LocalLogic.Capability
import SquareKit.Internal.DependentJudgments.Truncation.Stability

/-! Contextual local-logic laws keep comparison maps and proposition guards explicit. -/
namespace SquareKit.Internal.DependentJudgments.LocalLogic
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (T : Truncation.Stable M)
structure Stable extends Capability M T.toCapability where
  false_sub : ∀ {Γ Δ} (σ : M.Substitution Δ Γ), M.subTy (falseType Γ) σ = falseType Δ
  join_sub : ∀ {Γ Δ} (A B : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.subTy (join A B) σ = join (M.subTy A σ) (M.subTy B σ)
  left_sub : ∀ {Γ Δ} (A B : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.compSub (M.reindexComparison (join A B) (join (M.subTy A σ) (M.subTy B σ)) σ (join_sub A B σ))
      (left (M.subTy A σ) (M.subTy B σ)) = M.compSub (left A B) (M.lift A σ)
  right_sub : ∀ {Γ Δ} (A B : M.Family Γ) (σ : M.Substitution Δ Γ),
    M.compSub (M.reindexComparison (join A B) (join (M.subTy A σ) (M.subTy B σ)) σ (join_sub A B σ))
      (right (M.subTy A σ) (M.subTy B σ)) = M.compSub (right A B) (M.lift B σ)
  eliminate_sub : ∀ {Γ Δ} (A B D : M.Family Γ) (hD : T.proposition D)
    (a : M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)))
    (b : M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B))) (σ : M.Substitution Δ Γ)
    (a' : M.Section (M.extend Δ (M.subTy A σ)) (M.subTy (M.subTy D σ) (M.weaken Δ (M.subTy A σ))))
    (b' : M.Section (M.extend Δ (M.subTy B σ)) (M.subTy (M.subTy D σ) (M.weaken Δ (M.subTy B σ)))),
    HEq a' (M.subTm a (M.lift A σ)) → HEq b' (M.subTm b (M.lift B σ)) →
    HEq (M.subTm (eliminate A B D hD a b)
      (M.reindexComparison (join A B) (join (M.subTy A σ) (M.subTy B σ)) σ (join_sub A B σ)))
      (eliminate (M.subTy A σ) (M.subTy B σ) (M.subTy D σ) (T.proposition_sub D hD σ) a' b')
  falseEliminate_sub : ∀ {Γ Δ} (D : M.Family Γ) (hD : T.proposition D) (σ : M.Substitution Δ Γ),
    HEq (M.subTm (falseEliminate D hD) (M.reindexComparison (falseType Γ) (falseType Δ) σ (false_sub σ)))
      (falseEliminate (M.subTy D σ) (T.proposition_sub D hD σ))
end SquareKit.Internal.DependentJudgments.LocalLogic
