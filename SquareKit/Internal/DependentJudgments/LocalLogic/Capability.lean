import SquareKit.Internal.DependentJudgments.Truncation.Capability

/-! Local disjunction and closed falsehood eliminate into proved propositions. -/
namespace SquareKit.Internal.DependentJudgments.LocalLogic
open PathTransport.Typed
universe u
structure Capability (M : StructuralModel.{u}) (T : Truncation.Capability M) where
  falseType : (Γ : M.Context) → M.Family Γ
  false_proposition : ∀ Γ, T.proposition (falseType Γ)
  falseEliminate : ∀ {Γ} (D : M.Family Γ), T.proposition D →
    M.Section (M.extend Γ (falseType Γ)) (M.subTy D (M.weaken Γ (falseType Γ)))
  join : {Γ : M.Context} → M.Family Γ → M.Family Γ → M.Family Γ
  join_proposition : ∀ {Γ} (A B : M.Family Γ), T.proposition (join A B)
  left : ∀ {Γ} (A B : M.Family Γ), M.Substitution (M.extend Γ A) (M.extend Γ (join A B))
  right : ∀ {Γ} (A B : M.Family Γ), M.Substitution (M.extend Γ B) (M.extend Γ (join A B))
  left_over : ∀ {Γ} (A B : M.Family Γ), M.compSub (M.weaken Γ (join A B)) (left A B) = M.weaken Γ A
  right_over : ∀ {Γ} (A B : M.Family Γ), M.compSub (M.weaken Γ (join A B)) (right A B) = M.weaken Γ B
  eliminate : ∀ {Γ} (A B D : M.Family Γ), T.proposition D →
    M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)) →
    M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B)) →
    M.Section (M.extend Γ (join A B)) (M.subTy D (M.weaken Γ (join A B)))
  betaLeft : ∀ {Γ} (A B D : M.Family Γ) (hD : T.proposition D)
    (a : M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)))
    (b : M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B))),
    HEq (M.subTm (eliminate A B D hD a b) (left A B)) a
  betaRight : ∀ {Γ} (A B D : M.Family Γ) (hD : T.proposition D)
    (a : M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)))
    (b : M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B))),
    HEq (M.subTm (eliminate A B D hD a b) (right A B)) b

end SquareKit.Internal.DependentJudgments.LocalLogic
