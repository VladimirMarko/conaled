import SquareKit.Internal.DependentJudgments.Finite.Operations

/-! The finite source theory retains local logic by exact reduct. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (R : Proposition.Capability M.toStructuralModel P T)
  (L : LocalLogic.Capability M.toStructuralModel T) (F : Capability M.toStructuralModel P T L)
inductive Axiom where | numeral (n : Nat) | zero | one | oneProposition | identityProposition | decision
abbrev rule : Axiom → Rule signature
  | .numeral n => numeralRule n
  | .zero => zeroRule
  | .one => oneRule
  | .oneProposition => onePropositionRule
  | .identityProposition => identityPropositionRule
  | .decision => decisionRule
abbrev theory := LocalLogic.theory.extend extraSignature Axiom rule
def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P T K R L F
  rules
    | .inl ax => by
      intro ρ h
      change ((LocalLogic.theory.rule ax).conclusion.inl extraSignature).Eval (algebra M S P T K R L F) ρ
      rw [Atom.eval_inl]
      apply (LocalLogic.model M S P T K R L).rules ax ρ
      intro i
      have hi := h i
      change (((LocalLogic.theory.rule ax).premise i).inl extraSignature).Eval (algebra M S P T K R L F) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr (.numeral n) => numeral_valid M S P T K R L F n
    | .inr .zero => zero_valid M S P T K R L F
    | .inr .one => one_valid M S P T K R L F
    | .inr .oneProposition => oneProposition_valid M S P T K R L F
    | .inr .identityProposition => identityProposition_valid M S P T K R L F
    | .inr .decision => decision_valid M S P T K R L F

theorem reduct : (model M S P T K R L F).restrictLeft = LocalLogic.model M S P T K R L := rfl

def decisionDerivation : Derivation theory (List.ofFn decisionRule.premise) decisionRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .decision) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,Theory.extend,rule] using d
end SquareKit.Internal.DependentJudgments.Finite
