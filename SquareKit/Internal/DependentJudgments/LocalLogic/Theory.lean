import SquareKit.Internal.DependentJudgments.LocalLogic.Operations

/-! Local logic retains the indexed-base source interpreter by exact reduct. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.LocalLogic
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (R : Proposition.Capability M.toStructuralModel P T)
  (L : Capability M.toStructuralModel T)
inductive Axiom where
  | falseType | falseProposition | falseElimination | join | joinProposition
  | left | right | elimination | betaLeft | betaRight
abbrev rule : Axiom → Rule signature
  | .falseType => falseRule
  | .falseProposition => falsePropositionRule
  | .falseElimination => falseEliminationRule
  | .join => joinRule
  | .joinProposition => joinPropositionRule
  | .left => leftRule
  | .right => rightRule
  | .elimination => eliminationRule
  | .betaLeft => betaLeftRule
  | .betaRight => betaRightRule
abbrev theory := IndexedBase.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P T K R L
  rules
    | .inl ax => by
      intro ρ h
      change ((IndexedBase.theory.rule ax).conclusion.inl extraSignature).Eval (algebra M S P T K R L) ρ
      rw [Atom.eval_inl]
      apply (IndexedBase.model M S P T K R).rules ax ρ
      intro i
      have hi := h i
      change (((IndexedBase.theory.rule ax).premise i).inl extraSignature).Eval (algebra M S P T K R L) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .falseType => false_valid M S P T K R L
    | .inr .falseProposition => falseProposition_valid M S P T K R L
    | .inr .falseElimination => falseElimination_valid M S P T K R L
    | .inr .join => join_valid M S P T K R L
    | .inr .joinProposition => joinProposition_valid M S P T K R L
    | .inr .left => left_valid M S P T K R L
    | .inr .right => right_valid M S P T K R L
    | .inr .elimination => elimination_valid M S P T K R L
    | .inr .betaLeft => betaLeft_valid M S P T K R L
    | .inr .betaRight => betaRight_valid M S P T K R L

theorem reduct : (model M S P T K R L).restrictLeft = IndexedBase.model M S P T K R := rfl

def betaLeftDerivation : Derivation theory (List.ofFn betaLeftRule.premise) betaLeftRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .betaLeft) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,Theory.extend,rule] using d

end SquareKit.Internal.DependentJudgments.LocalLogic
