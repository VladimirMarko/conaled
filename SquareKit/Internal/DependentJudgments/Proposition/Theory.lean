import SquareKit.Internal.DependentJudgments.Proposition.Operations

/-! Proposition admission retains the predicate-code theory by exact reduct. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
variable (N : PathTransport.Typed.Model.{u}) (S : Sigma.Capability N.toStructuralModel)
    (P' : Pi.Capability N.toStructuralModel) (T' : Truncation.Capability N.toStructuralModel)
    (K : PredicateCode.Capability N.toStructuralModel T') (B' : Capability N.toStructuralModel P' T')

inductive Axiom where
  | witness | recognize | family | pi
abbrev rule : Axiom → Rule signature
  | .witness => witnessRule
  | .recognize => recognizeRule
  | .family => familyRule
  | .pi => piRule
abbrev theory := PredicateCode.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra N S P' T' K B'
  rules
    | .inl a => by
      intro ρ h
      change ((PredicateCode.theory.rule a).conclusion.inl extraSignature).Eval (algebra N S P' T' K B') ρ
      rw [Atom.eval_inl]
      apply (PredicateCode.model N S P' T' K).rules a ρ
      intro i
      have hi := h i
      change (((PredicateCode.theory.rule a).premise i).inl extraSignature).Eval (algebra N S P' T' K B') ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .witness => witness_valid N S P' T' K B'
    | .inr .recognize => recognize_valid N S P' T' K B'
    | .inr .family => family_valid N S P' T' K B'
    | .inr .pi => pi_valid N S P' T' K B'

theorem reduct : (model N S P' T' K B').restrictLeft = PredicateCode.model N S P' T' K := rfl

def recognizeDerivation : Derivation theory (List.ofFn recognizeRule.premise) recognizeRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .recognize) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i, rfl⟩))
  simpa only [Atom.subst_id, theory, Theory.extend, rule] using d


end SquareKit.Internal.DependentJudgments.Proposition
