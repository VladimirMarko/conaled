import SquareKit.Internal.DependentJudgments.IndexedBase.Operations

/-! Indexed-base admission retains the preceding proposition interpretation. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.IndexedBase
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (B : Proposition.Capability M.toStructuralModel P T)
inductive Axiom where | base | fiber | baseSub | fiberSub
abbrev rule : Axiom → Rule signature
  | .base => baseRule
  | .fiber => fiberRule
  | .baseSub => baseSubRule
  | .fiberSub => fiberSubRule
abbrev theory := Proposition.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P T K B
  rules
    | .inl a => by
      intro ρ h
      change ((Proposition.theory.rule a).conclusion.inl extraSignature).Eval (algebra M S P T K B) ρ
      rw [Atom.eval_inl]
      apply (Proposition.model M S P T K B).rules a ρ
      intro i
      have hi := h i
      change (((Proposition.theory.rule a).premise i).inl extraSignature).Eval (algebra M S P T K B) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .base => base_valid M S P T K B
    | .inr .fiber => fiber_valid M S P T K B
    | .inr .baseSub => baseSub_valid M S P T K B
    | .inr .fiberSub => fiberSub_valid M S P T K B

theorem reduct : (model M S P T K B).restrictLeft = Proposition.model M S P T K B := rfl

def fiberSubDerivation : Derivation theory (List.ofFn fiberSubRule.premise) fiberSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .fiberSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,Theory.extend,rule] using d

end SquareKit.Internal.DependentJudgments.IndexedBase
