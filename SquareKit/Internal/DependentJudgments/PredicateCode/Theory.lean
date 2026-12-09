import SquareKit.Internal.DependentJudgments.PredicateCode.Operations

/-! Predicate-code admission retains the truncation theory by exact reduct. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.DependentJudgments.PredicateCode
open GuardedTheory PathTransport.Typed
universe u
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : Capability M.toStructuralModel T)
inductive Axiom where
  | formation | collect | holds | proposition | collectBeta
abbrev rule : Axiom → Rule signature
  | .formation => formationRule
  | .collect => collectRule
  | .holds => holdsRule
  | .proposition => propositionRule
  | .collectBeta => collectBetaRule
abbrev theory := Truncation.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P T K
  rules
    | .inl a => by
      intro ρ h
      change ((Truncation.theory.rule a).conclusion.inl extraSignature).Eval (algebra M S P T K) ρ
      rw [Atom.eval_inl]
      apply (Truncation.model M S P T).rules a ρ
      intro i
      have hi := h i
      change (((Truncation.theory.rule a).premise i).inl extraSignature).Eval (algebra M S P T K) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .formation => formation_valid M S P T K
    | .inr .collect => collect_valid M S P T K
    | .inr .holds => holds_valid M S P T K
    | .inr .proposition => proposition_valid M S P T K
    | .inr .collectBeta => collectBeta_valid M S P T K

theorem reduct : (model M S P T K).restrictLeft = Truncation.model M S P T := rfl

theorem interpret {V : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (ρ : V → Value M.toStructuralModel)
    (h : ∀ p ∈ Ω, p.Eval (algebra M S P T K) ρ) : a.Eval (algebra M S P T K) ρ :=
  d.sound (model M S P T K) ρ h

variable {M S P T K}
def collectBetaDerivation : Derivation theory (List.ofFn collectBetaRule.premise) collectBetaRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .collectBeta) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i, rfl⟩))
  simpa only [Atom.subst_id, theory, Theory.extend, rule] using d

def substitute {V W : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (σ : V → Expression W) :
    Derivation theory (Ω.map (Atom.subst σ)) (a.subst σ) := d.substitute σ

end SquareKit.Internal.DependentJudgments.PredicateCode
