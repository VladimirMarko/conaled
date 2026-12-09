import SquareKit.Internal.DependentJudgments.Pi.Operations

/-! Admission and source substitution for dependent-function derivations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.DependentJudgments.Pi
open GuardedTheory PathTransport.Typed
universe u
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Capability M.toStructuralModel)
inductive Axiom where
  | formation | lam | unlam | beta | eta
abbrev rule : Axiom → Rule signature
  | .formation => formationRule
  | .lam => lamRule
  | .unlam => unlamRule
  | .beta => betaRule
  | .eta => etaRule
abbrev theory := Sigma.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P
  rules
    | .inl a => by
      intro ρ h
      change ((Sigma.theory.rule a).conclusion.inl extraSignature).Eval (algebra M S P) ρ
      rw [Atom.eval_inl]
      apply (Sigma.model M S).rules a ρ
      intro i
      have hi := h i
      change (((Sigma.theory.rule a).premise i).inl extraSignature).Eval (algebra M S P) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .formation => formation_valid M S P
    | .inr .lam => lam_valid M S P
    | .inr .unlam => unlam_valid M S P
    | .inr .beta => beta_valid M S P
    | .inr .eta => eta_valid M S P

theorem reduct : (model M S P).restrictLeft = Sigma.model M S := rfl

theorem interpret {V : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (ρ : V → Value M.toStructuralModel)
    (h : ∀ p ∈ Ω, p.Eval (algebra M S P) ρ) : a.Eval (algebra M S P) ρ :=
  d.sound (model M S P) ρ h

variable {M S P}
def betaDerivation : Derivation theory (List.ofFn betaRule.premise) betaRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .beta) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i, rfl⟩))
  simpa only [Atom.subst_id, theory, Theory.extend, rule] using d

def substitute {V W : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (σ : V → Expression W) :
    Derivation theory (Ω.map (Atom.subst σ)) (a.subst σ) := d.substitute σ

end SquareKit.Internal.DependentJudgments.Pi
