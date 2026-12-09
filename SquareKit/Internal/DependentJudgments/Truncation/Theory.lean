import SquareKit.Internal.DependentJudgments.Truncation.Operations

/-! Truncation admission retains the dependent-function theory by exact reduct. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.DependentJudgments.Truncation
open GuardedTheory PathTransport.Typed
universe u
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Capability M.toStructuralModel)
inductive Axiom where
  | formation | proposition | intro | eliminate | beta
abbrev rule : Axiom → Rule signature
  | .formation => formationRule
  | .proposition => propositionRule
  | .intro => introRule
  | .eliminate => eliminationRule
  | .beta => betaRule
abbrev theory := Pi.theory.extend extraSignature Axiom rule

def model : GuardedTheory.Model theory where
  toAlgebra := algebra M S P T
  rules
    | .inl a => by
      intro ρ h
      change ((Pi.theory.rule a).conclusion.inl extraSignature).Eval (algebra M S P T) ρ
      rw [Atom.eval_inl]
      apply (Pi.model M S P).rules a ρ
      intro i
      have hi := h i
      change (((Pi.theory.rule a).premise i).inl extraSignature).Eval (algebra M S P T) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .formation => formation_valid M S P T
    | .inr .proposition => proposition_valid M S P T
    | .inr .intro => intro_valid M S P T
    | .inr .eliminate => elimination_valid M S P T
    | .inr .beta => beta_valid M S P T

theorem reduct : (model M S P T).restrictLeft = Pi.model M S P := rfl

theorem interpret {V : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (ρ : V → Value M.toStructuralModel)
    (h : ∀ p ∈ Ω, p.Eval (algebra M S P T) ρ) : a.Eval (algebra M S P T) ρ :=
  d.sound (model M S P T) ρ h

theorem eliminate_not_proposition (Γ : M.Context) (A B : M.Family Γ)
    (hB : ¬ T.proposition B) (t : M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A))) :
    operation M.toStructuralModel T .eliminate
      ![.family Γ A, .family Γ B, .term (M.extend Γ A) (M.subTy B (M.weaken Γ A)) t] = .invalid := by
  simp [operation, hB]

variable {M S P T}
def betaDerivation : Derivation theory (List.ofFn betaRule.premise) betaRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .beta) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i, rfl⟩))
  simpa only [Atom.subst_id, theory, Theory.extend, rule] using d

def substitute {V W : Type} {Ω : List (Judgment V)} {a : Judgment V}
    (d : Derivation theory Ω a) (σ : V → Expression W) :
    Derivation theory (Ω.map (Atom.subst σ)) (a.subst σ) := d.substitute σ

end SquareKit.Internal.DependentJudgments.Truncation
