import SquareKit.Internal.DependentJudgments.Proposition.Theory
import SquareKit.Internal.DependentJudgments.Proposition.Stability
import SquareKit.Internal.DependentJudgments.PredicateCode.Reindexing

/-! Proposition-witness source substitution retains the stable predicate-code fragment. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Reindexing
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl .substitution)))))) ![Δ,Γ,σ]
abbrev witnessSubRule : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![Syntax.proposition (.var 0) (.var 1),substitution (.var 2) (.var 0) (.var 3)]
  conclusion := .eq (Syntax.subTm (Syntax.witness (.var 1)) (.var 3))
    (Syntax.witness (Syntax.subTy (.var 1) (.var 3)))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Stable M.toStructuralModel) (T : Truncation.Stable M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T.toCapability)
  (R : Proposition.Stable M.toStructuralModel P T)

theorem witnessSub_valid : Satisfies (Proposition.algebra M S P.toCapability T.toCapability K R.toCapability) witnessSubRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,A,hΓ,hA,hprop⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  rcases h 1 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  change ρ 2 = .context Δ at hΔ
  change ρ 3 = .substitution Δ Γ' σ at hσ
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  change (Syntax.subTm (Syntax.witness (.var 1)) (.var 3)).eval
    (Proposition.algebra M S P.toCapability T.toCapability K R.toCapability) ρ = _
  simp [Syntax.subTm,Syntax.witness,Syntax.subTy,Term.eval,Proposition.algebra,Proposition.operation,
    PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,
    DependentJudgments.operation,hA,hσ,hprop,T.proposition_sub A hprop σ]
  exact ⟨isPropType_sub M.toStructuralModel P A σ,R.witness_sub A hprop σ⟩

inductive Axiom where
  | predicateCode (a : PredicateCode.Reindexing.Axiom)
  | witnessSub
abbrev rule : Axiom → Rule signature
  | .predicateCode a => (PredicateCode.Reindexing.rule a).inl Proposition.extraSignature
  | .witnessSub => witnessSubRule
def theory : Theory signature where
  Axiom := Proposition.theory.Axiom ⊕ Axiom
  rule | .inl a => Proposition.theory.rule a | .inr a => rule a

def retain : RuleInterpretation Proposition.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)
abbrev stablePredicateCodeTheory := PredicateCode.Reindexing.theory.extend Proposition.extraSignature Proposition.Axiom Proposition.rule
def retainStablePredicateCode : RuleInterpretation stablePredicateCodeTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr a) => .inr (.predicateCode a)
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a <;> rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) : GuardedTheory.Model theory where
  toAlgebra := Proposition.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability
  rules
    | .inl a => (Proposition.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability).rules a
    | .inr (.predicateCode a) => by
      intro ρ h
      change ((PredicateCode.Reindexing.rule a).conclusion.inl Proposition.extraSignature).Eval
        (Proposition.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability) ρ
      rw [Atom.eval_inl]
      apply (PredicateCode.Reindexing.model M SS PP TT KK).rules (.inr a) ρ
      intro i
      have hi := h i
      change (((PredicateCode.Reindexing.rule a).premise i).inl Proposition.extraSignature).Eval
        (Proposition.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .witnessSub => witnessSub_valid M SS.toCapability PP TT KK.toCapability RR

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) :
    retain.reduct (model M SS PP TT KK RR) =
      Proposition.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability := rfl

def witnessSubDerivation : Derivation theory (List.ofFn witnessSubRule.premise) witnessSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .witnessSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.Proposition.Reindexing
