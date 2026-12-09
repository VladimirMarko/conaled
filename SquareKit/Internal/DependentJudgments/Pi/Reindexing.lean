import SquareKit.Internal.DependentJudgments.Pi.Theory
import SquareKit.Internal.DependentJudgments.Sigma.Reindexing
import SquareKit.GuardedRuleInterpretation

/-! Contextual substitution for dependent functions retains the existing stable
dependent-sum rules. Formation and abstraction use the separate stability
capability; the original constructor theory remains available by reduct. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Pi.Reindexing
open GuardedTheory PathTransport.Typed
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {V : Type}
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl .substitution))) ![Δ,Γ,σ]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl .subTy))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl .subTm))) ![t,σ]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl .weaken))) ![Γ,A]
abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl .generic))) ![Γ,A]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl .pair))) ![A,σ,t]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl .comp))) ![σ,τ]
abbrev lift (Δ A σ : Expression V) := pairSub A (comp σ (weaken Δ (subTy A σ))) (generic Δ (subTy A σ))
abbrev schema (out : Judgment (Fin 5)) : Rule signature where
  parameterCount := 5
  hypotheses := 3
  premise := ![Pi.family (.var 0) (.var 1),Pi.family (Pi.extend (.var 0) (.var 1)) (.var 2),substitution (.var 3) (.var 0) (.var 4)]
  conclusion := out
abbrev piSubRule := schema (.eq (subTy (Pi.pi (.var 1) (.var 2)) (.var 4))
  (Pi.pi (subTy (.var 1) (.var 4)) (subTy (.var 2) (lift (.var 3) (.var 1) (.var 4)))))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel) (P : Pi.Stable M.toStructuralModel)
theorem lift_eval (ρ : V → Value M.toStructuralModel) (g a s : Expression V)
    (Γ Δ : M.Context) (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (hg : g.eval (Pi.algebra M S P.toCapability) ρ = .context Δ)
    (ha : a.eval (Pi.algebra M S P.toCapability) ρ = .family Γ A)
    (hs : s.eval (Pi.algebra M S P.toCapability) ρ = .substitution Δ Γ σ) :
    (lift g a s).eval (Pi.algebra M S P.toCapability) ρ =
      .substitution (M.extend Δ (M.subTy A σ)) (M.extend Γ A) (M.toStructuralModel.lift A σ) := by
  simp only [Term.eval, Pi.algebra, Sigma.algebra, Contextual.algebra] at hg ha hs
  simp only [comp,weaken,subTy,generic,Term.eval,FinitaryTerm.fold,
    Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    hg,ha,hs,Value.familyAt_family,Value.substitutionAt_substitution]
  have ht : Value.term (M := M.toStructuralModel) (M.extend Δ (M.subTy A σ))
      (M.subTy (M.subTy A σ) (M.weaken Δ (M.subTy A σ))) (M.genericVariable Δ (M.subTy A σ)) =
      .term (M.extend Δ (M.subTy A σ))
        (M.subTy A (M.compSub σ (M.weaken Δ (M.subTy A σ))))
        (cast (congrArg (M.Section _) (M.subTy_comp A σ (M.weaken Δ (M.subTy A σ))))
          (M.genericVariable Δ (M.subTy A σ))) :=
    Value.term_eq (M.subTy_comp A σ (M.weaken Δ (M.subTy A σ))) (cast_heq _ _).symm
  rw [ht,Value.termAt_term]
  rfl

theorem schema_inputs (out : Judgment (Fin 5)) (ρ : Fin 5 → Value M.toStructuralModel)
    (h : ∀ i, ((schema out).premise i).Eval (Pi.algebra M S P.toCapability) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A))
      (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.context Δ,.substitution Δ Γ σ] := by
  rcases h 0 with ⟨Γ,A,hΓ,hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have he : (Pi.extend (.var 0) (.var 1)).eval (Pi.algebra M S P.toCapability) ρ = .context (M.extend Γ A) := by
    simp [Pi.extend,Term.eval,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hΓ,hA]
  have hb := h 1
  change ∃ Γ' B, (Pi.extend (.var 0) (.var 1)).eval (Pi.algebra M S P.toCapability) ρ = .context Γ' ∧ ρ 2 = .family Γ' B at hb
  rw [he] at hb
  rcases hb with ⟨Γ',B,h1,hB⟩
  cases Value.context.inj h1
  rcases h 2 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,Δ,σ,?_⟩
  funext i
  fin_cases i <;> assumption

theorem piSub_valid : Satisfies (Pi.algebra M S P.toCapability) piSubRule := by
  intro ρ h
  rcases schema_inputs M S P _ ρ h with ⟨Γ,A,B,Δ,σ,rfl⟩
  have hl := lift_eval M S P ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.context Δ,.substitution Δ Γ σ]
    (.var 3) (.var 1) (.var 4) Γ Δ A σ rfl rfl rfl
  change (subTy (Pi.pi (.var 1) (.var 2)) (.var 4)).eval (Pi.algebra M S P.toCapability) _ = _
  simp only [Term.eval,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl
  simp [subTy,Pi.pi,Term.eval,FinitaryTerm.fold,Pi.algebra,Sigma.algebra,Contextual.algebra,
    DependentJudgments.operation,Pi.operation,hl,P.pi_sub]

abbrev lamSchema (out : Judgment (Fin 6)) : Rule signature where
  parameterCount := 6
  hypotheses := 4
  premise := ![Pi.family (.var 0) (.var 1),Pi.family (Pi.extend (.var 0) (.var 1)) (.var 2),
    Pi.term (Pi.extend (.var 0) (.var 1)) (.var 2) (.var 3),substitution (.var 4) (.var 0) (.var 5)]
  conclusion := out
abbrev lamSubRule := lamSchema (.eq (subTm (Pi.lam (.var 1) (.var 2) (.var 3)) (.var 5))
  (Pi.lam (subTy (.var 1) (.var 5)) (subTy (.var 2) (lift (.var 4) (.var 1) (.var 5)))
    (subTm (.var 3) (lift (.var 4) (.var 1) (.var 5)))))

theorem lam_inputs (out : Judgment (Fin 6)) (ρ : Fin 6 → Value M.toStructuralModel)
    (h : ∀ i, ((lamSchema out).premise i).Eval (Pi.algebra M S P.toCapability) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A))
      (t : M.Section (M.extend Γ A) B) (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.term (M.extend Γ A) B t,.context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 4 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((Pi.branchSchema (.eq (.var 0) (.var 0))).premise i).Eval (Pi.algebra M S P.toCapability) ρ₀ := by
    intro i; fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2
  rcases Pi.branch_inputs M S P.toCapability _ ρ₀ h₀ with ⟨Γ,A,B,t,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hB := congrFun e 2
  have ht := congrFun e 3
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family (M.extend Γ A) B at hB
  change ρ 3 = .term (M.extend Γ A) B t at ht
  rcases h 3 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,t,Δ,σ,?_⟩
  funext i; fin_cases i <;> assumption

theorem lamSub_valid : Satisfies (Pi.algebra M S P.toCapability) lamSubRule := by
  intro ρ h
  rcases lam_inputs M S P _ ρ h with ⟨Γ,A,B,t,Δ,σ,rfl⟩
  have hl := lift_eval M S P ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.term (M.extend Γ A) B t,.context Δ,.substitution Δ Γ σ]
    (.var 4) (.var 1) (.var 5) Γ Δ A σ rfl rfl rfl
  change (subTm (Pi.lam (.var 1) (.var 2) (.var 3)) (.var 5)).eval (Pi.algebra M S P.toCapability) _ = _
  simp only [Term.eval,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl
  simp [subTy,subTm,Pi.lam,Term.eval,FinitaryTerm.fold,Pi.algebra,Sigma.algebra,Contextual.algebra,
    DependentJudgments.operation,Pi.operation,hl]
  exact ⟨P.pi_sub A B σ, P.lam_sub A B t σ⟩

inductive Axiom where
  | sigma (a : Sigma.Reindexing.Axiom)
  | piSub | lamSub
abbrev rule : Axiom → Rule signature
  | .sigma a => (Sigma.Reindexing.rule a).inl Pi.extraSignature
  | .piSub => piSubRule
  | .lamSub => lamSubRule
def theory : Theory signature where
  Axiom := Pi.theory.Axiom ⊕ Axiom
  rule | .inl a => Pi.theory.rule a | .inr a => rule a

def retain : RuleInterpretation Pi.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)

abbrev stableSigmaTheory := Sigma.Reindexing.theory.extend Pi.extraSignature Pi.Axiom Pi.rule
/-- The existing stable sum fragment is retained with the same source operations. -/
def retainStableSigma : RuleInterpretation stableSigmaTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr a) => .inr (.sigma a)
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a <;> rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) : GuardedTheory.Model theory where
  toAlgebra := Pi.algebra M SS.toCapability P.toCapability
  rules
    | .inl a => (Pi.model M SS.toCapability P.toCapability).rules a
    | .inr (.sigma a) => by
      intro ρ h
      change ((Sigma.Reindexing.rule a).conclusion.inl Pi.extraSignature).Eval
        (Pi.algebra M SS.toCapability P.toCapability) ρ
      rw [Atom.eval_inl]
      apply Sigma.Reindexing.rule_valid M SS a ρ
      intro i
      have hi := h i
      change (((Sigma.Reindexing.rule a).premise i).inl Pi.extraSignature).Eval
        (Pi.algebra M SS.toCapability P.toCapability) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .piSub => piSub_valid M SS.toCapability P
    | .inr .lamSub => lamSub_valid M SS.toCapability P

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) :
    retain.reduct (model M P SS) = Pi.model M SS.toCapability P.toCapability := rfl

def piSubDerivation : Derivation theory (List.ofFn piSubRule.premise) piSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .piSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d

def lamSubDerivation : Derivation theory (List.ofFn lamSubRule.premise) lamSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .lamSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.Pi.Reindexing
