import SquareKit.Internal.DependentJudgments.PredicateCode.Theory
import SquareKit.Internal.DependentJudgments.PredicateCode.Stability
import SquareKit.Internal.DependentJudgments.Truncation.Reindexing

/-! Contextual code collection and decoding retain stable truncation, Pi and Sigma. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.PredicateCode.Reindexing
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl .substitution))))) ![Δ,Γ,σ]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .subTy))))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .subTm))))) ![t,σ]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .weaken))))) ![Γ,A]
abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .generic))))) ![Γ,A]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .pair))))) ![A,σ,t]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .comp))))) ![σ,τ]
abbrev lift (Δ A σ : Expression V) := pairSub A (comp σ (weaken Δ (subTy A σ))) (generic Δ (subTy A σ))
abbrev schema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![PredicateCode.family (.var 0) (.var 1),substitution (.var 2) (.var 0) (.var 3)]
  conclusion := out
abbrev codesSubRule := schema (.eq (subTy (PredicateCode.codes (.var 1)) (.var 3))
  (PredicateCode.codes (subTy (.var 1) (.var 3))))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Stable M.toStructuralModel T)
theorem lift_eval (ρ : V → Value M.toStructuralModel) (g a s : Expression V)
    (Γ Δ : M.Context) (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (hg : g.eval (PredicateCode.algebra M S P T K.toCapability) ρ = .context Δ)
    (ha : a.eval (PredicateCode.algebra M S P T K.toCapability) ρ = .family Γ A)
    (hs : s.eval (PredicateCode.algebra M S P T K.toCapability) ρ = .substitution Δ Γ σ) :
    (lift g a s).eval (PredicateCode.algebra M S P T K.toCapability) ρ =
      .substitution (M.extend Δ (M.subTy A σ)) (M.extend Γ A) (M.toStructuralModel.lift A σ) := by
  simp only [Term.eval, PredicateCode.algebra, Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra] at hg ha hs
  simp only [comp,weaken,subTy,generic,Term.eval,FinitaryTerm.fold,
    PredicateCode.algebra, Truncation.algebra, Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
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

theorem schema_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((schema out).premise i).Eval (PredicateCode.algebra M S P T K.toCapability) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.context Δ,.substitution Δ Γ σ] := by
  rcases h 0 with ⟨Γ,A,hΓ,hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  rcases h 1 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem codesSub_valid : Satisfies (PredicateCode.algebra M S P T K.toCapability) codesSubRule := by
  intro ρ h
  rcases schema_inputs M S P T K _ ρ h with ⟨Γ,A,Δ,σ,rfl⟩
  change (subTy (PredicateCode.codes (.var 1)) (.var 3)).eval (PredicateCode.algebra M S P T K.toCapability) _ = _
  simp [subTy,PredicateCode.codes,Term.eval,PredicateCode.algebra,PredicateCode.operation,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,K.codes_sub]

abbrev collectSchema (out : Judgment (Fin 5)) : Rule signature where
  parameterCount := 5
  hypotheses := 3
  premise := ![PredicateCode.family (.var 0) (.var 1),PredicateCode.family (PredicateCode.extend (.var 0) (.var 1)) (.var 2),
    substitution (.var 3) (.var 0) (.var 4)]
  conclusion := out
abbrev collectSubRule := collectSchema (.eq (subTm (PredicateCode.collect (.var 1) (.var 2)) (.var 4))
  (PredicateCode.collect (subTy (.var 1) (.var 4)) (subTy (.var 2) (lift (.var 3) (.var 1) (.var 4)))))

theorem collect_inputs (out : Judgment (Fin 5)) (ρ : Fin 5 → Value M.toStructuralModel)
    (h : ∀ i, ((collectSchema out).premise i).Eval (PredicateCode.algebra M S P T K.toCapability) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A)) (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 3 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((PredicateCode.familySchema (.eq (.var 0) (.var 0))).premise i).Eval
      (PredicateCode.algebra M S P T K.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1
  rcases PredicateCode.family_inputs M S P T K.toCapability _ ρ₀ h₀ with ⟨Γ,A,B,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hB := congrFun e 2
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family (M.extend Γ A) B at hB
  rcases h 2 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem collectSub_valid : Satisfies (PredicateCode.algebra M S P T K.toCapability) collectSubRule := by
  intro ρ h
  rcases collect_inputs M S P T K _ ρ h with ⟨Γ,A,B,Δ,σ,rfl⟩
  have hl := lift_eval M S P T K ![.context Γ,.family Γ A,.family (M.extend Γ A) B,.context Δ,.substitution Δ Γ σ]
    (.var 3) (.var 1) (.var 4) Γ Δ A σ rfl rfl rfl
  change (subTm (PredicateCode.collect (.var 1) (.var 2)) (.var 4)).eval (PredicateCode.algebra M S P T K.toCapability) _ = _
  simp only [Term.eval,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl
  simp [subTy,PredicateCode.collect,Term.eval,FinitaryTerm.fold,PredicateCode.algebra,
    PredicateCode.operation,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl]
  exact ⟨K.codes_sub A σ,K.collect_sub A B σ⟩

abbrev holdsSchema (out : Judgment (Fin 5)) : Rule signature where
  parameterCount := 5
  hypotheses := 3
  premise := ![PredicateCode.family (.var 0) (.var 1),PredicateCode.term (.var 0) (PredicateCode.codes (.var 1)) (.var 2),
    substitution (.var 3) (.var 0) (.var 4)]
  conclusion := out
abbrev holdsSubRule := holdsSchema (.eq (subTy (PredicateCode.holds (.var 1) (.var 2)) (lift (.var 3) (.var 1) (.var 4)))
  (PredicateCode.holds (subTy (.var 1) (.var 4)) (subTm (.var 2) (.var 4))))

theorem holds_inputs (out : Judgment (Fin 5)) (ρ : Fin 5 → Value M.toStructuralModel)
    (h : ∀ i, ((holdsSchema out).premise i).Eval (PredicateCode.algebra M S P T K.toCapability) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (c : M.Section Γ (K.codes A)) (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.term Γ (K.codes A) c,.context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 3 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((PredicateCode.codeSchema (.eq (.var 0) (.var 0))).premise i).Eval
      (PredicateCode.algebra M S P T K.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1
  rcases PredicateCode.code_inputs M S P T K.toCapability _ ρ₀ h₀ with ⟨Γ,A,c,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hc := congrFun e 2
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .term Γ (K.codes A) c at hc
  rcases h 2 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,c,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem holdsSub_valid : Satisfies (PredicateCode.algebra M S P T K.toCapability) holdsSubRule := by
  intro ρ h
  rcases holds_inputs M S P T K _ ρ h with ⟨Γ,A,c,Δ,σ,rfl⟩
  have hl := lift_eval M S P T K ![.context Γ,.family Γ A,.term Γ (K.codes A) c,.context Δ,.substitution Δ Γ σ]
    (.var 3) (.var 1) (.var 4) Γ Δ A σ rfl rfl rfl
  let c' := cast (congrArg (M.Section Δ) (K.codes_sub A σ)) (M.subTm c σ)
  have hc : Value.term Δ (M.subTy (K.codes A) σ) (M.subTm c σ) =
      .term Δ (K.codes (M.subTy A σ)) c' := Value.term_eq (K.codes_sub A σ) (cast_heq _ _).symm
  change (subTy (PredicateCode.holds (.var 1) (.var 2)) (lift (.var 3) (.var 1) (.var 4))).eval
    (PredicateCode.algebra M S P T K.toCapability) _ = _
  simp only [Term.eval,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl
  simp [subTy,subTm,PredicateCode.holds,Term.eval,FinitaryTerm.fold,PredicateCode.algebra,
    PredicateCode.operation,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl,hc]
  exact K.holds_sub A c σ c' (cast_heq _ _)

inductive Axiom where
  | truncation (a : Truncation.Reindexing.Axiom)
  | codesSub | collectSub | holdsSub
abbrev rule : Axiom → Rule signature
  | .truncation a => (Truncation.Reindexing.rule a).inl PredicateCode.extraSignature
  | .codesSub => codesSubRule
  | .collectSub => collectSubRule
  | .holdsSub => holdsSubRule
def theory : Theory signature where
  Axiom := PredicateCode.theory.Axiom ⊕ Axiom
  rule | .inl a => PredicateCode.theory.rule a | .inr a => rule a

def retain : RuleInterpretation PredicateCode.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)
abbrev stableTruncationTheory := Truncation.Reindexing.theory.extend PredicateCode.extraSignature PredicateCode.Axiom PredicateCode.rule
def retainStableTruncation : RuleInterpretation stableTruncationTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr a) => .inr (.truncation a)
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a <;> rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability) :
    GuardedTheory.Model theory where
  toAlgebra := PredicateCode.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability
  rules
    | .inl a => (PredicateCode.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability).rules a
    | .inr (.truncation a) => by
      intro ρ h
      change ((Truncation.Reindexing.rule a).conclusion.inl PredicateCode.extraSignature).Eval
        (PredicateCode.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability) ρ
      rw [Atom.eval_inl]
      apply (Truncation.Reindexing.model M TT SS PP).rules (.inr a) ρ
      intro i
      have hi := h i
      change (((Truncation.Reindexing.rule a).premise i).inl PredicateCode.extraSignature).Eval
        (PredicateCode.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .codesSub => codesSub_valid M SS.toCapability PP.toCapability TT.toCapability KK
    | .inr .collectSub => collectSub_valid M SS.toCapability PP.toCapability TT.toCapability KK
    | .inr .holdsSub => holdsSub_valid M SS.toCapability PP.toCapability TT.toCapability KK

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability) :
    retain.reduct (model M SS PP TT KK) =
      PredicateCode.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability := rfl

def collectSubDerivation : Derivation theory (List.ofFn collectSubRule.premise) collectSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .collectSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d

def holdsSubDerivation : Derivation theory (List.ofFn holdsSubRule.premise) holdsSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .holdsSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.PredicateCode.Reindexing
