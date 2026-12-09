import SquareKit.Internal.DependentJudgments.Truncation.Theory
import SquareKit.Internal.DependentJudgments.Truncation.Stability
import SquareKit.Internal.DependentJudgments.Pi.Reindexing

/-! Guarded contextual truncation laws retain the existing stable Pi and Sigma theories. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Truncation.Reindexing
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl .substitution)))) ![Δ,Γ,σ]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .subTy)))) ![A,σ]
abbrev schema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![Truncation.family (.var 0) (.var 1),substitution (.var 2) (.var 0) (.var 3)]
  conclusion := out
abbrev truncSubRule := schema (.eq (subTy (Truncation.trunc (.var 1)) (.var 3))
  (Truncation.trunc (subTy (.var 1) (.var 3))))
abbrev propositionSubRule : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![Truncation.proposition (.var 0) (.var 1),substitution (.var 2) (.var 0) (.var 3)]
  conclusion := Truncation.proposition (.var 2) (subTy (.var 1) (.var 3))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Stable M.toStructuralModel)
theorem schema_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((schema out).premise i).Eval (Truncation.algebra M S P T.toCapability) ρ) :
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

theorem truncSub_valid : Satisfies (Truncation.algebra M S P T.toCapability) truncSubRule := by
  intro ρ h
  rcases schema_inputs M S P T _ ρ h with ⟨Γ,A,Δ,σ,rfl⟩
  change (subTy (Truncation.trunc (.var 1)) (.var 3)).eval (Truncation.algebra M S P T.toCapability) _ = _
  simp [subTy,Truncation.trunc,Term.eval,Truncation.algebra,Truncation.operation,
    Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,T.trunc_sub]

theorem propositionSub_valid : Satisfies (Truncation.algebra M S P T.toCapability) propositionSubRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,A,hΓ,hA,hprop⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  rcases h 1 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  change ρ 2 = .context Δ at hΔ
  change ρ 3 = .substitution Δ Γ' σ at hσ
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Δ,M.subTy A σ,hΔ,?_,T.proposition_sub A hprop σ⟩
  simp [subTy,Term.eval,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,
    DependentJudgments.operation,hA,hσ]

theorem comparison_value {Γ Δ : M.Context} (A : M.Family Γ) (σ : M.Substitution Δ Γ) :
    Value.substitution (M.extend Δ (M.subTy (T.trunc A) σ)) (M.extend Γ (T.trunc A)) (M.lift (T.trunc A) σ) =
      Value.substitution (M.extend Δ (T.trunc (M.subTy A σ))) (M.extend Γ (T.trunc A))
        (Truncation.comparison M.toStructuralModel T.toCapability A σ (T.trunc_sub A σ)) := by
  exact Value.substitution_familyComparison (T.trunc_sub A σ) (M.lift (T.trunc A) σ)

abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .generic)))) ![Γ,A]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .pair)))) ![A,σ,t]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .comp)))) ![σ,τ]
abbrev lift (Δ A σ : Expression V) := pairSub A (comp σ (Truncation.weaken Δ (subTy A σ))) (generic Δ (subTy A σ))
theorem lift_eval (ρ : V → Value M.toStructuralModel) (g a s : Expression V)
    (Γ Δ : M.Context) (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (hg : g.eval (Truncation.algebra M S P T.toCapability) ρ = .context Δ)
    (ha : a.eval (Truncation.algebra M S P T.toCapability) ρ = .family Γ A)
    (hs : s.eval (Truncation.algebra M S P T.toCapability) ρ = .substitution Δ Γ σ) :
    (lift g a s).eval (Truncation.algebra M S P T.toCapability) ρ =
      .substitution (M.extend Δ (M.subTy A σ)) (M.extend Γ A) (M.toStructuralModel.lift A σ) := by
  simp only [Term.eval, Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra] at hg ha hs
  simp only [comp,Truncation.weaken,subTy,generic,Term.eval,FinitaryTerm.fold,
    Truncation.algebra, Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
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

abbrev introSubRule := schema (.eq
  (comp (lift (.var 2) (Truncation.trunc (.var 1)) (.var 3)) (Truncation.introMap (subTy (.var 1) (.var 3))))
  (comp (Truncation.introMap (.var 1)) (lift (.var 2) (.var 1) (.var 3))))

theorem introSub_valid : Satisfies (Truncation.algebra M S P T.toCapability) introSubRule := by
  intro ρ h
  rcases schema_inputs M S P T _ ρ h with ⟨Γ,A,Δ,σ,rfl⟩
  let ρ : Fin 4 → Value M.toStructuralModel := ![.context Γ,.family Γ A,.context Δ,.substitution Δ Γ σ]
  have hl := lift_eval M S P T ρ (.var 2) (.var 1) (.var 3) Γ Δ A σ rfl rfl rfl
  have ht : (Truncation.trunc (.var 1)).eval (Truncation.algebra M S P T.toCapability) ρ =
      .family Γ (T.trunc A) := by simp [Truncation.trunc,Term.eval,Truncation.algebra,Truncation.operation,ρ]
  have hlt := (lift_eval M S P T ρ (.var 2) (Truncation.trunc (.var 1)) (.var 3) Γ Δ (T.trunc A) σ rfl ht rfl).trans
    (comparison_value M T A σ)
  change (comp _ _).eval (Truncation.algebra M S P T.toCapability) ρ = _
  simp only [Term.eval,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl hlt
  simp [Truncation.introMap,subTy,Term.eval,FinitaryTerm.fold,Truncation.algebra,Truncation.operation,
    Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl,hlt,ρ,T.intro_sub]

abbrev eliminationSchema (out : Judgment (Fin 6)) : Rule signature where
  parameterCount := 6
  hypotheses := 5
  premise := ![Truncation.family (.var 0) (.var 1),Truncation.family (.var 0) (.var 2),
    Truncation.proposition (.var 0) (.var 2),
    Truncation.term (Truncation.extend (.var 0) (.var 1))
      (subTy (.var 2) (Truncation.weaken (.var 0) (.var 1))) (.var 3),
    substitution (.var 4) (.var 0) (.var 5)]
  conclusion := out
abbrev eliminateSubRule := eliminationSchema (.eq
  (Truncation.subTm (Truncation.eliminate (.var 1) (.var 2) (.var 3))
    (lift (.var 4) (Truncation.trunc (.var 1)) (.var 5)))
  (Truncation.eliminate (subTy (.var 1) (.var 5)) (subTy (.var 2) (.var 5))
    (Truncation.subTm (.var 3) (lift (.var 4) (.var 1) (.var 5)))))

theorem elimination_inputs (out : Judgment (Fin 6)) (ρ : Fin 6 → Value M.toStructuralModel)
    (h : ∀ i, ((eliminationSchema out).premise i).Eval (Truncation.algebra M S P T.toCapability) ρ) :
    ∃ (Γ : M.Context) (A B : M.Family Γ) (_hB : T.proposition B)
      (t : M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A)))
      (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family Γ B,.term (M.extend Γ A) (M.subTy B (M.weaken Γ A)) t,
        .context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 4 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((Truncation.eliminationSchema (.eq (.var 0) (.var 0))).premise i).Eval
      (Truncation.algebra M S P T.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3
  rcases Truncation.elimination_inputs M S P T.toCapability _ ρ₀ h₀ with ⟨Γ,A,B,hB,t,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hBval := congrFun e 2
  have ht := congrFun e 3
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family Γ B at hBval
  change ρ 3 = .term (M.extend Γ A) (M.subTy B (M.weaken Γ A)) t at ht
  rcases h 4 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,hB,t,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem eliminateSub_valid : Satisfies (Truncation.algebra M S P T.toCapability) eliminateSubRule := by
  intro ρ h
  rcases elimination_inputs M S P T _ ρ h with ⟨Γ,A,B,hB,t,Δ,σ,rfl⟩
  let ρ : Fin 6 → Value M.toStructuralModel := ![.context Γ,.family Γ A,.family Γ B,
    .term (M.extend Γ A) (M.subTy B (M.weaken Γ A)) t,.context Δ,.substitution Δ Γ σ]
  have hl := lift_eval M S P T ρ (.var 4) (.var 1) (.var 5) Γ Δ A σ rfl rfl rfl
  have ht : (Truncation.trunc (.var 1)).eval (Truncation.algebra M S P T.toCapability) ρ =
      .family Γ (T.trunc A) := by simp [Truncation.trunc,Term.eval,Truncation.algebra,Truncation.operation,ρ]
  have hlt := (lift_eval M S P T ρ (.var 4) (Truncation.trunc (.var 1)) (.var 5) Γ Δ (T.trunc A) σ rfl ht rfl).trans
    (comparison_value M T A σ)
  let t' := cast (congrArg (M.Section _) (branch_sub_type M.toStructuralModel A B σ)) (M.subTm t (M.lift A σ))
  have hbt : Value.term (M.extend Δ (M.subTy A σ))
      (M.subTy (M.subTy B (M.weaken Γ A)) (M.lift A σ)) (M.subTm t (M.lift A σ)) =
      .term (M.extend Δ (M.subTy A σ)) (M.subTy (M.subTy B σ) (M.weaken Δ (M.subTy A σ))) t' :=
    Value.term_eq (branch_sub_type M.toStructuralModel A B σ) (cast_heq _ _).symm
  change (Truncation.subTm _ _).eval (Truncation.algebra M S P T.toCapability) ρ = _
  simp only [Term.eval,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl hlt
  simp [Truncation.subTm,Truncation.eliminate,subTy,Term.eval,FinitaryTerm.fold,Truncation.algebra,
    Truncation.operation,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
    hl,hlt,hbt,hB,T.proposition_sub B hB σ,ρ]
  exact ⟨eliminate_sub_type M.toStructuralModel T.toCapability A B σ (T.trunc_sub A σ),
    T.eliminate_sub A B hB t σ t' (cast_heq _ _)⟩

inductive Axiom where
  | pi (a : Pi.Reindexing.Axiom)
  | truncSub | propositionSub | introSub | eliminateSub
abbrev rule : Axiom → Rule signature
  | .pi a => (Pi.Reindexing.rule a).inl Truncation.extraSignature
  | .truncSub => truncSubRule
  | .propositionSub => propositionSubRule
  | .introSub => introSubRule
  | .eliminateSub => eliminateSubRule
def theory : Theory signature where
  Axiom := Truncation.theory.Axiom ⊕ Axiom
  rule | .inl a => Truncation.theory.rule a | .inr a => rule a

def retain : RuleInterpretation Truncation.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)
abbrev stablePiTheory := Pi.Reindexing.theory.extend Truncation.extraSignature Truncation.Axiom Truncation.rule
def retainStablePi : RuleInterpretation stablePiTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr a) => .inr (.pi a)
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a <;> rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel) :
    GuardedTheory.Model theory where
  toAlgebra := Truncation.algebra M SS.toCapability PP.toCapability T.toCapability
  rules
    | .inl a => (Truncation.model M SS.toCapability PP.toCapability T.toCapability).rules a
    | .inr (.pi a) => by
      intro ρ h
      change ((Pi.Reindexing.rule a).conclusion.inl Truncation.extraSignature).Eval
        (Truncation.algebra M SS.toCapability PP.toCapability T.toCapability) ρ
      rw [Atom.eval_inl]
      apply (Pi.Reindexing.model M PP SS).rules (.inr a) ρ
      intro i
      have hi := h i
      change (((Pi.Reindexing.rule a).premise i).inl Truncation.extraSignature).Eval
        (Truncation.algebra M SS.toCapability PP.toCapability T.toCapability) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr .truncSub => truncSub_valid M SS.toCapability PP.toCapability T
    | .inr .propositionSub => propositionSub_valid M SS.toCapability PP.toCapability T
    | .inr .introSub => introSub_valid M SS.toCapability PP.toCapability T
    | .inr .eliminateSub => eliminateSub_valid M SS.toCapability PP.toCapability T

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel) :
    retain.reduct (model M T SS PP) = Truncation.model M SS.toCapability PP.toCapability T.toCapability := rfl

def eliminateSubDerivation : Derivation theory (List.ofFn eliminateSubRule.premise) eliminateSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .eliminateSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.Truncation.Reindexing
