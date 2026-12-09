import SquareKit.Internal.DependentJudgments.LocalLogic.Theory
import SquareKit.Internal.DependentJudgments.LocalLogic.Stability
import SquareKit.Internal.DependentJudgments.Proposition.Reindexing

/-! Guarded local-logic substitution retains the stable proposition and indexed-base fragments. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.LocalLogic.Reindexing
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTm)))))))) ![t,σ]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))) ![Γ,A]
abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .generic)))))))) ![Γ,A]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .pair)))))))) ![A,σ,t]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))) ![σ,τ]
abbrev lift (Δ A σ : Expression V) := pairSub A (comp σ (weaken Δ (subTy A σ))) (generic Δ (subTy A σ))
abbrev familySchema (out : Judgment (Fin 5)) : Rule signature where
  parameterCount := 5
  hypotheses := 3
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.family (.var 0) (.var 2),Syntax.substitution (.var 3) (.var 0) (.var 4)]
  conclusion := out
abbrev joinSubRule := familySchema (.eq (subTy (Syntax.join (.var 1) (.var 2)) (.var 4))
  (Syntax.join (subTy (.var 1) (.var 4)) (subTy (.var 2) (.var 4))))
abbrev leftSubRule := familySchema (.eq
  (comp (lift (.var 3) (Syntax.join (.var 1) (.var 2)) (.var 4)) (Syntax.left (subTy (.var 1) (.var 4)) (subTy (.var 2) (.var 4))))
  (comp (Syntax.left (.var 1) (.var 2)) (lift (.var 3) (.var 1) (.var 4))))
abbrev rightSubRule := familySchema (.eq
  (comp (lift (.var 3) (Syntax.join (.var 1) (.var 2)) (.var 4)) (Syntax.right (subTy (.var 1) (.var 4)) (subTy (.var 2) (.var 4))))
  (comp (Syntax.right (.var 1) (.var 2)) (lift (.var 3) (.var 2) (.var 4))))
abbrev falseSubRule : Rule signature where
  parameterCount := 3
  hypotheses := 1
  premise := ![Syntax.substitution (.var 1) (.var 0) (.var 2)]
  conclusion := .eq (subTy (Syntax.falseType (.var 0)) (.var 2)) (Syntax.falseType (.var 1))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Stable M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T.toCapability)
  (R : Proposition.Capability M.toStructuralModel P T.toCapability)
  (L : LocalLogic.Stable M.toStructuralModel T)
theorem lift_eval (ρ : V → Value M.toStructuralModel) (g a s : Expression V)
    (Γ Δ : M.Context) (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (hg : g.eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = .context Δ)
    (ha : a.eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = .family Γ A)
    (hs : s.eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = .substitution Δ Γ σ) :
    (lift g a s).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ =
      .substitution (M.extend Δ (M.subTy A σ)) (M.extend Γ A) (M.toStructuralModel.lift A σ) := by
  simp only [Term.eval, LocalLogic.algebra, IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra] at hg ha hs
  simp only [comp,weaken,subTy,generic,Term.eval,FinitaryTerm.fold,
    LocalLogic.algebra, IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra, Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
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

theorem family_inputs (out : Judgment (Fin 5)) (ρ : Fin 5 → Value M.toStructuralModel)
    (h : ∀ i, ((familySchema out).premise i).Eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ) :
    ∃ (Γ : M.Context) (A B : M.Family Γ) (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family Γ B,.context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 3 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((LocalLogic.familySchema (.eq (.var 0) (.var 0))).premise i).Eval
      (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1
  rcases LocalLogic.family_inputs M S P T.toCapability K R L.toCapability _ ρ₀ h₀ with ⟨Γ,A,B,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hB := congrFun e 2
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family Γ B at hB
  rcases h 2 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem joinSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) joinSubRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,Δ,σ,rfl⟩
  change (subTy (Syntax.join (.var 1) (.var 2)) (.var 4)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) _ = _
  simp [subTy,Syntax.join,Term.eval,LocalLogic.algebra,LocalLogic.operation,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
    Contextual.algebra,DependentJudgments.operation,L.join_sub]

theorem falseSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) falseSubRule := by
  intro ρ h
  rcases h 0 with ⟨Δ,Γ,σ,hΔ,hΓ,hσ⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .context Δ at hΔ
  change ρ 2 = .substitution Δ Γ σ at hσ
  change (subTy (Syntax.falseType (.var 0)) (.var 2)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) _ = _
  simp [subTy,Syntax.falseType,Term.eval,LocalLogic.algebra,LocalLogic.operation,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
    Contextual.algebra,DependentJudgments.operation,hΓ,hΔ,hσ,L.false_sub]

theorem leftSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) leftSubRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,Δ,σ,rfl⟩
  let ρ : Fin 5 → Value M.toStructuralModel := ![.context Γ,.family Γ A,.family Γ B,.context Δ,.substitution Δ Γ σ]
  have hl := lift_eval M S P T K R L ρ (.var 3) (.var 1) (.var 4) Γ Δ A σ rfl rfl rfl
  have hj : (Syntax.join (.var 1) (.var 2)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ =
      .family Γ (L.join A B) := by simp [Syntax.join,Term.eval,LocalLogic.algebra,LocalLogic.operation,ρ]
  have hlj := (lift_eval M S P T K R L ρ (.var 3) (Syntax.join (.var 1) (.var 2)) (.var 4) Γ Δ (L.join A B) σ rfl hj rfl).trans
    (Value.substitution_familyComparison (L.join_sub A B σ) (M.lift (L.join A B) σ))
  change (comp _ _).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = _
  simp only [Term.eval,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl hlj
  simp [Syntax.left,subTy,Term.eval,FinitaryTerm.fold,LocalLogic.algebra,LocalLogic.operation,
    IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,
    Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl,hlj,ρ]
  exact L.left_sub A B σ

theorem rightSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) rightSubRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,Δ,σ,rfl⟩
  let ρ : Fin 5 → Value M.toStructuralModel := ![.context Γ,.family Γ A,.family Γ B,.context Δ,.substitution Δ Γ σ]
  have hl := lift_eval M S P T K R L ρ (.var 3) (.var 2) (.var 4) Γ Δ B σ rfl rfl rfl
  have hj : (Syntax.join (.var 1) (.var 2)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ =
      .family Γ (L.join A B) := by simp [Syntax.join,Term.eval,LocalLogic.algebra,LocalLogic.operation,ρ]
  have hlj := (lift_eval M S P T K R L ρ (.var 3) (Syntax.join (.var 1) (.var 2)) (.var 4) Γ Δ (L.join A B) σ rfl hj rfl).trans
    (Value.substitution_familyComparison (L.join_sub A B σ) (M.lift (L.join A B) σ))
  change (comp _ _).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = _
  simp only [Term.eval,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl hlj
  simp [Syntax.right,subTy,Term.eval,FinitaryTerm.fold,LocalLogic.algebra,LocalLogic.operation,
    IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,
    Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl,hlj,ρ]
  exact L.right_sub A B σ

abbrev eliminationSchema (out : Judgment (Fin 8)) : Rule signature where
  parameterCount := 8
  hypotheses := 7
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.family (.var 0) (.var 2),Syntax.family (.var 0) (.var 3),
    Syntax.proposition (.var 0) (.var 3),
    Syntax.term (Syntax.extend (.var 0) (.var 1)) (subTy (.var 3) (weaken (.var 0) (.var 1))) (.var 4),
    Syntax.term (Syntax.extend (.var 0) (.var 2)) (subTy (.var 3) (weaken (.var 0) (.var 2))) (.var 5),
    Syntax.substitution (.var 6) (.var 0) (.var 7)]
  conclusion := out
abbrev eliminateSubRule := eliminationSchema (.eq
  (subTm (Syntax.eliminate (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
    (lift (.var 6) (Syntax.join (.var 1) (.var 2)) (.var 7)))
  (Syntax.eliminate (subTy (.var 1) (.var 7)) (subTy (.var 2) (.var 7)) (subTy (.var 3) (.var 7))
    (subTm (.var 4) (lift (.var 6) (.var 1) (.var 7))) (subTm (.var 5) (lift (.var 6) (.var 2) (.var 7)))))

theorem elimination_inputs (out : Judgment (Fin 8)) (ρ : Fin 8 → Value M.toStructuralModel)
    (h : ∀ i, ((eliminationSchema out).premise i).Eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ) :
    ∃ (Γ : M.Context) (A B D : M.Family Γ) (_hD : T.proposition D)
      (a : M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)))
      (b : M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B)))
      (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.family Γ A,.family Γ B,.family Γ D,
        .term (M.extend Γ A) (M.subTy D (M.weaken Γ A)) a,
        .term (M.extend Γ B) (M.subTy D (M.weaken Γ B)) b,.context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 6 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((LocalLogic.eliminationSchema (.eq (.var 0) (.var 0))).premise i).Eval
      (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5
  rcases LocalLogic.elimination_inputs M S P T.toCapability K R L.toCapability _ ρ₀ h₀ with ⟨Γ,A,B,D,hD,a,b,e⟩
  have hΓ := congrFun e 0
  have hA := congrFun e 1
  have hB := congrFun e 2
  have hDval := congrFun e 3
  have ha := congrFun e 4
  have hb := congrFun e 5
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family Γ B at hB
  change ρ 3 = .family Γ D at hDval
  change ρ 4 = .term (M.extend Γ A) (M.subTy D (M.weaken Γ A)) a at ha
  change ρ 5 = .term (M.extend Γ B) (M.subTy D (M.weaken Γ B)) b at hb
  rcases h 6 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,D,hD,a,b,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem eliminateSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) eliminateSubRule := by
  intro ρ h
  rcases elimination_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,D,hD,a,b,Δ,σ,rfl⟩
  let ρ : Fin 8 → Value M.toStructuralModel := ![.context Γ,.family Γ A,.family Γ B,.family Γ D,
    .term (M.extend Γ A) (M.subTy D (M.weaken Γ A)) a,
    .term (M.extend Γ B) (M.subTy D (M.weaken Γ B)) b,.context Δ,.substitution Δ Γ σ]
  have hla := lift_eval M S P T K R L ρ (.var 6) (.var 1) (.var 7) Γ Δ A σ rfl rfl rfl
  have hlb := lift_eval M S P T K R L ρ (.var 6) (.var 2) (.var 7) Γ Δ B σ rfl rfl rfl
  have hj : (Syntax.join (.var 1) (.var 2)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ =
      .family Γ (L.join A B) := by simp [Syntax.join,Term.eval,LocalLogic.algebra,LocalLogic.operation,ρ]
  have hlj := (lift_eval M S P T K R L ρ (.var 6) (Syntax.join (.var 1) (.var 2)) (.var 7) Γ Δ (L.join A B) σ rfl hj rfl).trans
    (Value.substitution_familyComparison (L.join_sub A B σ) (M.lift (L.join A B) σ))
  let a' := cast (congrArg (M.Section _) (Truncation.branch_sub_type M.toStructuralModel A D σ)) (M.subTm a (M.lift A σ))
  let b' := cast (congrArg (M.Section _) (Truncation.branch_sub_type M.toStructuralModel B D σ)) (M.subTm b (M.lift B σ))
  have hat : Value.term (M.extend Δ (M.subTy A σ))
      (M.subTy (M.subTy D (M.weaken Γ A)) (M.lift A σ)) (M.subTm a (M.lift A σ)) =
      .term (M.extend Δ (M.subTy A σ)) (M.subTy (M.subTy D σ) (M.weaken Δ (M.subTy A σ))) a' :=
    Value.term_eq (Truncation.branch_sub_type M.toStructuralModel A D σ) (cast_heq _ _).symm
  have hbt : Value.term (M.extend Δ (M.subTy B σ))
      (M.subTy (M.subTy D (M.weaken Γ B)) (M.lift B σ)) (M.subTm b (M.lift B σ)) =
      .term (M.extend Δ (M.subTy B σ)) (M.subTy (M.subTy D σ) (M.weaken Δ (M.subTy B σ))) b' :=
    Value.term_eq (Truncation.branch_sub_type M.toStructuralModel B D σ) (cast_heq _ _).symm
  change (subTm _ _).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = _
  simp only [Term.eval,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hla hlb hlj
  simp [subTm,Syntax.eliminate,subTy,Term.eval,FinitaryTerm.fold,LocalLogic.algebra,LocalLogic.operation,
    IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,
    Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hla,hlb,hlj,hat,hbt,hD,T.proposition_sub D hD σ,ρ]
  exact ⟨M.toStructuralModel.reindexComparison_subTy (L.join A B) D (L.join (M.subTy A σ) (M.subTy B σ)) σ (L.join_sub A B σ),
    L.eliminate_sub A B D hD a b σ a' b' (cast_heq _ _) (cast_heq _ _)⟩

abbrev falseEliminateSubRule : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![Syntax.proposition (.var 0) (.var 1),Syntax.substitution (.var 2) (.var 0) (.var 3)]
  conclusion := .eq (subTm (Syntax.falseEliminate (.var 1)) (lift (.var 2) (Syntax.falseType (.var 0)) (.var 3)))
    (Syntax.falseEliminate (subTy (.var 1) (.var 3)))

theorem falseEliminateSub_valid : Satisfies (LocalLogic.algebra M S P T.toCapability K R L.toCapability) falseEliminateSubRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,D,hΓ,hDval,hD⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ D at hDval
  rcases h 1 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  change ρ 2 = .context Δ at hΔ
  change ρ 3 = .substitution Δ Γ' σ at hσ
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  have hf : (Syntax.falseType (.var 0)).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ =
      .family Γ (L.falseType Γ) := by simp [Syntax.falseType,Term.eval,LocalLogic.algebra,LocalLogic.operation,hΓ]
  have hlf := (lift_eval M S P T K R L ρ (.var 2) (Syntax.falseType (.var 0)) (.var 3) Γ Δ (L.falseType Γ) σ hΔ hf hσ).trans
    (Value.substitution_familyComparison (L.false_sub σ) (M.lift (L.falseType Γ) σ))
  change (subTm _ _).eval (LocalLogic.algebra M S P T.toCapability K R L.toCapability) ρ = _
  simp only [Term.eval,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hlf hDval hσ
  simp [Syntax.falseEliminate,subTy,Term.eval,FinitaryTerm.fold,LocalLogic.algebra,LocalLogic.operation,
    IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,
    Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hlf,hDval,hσ,hD,T.proposition_sub D hD σ]
  exact ⟨M.toStructuralModel.reindexComparison_subTy (L.falseType Γ) D (L.falseType Δ) σ (L.false_sub σ),
    L.falseEliminate_sub D hD σ⟩

inductive Axiom where
  | proposition (a : Proposition.Reindexing.Axiom)
  | falseSub | joinSub | leftSub | rightSub | eliminateSub | falseEliminateSub
abbrev rule : Axiom → Rule signature
  | .proposition a => ((Proposition.Reindexing.rule a).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature
  | .falseSub => falseSubRule
  | .joinSub => joinSubRule
  | .leftSub => leftSubRule
  | .rightSub => rightSubRule
  | .eliminateSub => eliminateSubRule
  | .falseEliminateSub => falseEliminateSubRule
def theory : Theory signature where
  Axiom := LocalLogic.theory.Axiom ⊕ Axiom
  rule | .inl a => LocalLogic.theory.rule a | .inr a => rule a

def retain : RuleInterpretation LocalLogic.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)
abbrev stablePropositionTheory := (Proposition.Reindexing.theory.extend IndexedBase.extraSignature IndexedBase.Axiom IndexedBase.rule).extend
  LocalLogic.extraSignature LocalLogic.Axiom LocalLogic.rule
def retainStableProposition : RuleInterpretation stablePropositionTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
      | .inl (.inl (.inr a)) => .inr (.proposition a)
      | .inl (.inr a) => .inl (.inl (.inr a))
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a with
          | inl a => cases a <;> rfl
          | inr a => rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) (LL : LocalLogic.Stable M.toStructuralModel TT) :
    GuardedTheory.Model theory where
  toAlgebra := LocalLogic.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability
  rules
    | .inl a => (LocalLogic.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability).rules a
    | .inr (.proposition a) => by
      intro ρ h
      change (((Proposition.Reindexing.rule a).conclusion.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).Eval
        (LocalLogic.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability) ρ
      rw [Atom.eval_inl,Atom.eval_inl]
      apply (Proposition.Reindexing.model M SS PP TT KK RR).rules (.inr a) ρ
      intro i
      have hi := h i
      change ((((Proposition.Reindexing.rule a).premise i).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).Eval
        (LocalLogic.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability) ρ at hi
      rw [Atom.eval_inl,Atom.eval_inl] at hi
      exact hi
    | .inr .falseSub => falseSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL
    | .inr .joinSub => joinSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL
    | .inr .leftSub => leftSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL
    | .inr .rightSub => rightSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL
    | .inr .eliminateSub => eliminateSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL
    | .inr .falseEliminateSub => falseEliminateSub_valid M SS.toCapability PP.toCapability TT KK.toCapability RR.toCapability LL

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) (LL : LocalLogic.Stable M.toStructuralModel TT) :
    retain.reduct (model M SS PP TT KK RR LL) =
      LocalLogic.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability := rfl

def eliminateSubDerivation : Derivation theory (List.ofFn eliminateSubRule.premise) eliminateSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .eliminateSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d

def falseEliminateSubDerivation : Derivation theory (List.ofFn falseEliminateSubRule.premise) falseEliminateSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .falseEliminateSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.LocalLogic.Reindexing
