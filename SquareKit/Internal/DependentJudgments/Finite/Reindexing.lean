import SquareKit.Internal.DependentJudgments.Finite.Theory
import SquareKit.Internal.DependentJudgments.Finite.Stability
import SquareKit.Internal.DependentJudgments.LocalLogic.Reindexing

/-! Contextual finite rules retain the stable local-logic source theory. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Reindexing
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTm))))))))) ![t,σ]
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .substitution))))))))) ![Δ,Γ,σ]
abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .generic))))))))) ![Γ,A]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .pair))))))))) ![A,σ,t]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp))))))))) ![σ,τ]
abbrev lift (Δ A σ : Expression V) := pairSub A (comp σ (Syntax.weaken Δ (Syntax.subTy A σ))) (generic Δ (Syntax.subTy A σ))
abbrev contextSchema (out : Judgment (Fin 3)) : Rule signature where
  parameterCount := 3
  hypotheses := 1
  premise := ![substitution (.var 1) (.var 0) (.var 2)]
  conclusion := out
abbrev numeralSubRule (n : Nat) := contextSchema (.eq (subTm (Syntax.numeral (.var 0) n) (.var 2)) (Syntax.numeral (.var 1) n))
abbrev oneSubRule := contextSchema (.eq (subTm (Syntax.onePoint (.var 0)) (.var 2)) (Syntax.onePoint (.var 1)))
abbrev zeroSubRule := contextSchema (.eq
  (subTm (Syntax.zeroFalse (.var 0)) (lift (.var 1) (Syntax.fiber (Syntax.numeral (.var 0) 0)) (.var 2)))
  (Syntax.zeroFalse (.var 1)))
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Stable M.toStructuralModel) (T : Truncation.Stable M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T.toCapability)
  (R : Proposition.Capability M.toStructuralModel P.toCapability T.toCapability)
  (L : LocalLogic.Stable M.toStructuralModel T)
  (F : Finite.Stable M.toStructuralModel P T L)

theorem context_inputs (out : Judgment (Fin 3)) (ρ : Fin 3 → Value M.toStructuralModel)
    (h : ∀ i, ((contextSchema out).premise i).Eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ) :
    ∃ (Γ Δ : M.Context) (σ : M.Substitution Δ Γ), ρ = ![.context Γ,.context Δ,.substitution Δ Γ σ] := by
  rcases h 0 with ⟨Δ,Γ,σ,hΔ,hΓ,hσ⟩
  refine ⟨Γ,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem numeralSub_valid (n : Nat) : Satisfies (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) (numeralSubRule n) := by
  intro ρ h
  rcases context_inputs M S P T K R L F _ ρ h with ⟨Γ,Δ,σ,rfl⟩
  change (subTm _ _).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) _ = _
  simp [subTm,Syntax.numeral,Term.eval,Finite.algebra,Finite.operation,LocalLogic.algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation]
  exact ⟨M.base_sub σ,F.numeral_sub n σ⟩

theorem oneSub_valid : Satisfies (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) oneSubRule := by
  intro ρ h
  rcases context_inputs M S P T K R L F _ ρ h with ⟨Γ,Δ,σ,rfl⟩
  change (subTm _ _).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) _ = _
  simp [subTm,Syntax.onePoint,Term.eval,Finite.algebra,Finite.operation,LocalLogic.algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation]
  exact ⟨numeralFiber_sub M.toStructuralModel P T L F.toCapability 1 σ (F.numeral_sub 1 σ),F.onePoint_sub σ⟩

theorem lift_eval (ρ : V → Value M.toStructuralModel) (g a s : Expression V)
    (Γ Δ : M.Context) (A : M.Family Γ) (σ : M.Substitution Δ Γ)
    (hg : g.eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ = .context Δ)
    (ha : a.eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ = .family Γ A)
    (hs : s.eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ = .substitution Δ Γ σ) :
    (lift g a s).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ =
      .substitution (M.extend Δ (M.subTy A σ)) (M.extend Γ A) (M.toStructuralModel.lift A σ) := by
  simp only [Term.eval,Finite.algebra,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hg ha hs
  simp only [comp,Syntax.weaken,Syntax.subTy,generic,Term.eval,FinitaryTerm.fold,
    Finite.algebra,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,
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

theorem zeroSub_valid : Satisfies (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) zeroSubRule := by
  intro ρ h
  rcases context_inputs M S P T K R L F _ ρ h with ⟨Γ,Δ,σ,rfl⟩
  let ρ : Fin 3 → Value M.toStructuralModel := ![.context Γ,.context Δ,.substitution Δ Γ σ]
  have hf : (Syntax.fiber (Syntax.numeral (.var 0) 0)).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ =
      .family Γ (M.fiber (F.numeral Γ 0)) := by
    simp [Syntax.fiber,Syntax.numeral,Term.eval,Finite.algebra,Finite.operation,LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,ρ]
  have he := numeralFiber_sub M.toStructuralModel P T L F.toCapability 0 σ (F.numeral_sub 0 σ)
  have hl := (lift_eval M S P T K R L F ρ (.var 1) (Syntax.fiber (Syntax.numeral (.var 0) 0)) (.var 2)
    Γ Δ (M.fiber (F.numeral Γ 0)) σ rfl hf rfl).trans (Value.substitution_familyComparison he (M.lift (M.fiber (F.numeral Γ 0)) σ))
  change (subTm _ _).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ = _
  simp only [Term.eval,Finite.algebra,LocalLogic.algebra,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra] at hl
  simp [Syntax.zeroFalse,Term.eval,FinitaryTerm.fold,Finite.algebra,Finite.operation,LocalLogic.algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hl,ρ]
  refine ⟨?_,F.zeroFalse_sub σ⟩
  change M.subTy (M.subTy (L.falseType Γ) (M.weaken Γ (M.fiber (F.numeral Γ 0))))
    (M.reindexComparison _ _ σ he) = _
  rw [M.reindexComparison_subTy,L.false_sub]

abbrev decisionSchema (out : Judgment (Fin 6)) : Rule signature where
  parameterCount := 6
  hypotheses := 4
  premise := ![Syntax.term (.var 0) (Syntax.base (.var 0)) (.var 1),
    Syntax.term (.var 0) (Syntax.fiber (.var 1)) (.var 2),Syntax.term (.var 0) (Syntax.fiber (.var 1)) (.var 3),
    substitution (.var 4) (.var 0) (.var 5)]
  conclusion := out
abbrev decisionSubRule := decisionSchema (.eq (subTm (Syntax.decide (.var 1) (.var 2) (.var 3)) (.var 5))
  (Syntax.decide (subTm (.var 1) (.var 5)) (subTm (.var 2) (.var 5)) (subTm (.var 3) (.var 5))))

theorem decision_inputs (out : Judgment (Fin 6)) (ρ : Fin 6 → Value M.toStructuralModel)
    (h : ∀ i, ((decisionSchema out).premise i).Eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ) :
    ∃ (Γ : M.Context) (n : M.Section Γ (M.base Γ)) (x y : M.Section Γ (M.fiber n))
      (Δ : M.Context) (σ : M.Substitution Δ Γ),
      ρ = ![.context Γ,.term Γ (M.base Γ) n,.term Γ (M.fiber n) x,.term Γ (M.fiber n) y,
        .context Δ,.substitution Δ Γ σ] := by
  let ρ₀ : Fin 4 → Value M.toStructuralModel := fun i => ρ (i.castAdd 2)
  have h₀ : ∀ i, ((Finite.decisionSchema (.eq (.var 0) (.var 0))).premise i).Eval
      (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) ρ₀ := by
    intro i;fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2
  rcases Finite.decision_inputs M S P.toCapability T.toCapability K R L.toCapability F.toCapability _ ρ₀ h₀ with ⟨Γ,n,x,y,e⟩
  have hΓ := congrFun e 0
  have hn := congrFun e 1
  have hx := congrFun e 2
  have hy := congrFun e 3
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .term Γ (M.base Γ) n at hn
  change ρ 2 = .term Γ (M.fiber n) x at hx
  change ρ 3 = .term Γ (M.fiber n) y at hy
  rcases h 3 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,n,x,y,Δ,σ,?_⟩
  funext i;fin_cases i <;> assumption

theorem decisionSub_valid : Satisfies (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) decisionSubRule := by
  intro ρ h
  rcases decision_inputs M S P T K R L F _ ρ h with ⟨Γ,n,x,y,Δ,σ,rfl⟩
  let n' := cast (congrArg (M.Section Δ) (M.base_sub σ)) (M.subTm n σ)
  let x' := cast (congrArg (M.Section Δ) (M.fiber_sub n σ)) (M.subTm x σ)
  let y' := cast (congrArg (M.Section Δ) (M.fiber_sub n σ)) (M.subTm y σ)
  have hn : Value.term Δ (M.subTy (M.base Γ) σ) (M.subTm n σ) = .term Δ (M.base Δ) n' :=
    Value.term_eq (M.base_sub σ) (cast_heq _ _).symm
  have hx : Value.term Δ (M.subTy (M.fiber n) σ) (M.subTm x σ) = .term Δ (M.fiber n') x' :=
    Value.term_eq (M.fiber_sub n σ) (cast_heq _ _).symm
  have hy : Value.term Δ (M.subTy (M.fiber n) σ) (M.subTm y σ) = .term Δ (M.fiber n') y' :=
    Value.term_eq (M.fiber_sub n σ) (cast_heq _ _).symm
  change (subTm _ _).eval (Finite.algebra M S P.toCapability T.toCapability K R L.toCapability F.toCapability) _ = _
  simp [subTm,Syntax.decide,Term.eval,FinitaryTerm.fold,Finite.algebra,Finite.operation,LocalLogic.algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hn,hx,hy]
  refine ⟨?_,F.decide_sub n x y σ n' x' y' (cast_heq _ _) (cast_heq _ _) (cast_heq _ _)⟩
  apply (Finite.decisionType_sub M.toStructuralModel P T L (M.fiber n) x y σ).trans
  exact Finite.decisionType_congr M.toStructuralModel P T L (M.fiber_sub n σ)
    (cast_heq _ _).symm (cast_heq _ _).symm

inductive Axiom where
  | localLogic (a : LocalLogic.Reindexing.Axiom)
  | numeralSub (n : Nat) | oneSub | zeroSub | decisionSub
abbrev rule : Axiom → Rule signature
  | .localLogic a => (LocalLogic.Reindexing.rule a).inl Finite.extraSignature
  | .numeralSub n => numeralSubRule n
  | .oneSub => oneSubRule
  | .zeroSub => zeroSubRule
  | .decisionSub => decisionSubRule
def theory : Theory signature where
  Axiom := Finite.theory.Axiom ⊕ Axiom
  rule | .inl a => Finite.theory.rule a | .inr a => rule a

def retain : RuleInterpretation Finite.theory theory :=
  RuleInterpretation.ofRuleMap Sum.inl (fun _ => rfl)
abbrev stableLocalLogicTheory := LocalLogic.Reindexing.theory.extend Finite.extraSignature Finite.Axiom Finite.rule
def retainStableLocalLogic : RuleInterpretation stableLocalLogicTheory theory :=
  RuleInterpretation.ofRuleMap
    (fun a => match a with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr a) => .inr (.localLogic a)
      | .inr a => .inl (.inr a)) (by intro a; cases a with
        | inl a => cases a <;> rfl
        | inr a => rfl)

def model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) (LL : LocalLogic.Stable M.toStructuralModel TT)
    (FF : Finite.Stable M.toStructuralModel PP TT LL) : GuardedTheory.Model theory where
  toAlgebra := Finite.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability FF.toCapability
  rules
    | .inl a => (Finite.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability FF.toCapability).rules a
    | .inr (.localLogic a) => by
      intro ρ h
      change ((LocalLogic.Reindexing.rule a).conclusion.inl Finite.extraSignature).Eval
        (Finite.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability FF.toCapability) ρ
      rw [Atom.eval_inl]
      apply (LocalLogic.Reindexing.model M SS PP TT KK RR LL).rules (.inr a) ρ
      intro i
      have hi := h i
      change (((LocalLogic.Reindexing.rule a).premise i).inl Finite.extraSignature).Eval
        (Finite.algebra M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability FF.toCapability) ρ at hi
      rw [Atom.eval_inl] at hi
      exact hi
    | .inr (.numeralSub n) => numeralSub_valid M SS.toCapability PP TT KK.toCapability RR.toCapability LL FF n
    | .inr .oneSub => oneSub_valid M SS.toCapability PP TT KK.toCapability RR.toCapability LL FF
    | .inr .zeroSub => zeroSub_valid M SS.toCapability PP TT KK.toCapability RR.toCapability LL FF
    | .inr .decisionSub => decisionSub_valid M SS.toCapability PP TT KK.toCapability RR.toCapability LL FF

theorem forget_model (SS : Sigma.Stable M.toStructuralModel) (PP : Pi.Stable M.toStructuralModel)
    (TT : Truncation.Stable M.toStructuralModel) (KK : PredicateCode.Stable M.toStructuralModel TT.toCapability)
    (RR : Proposition.Stable M.toStructuralModel PP TT) (LL : LocalLogic.Stable M.toStructuralModel TT)
    (FF : Finite.Stable M.toStructuralModel PP TT LL) :
    retain.reduct (model M SS PP TT KK RR LL FF) =
      Finite.model M SS.toCapability PP.toCapability TT.toCapability KK.toCapability RR.toCapability LL.toCapability FF.toCapability := rfl

def decisionSubDerivation : Derivation theory (List.ofFn decisionSubRule.premise) decisionSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .decisionSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d

def zeroSubDerivation : Derivation theory (List.ofFn zeroSubRule.premise) zeroSubRule.conclusion := by
  have d := Derivation.rule (T := theory) (.inr .zeroSub) Term.var
    (fun i => Derivation.hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simpa only [Atom.subst_id,theory,rule] using d
end SquareKit.Internal.DependentJudgments.Finite.Reindexing
