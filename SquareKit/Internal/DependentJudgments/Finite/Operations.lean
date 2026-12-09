import SquareKit.Internal.DependentJudgments.Finite.Syntax
import SquareKit.Internal.DependentJudgments.Finite.Capability

/-! The finite interpretation checks typed bounds and inhabitants before forming decisions. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
def operation (M : StructuralModel.{u}) (P : Pi.Capability M) (T : Truncation.Capability M)
    (L : LocalLogic.Capability M T) (F : Capability M P T L)
    (op : Operation) (args : Fin op.arity → Value M) : Value M :=
  match op with
  | .numeral n => match args 0 with
    | .context Γ => .term Γ (M.base Γ) (F.numeral Γ n)
    | _ => .invalid
  | .zeroFalse => match args 0 with
    | .context Γ => .term (M.extend Γ (M.fiber (F.numeral Γ 0)))
        (M.subTy (L.falseType Γ) (M.weaken Γ (M.fiber (F.numeral Γ 0)))) (F.zeroFalse Γ)
    | _ => .invalid
  | .onePoint => match args 0 with
    | .context Γ => .term Γ (M.fiber (F.numeral Γ 1)) (F.onePoint Γ)
    | _ => .invalid
  | .decide => match args 0 with
    | .term Γ _ _ => match (args 0).termAt Γ (M.base Γ) with
      | none => .invalid
      | some n => match (args 1).termAt Γ (M.fiber n),(args 2).termAt Γ (M.fiber n) with
        | some x,some y => .term Γ (decisionType M P T L (M.fiber n) x y) (F.decide n x y)
        | _,_ => .invalid
    | _ => .invalid
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (R : Proposition.Capability M.toStructuralModel P T)
  (L : LocalLogic.Capability M.toStructuralModel T) (F : Capability M.toStructuralModel P T L)
def algebra : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (LocalLogic.algebra M S P T K R L).operation op
            | .inr op => operation M.toStructuralModel P T L F op
  Predicate | .inl p => (LocalLogic.algebra M S P T K R L).Predicate p | .inr p => nomatch p

theorem numeral_valid (n : Nat) : Satisfies (algebra M S P T K R L F) (numeralRule n) := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,M.base Γ,F.numeral Γ n,hΓ,?_,?_⟩ <;>
    simp [Syntax.base,Syntax.numeral,Term.eval,algebra,operation,LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,hΓ]

theorem zero_valid : Satisfies (algebra M S P T K R L F) zeroRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨M.extend Γ (M.fiber (F.numeral Γ 0)),
    M.subTy (L.falseType Γ) (M.weaken Γ (M.fiber (F.numeral Γ 0))),F.zeroFalse Γ,?_,?_,?_⟩ <;>
    simp [Syntax.extend,Syntax.subTy,Syntax.weaken,Syntax.falseType,Syntax.fiber,Syntax.numeral,Syntax.zeroFalse,
      Term.eval,algebra,operation,LocalLogic.algebra,LocalLogic.operation,IndexedBase.algebra,IndexedBase.operation,
      Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,
      DependentJudgments.operation,hΓ]
theorem one_valid : Satisfies (algebra M S P T K R L F) oneRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,M.fiber (F.numeral Γ 1),F.onePoint Γ,hΓ,?_,?_⟩ <;>
    simp [Syntax.fiber,Syntax.numeral,Syntax.onePoint,Term.eval,algebra,operation,LocalLogic.algebra,
      IndexedBase.algebra,IndexedBase.operation,hΓ]
theorem oneProposition_valid : Satisfies (algebra M S P T K R L F) onePropositionRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,M.fiber (F.numeral Γ 1),hΓ,?_,F.one_proposition Γ⟩
  simp [Syntax.fiber,Syntax.numeral,Term.eval,algebra,operation,LocalLogic.algebra,
    IndexedBase.algebra,IndexedBase.operation,hΓ]

theorem decision_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((decisionSchema out).premise i).Eval (algebra M S P T K R L F) ρ) :
    ∃ (Γ : M.Context) (n : M.Section Γ (M.base Γ)) (x y : M.Section Γ (M.fiber n)),
      ρ = ![.context Γ,.term Γ (M.base Γ) n,.term Γ (M.fiber n) x,.term Γ (M.fiber n) y] := by
  have hn0 : (IndexedBase.Syntax.term (.var 0) (IndexedBase.Syntax.base (.var 0)) (.var 1)).Eval
      (IndexedBase.algebra M S P T K R) ![ρ 0,ρ 1] := h 0
  rcases IndexedBase.term_input M S P T K R _ (.var 0) (.var 1) hn0 with ⟨Γ,n,hΓ,hn⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .term Γ (M.base Γ) n at hn
  have hf : (Syntax.fiber (.var 1)).eval (algebra M S P T K R L F) ρ = .family Γ (M.fiber n) := by
    simp [Syntax.fiber,Term.eval,algebra,LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,hn]
  rcases h 1 with ⟨Γx,A,x,hΓx,hA,hx⟩
  change ρ 0 = .context Γx at hΓx
  cases Value.context.inj (hΓx.symm.trans hΓ)
  change (Syntax.fiber (.var 1)).eval (algebra M S P T K R L F) ρ = .family Γ A at hA
  rw [hf] at hA
  have eA := eq_of_heq (Value.family.inj hA).2
  subst A
  change ρ 2 = .term Γ (M.fiber n) x at hx
  rcases h 2 with ⟨Γy,B,y,hΓy,hB,hy⟩
  change ρ 0 = .context Γy at hΓy
  cases Value.context.inj (hΓy.symm.trans hΓ)
  change (Syntax.fiber (.var 1)).eval (algebra M S P T K R L F) ρ = .family Γ B at hB
  rw [hf] at hB
  have eB := eq_of_heq (Value.family.inj hB).2
  subst B
  change ρ 3 = .term Γ (M.fiber n) y at hy
  refine ⟨Γ,n,x,y,?_⟩
  funext i; fin_cases i <;> assumption

theorem decision_valid : Satisfies (algebra M S P T K R L F) decisionRule := by
  intro ρ h
  rcases decision_inputs M S P T K R L F _ ρ h with ⟨Γ,n,x,y,rfl⟩
  refine ⟨Γ,decisionType M.toStructuralModel P T L (M.fiber n) x y,F.decide n x y,rfl,?_,?_⟩ <;>
    simp [Syntax.decisionType,Syntax.identity,Syntax.fiber,Syntax.join,Syntax.pi,Syntax.subTy,
      Syntax.falseType,Syntax.weaken,Syntax.decide,Term.eval,algebra,operation,LocalLogic.algebra,
      LocalLogic.operation,LocalLogic.inputs,IndexedBase.algebra,IndexedBase.operation,Proposition.algebra,
      PredicateCode.algebra,Truncation.algebra,Pi.algebra,Pi.operation,Sigma.algebra,Contextual.algebra,
      Contextual.operation,DependentJudgments.operation,decisionType]
theorem identityProposition_valid : Satisfies (algebra M S P T K R L F) identityPropositionRule := by
  intro ρ h
  rcases decision_inputs M S P T K R L F _ ρ h with ⟨Γ,n,x,y,rfl⟩
  refine ⟨Γ,M.identity (M.fiber n) x y,rfl,?_,F.identity_proposition n x y⟩
  simp [Syntax.identity,Syntax.fiber,Term.eval,algebra,LocalLogic.algebra,
    IndexedBase.algebra,IndexedBase.operation,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,Contextual.operation]

end SquareKit.Internal.DependentJudgments.Finite
