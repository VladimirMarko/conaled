import SquareKit.Internal.DependentJudgments.LocalLogic.Syntax
import SquareKit.Internal.DependentJudgments.LocalLogic.Capability

/-! Typed local-logic inputs and validity of guarded rules. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.LocalLogic
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
structure Families (M : StructuralModel.{u}) where
  context : M.Context
  first : M.Family context
  second : M.Family context

def inputs (M : StructuralModel.{u}) (a b : Value M) : Option (Families M) :=
  match a with
  | .family Γ A => (b.familyAt Γ).map (fun B => ⟨Γ,A,B⟩)
  | _ => none
@[simp] theorem inputs_values (M : StructuralModel.{u}) (Γ : M.Context) (A B : M.Family Γ) :
    inputs M (.family Γ A) (.family Γ B) = some ⟨Γ,A,B⟩ := by simp [inputs]

def operation (M : StructuralModel.{u}) (T : Truncation.Capability M) (L : Capability M T)
    (op : Operation) (args : Fin op.arity → Value M) : Value M := by
  classical
  exact match op with
  | .falseType => match args 0 with
    | .context Γ => .family Γ (L.falseType Γ)
    | _ => .invalid
  | .falseEliminate => match args 0 with
    | .family Γ D => if h : T.proposition D then
        .term (M.extend Γ (L.falseType Γ)) (M.subTy D (M.weaken Γ (L.falseType Γ))) (L.falseEliminate D h)
      else .invalid
    | _ => .invalid
  | .join => match inputs M (args 0) (args 1) with
    | some f => .family f.context (L.join f.first f.second)
    | none => .invalid
  | .left => match inputs M (args 0) (args 1) with
    | some f => .substitution (M.extend f.context f.first) (M.extend f.context (L.join f.first f.second)) (L.left f.first f.second)
    | none => .invalid
  | .right => match inputs M (args 0) (args 1) with
    | some f => .substitution (M.extend f.context f.second) (M.extend f.context (L.join f.first f.second)) (L.right f.first f.second)
    | none => .invalid
  | .eliminate => match inputs M (args 0) (args 1) with
    | none => .invalid
    | some f => match (args 2).familyAt f.context with
      | none => .invalid
      | some D => if h : T.proposition D then
          match (args 3).termAt (M.extend f.context f.first) (M.subTy D (M.weaken f.context f.first)),
            (args 4).termAt (M.extend f.context f.second) (M.subTy D (M.weaken f.context f.second)) with
          | some a,some b => .term (M.extend f.context (L.join f.first f.second))
              (M.subTy D (M.weaken f.context (L.join f.first f.second))) (L.eliminate f.first f.second D h a b)
          | _,_ => .invalid
        else .invalid

variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (R : Proposition.Capability M.toStructuralModel P T)
  (L : Capability M.toStructuralModel T)
def algebra : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (IndexedBase.algebra M S P T K R).operation op | .inr op => operation M.toStructuralModel T L op
  Predicate | .inl p => (IndexedBase.algebra M S P T K R).Predicate p | .inr p => nomatch p

theorem false_valid : Satisfies (algebra M S P T K R L) falseRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,L.falseType Γ,hΓ,?_⟩
  simp [Syntax.falseType,Term.eval,algebra,operation,hΓ]
theorem falseProposition_valid : Satisfies (algebra M S P T K R L) falsePropositionRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,L.falseType Γ,hΓ,?_,L.false_proposition Γ⟩
  simp [Syntax.falseType,Term.eval,algebra,operation,hΓ]

theorem falseElimination_valid : Satisfies (algebra M S P T K R L) falseEliminationRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,D,hΓ,hD,hp⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ D at hD
  refine ⟨M.extend Γ (L.falseType Γ),M.subTy D (M.weaken Γ (L.falseType Γ)),L.falseEliminate D hp,?_,?_,?_⟩ <;>
    simp [Syntax.falseType,Syntax.falseEliminate,Syntax.extend,Syntax.subTy,Syntax.weaken,Term.eval,
      algebra,operation,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
      Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hΓ,hD,hp]

theorem family_inputs (out : Judgment (Fin 3)) (ρ : Fin 3 → Value M.toStructuralModel)
    (h : ∀ i, ((familySchema out).premise i).Eval (algebra M S P T K R L) ρ) :
    ∃ (Γ : M.Context) (A B : M.Family Γ), ρ = ![.context Γ,.family Γ A,.family Γ B] := by
  rcases h 0 with ⟨Γ,A,hΓ,hA⟩
  rcases h 1 with ⟨Γ',B,hΓ',hB⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  refine ⟨Γ,A,B,?_⟩
  funext i; fin_cases i <;> assumption

theorem join_valid : Satisfies (algebra M S P T K R L) joinRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,rfl⟩
  refine ⟨Γ,L.join A B,rfl,?_⟩
  simp [Syntax.join,Term.eval,algebra,operation]
theorem joinProposition_valid : Satisfies (algebra M S P T K R L) joinPropositionRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,rfl⟩
  refine ⟨Γ,L.join A B,rfl,?_,L.join_proposition A B⟩
  simp [Syntax.join,Term.eval,algebra,operation]
theorem left_valid : Satisfies (algebra M S P T K R L) leftRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,rfl⟩
  refine ⟨M.extend Γ A,M.extend Γ (L.join A B),L.left A B,?_,?_,?_⟩ <;>
    simp [Syntax.join,Syntax.left,Syntax.extend,Term.eval,algebra,operation,IndexedBase.algebra,
      Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
      Contextual.algebra,DependentJudgments.operation]
theorem right_valid : Satisfies (algebra M S P T K R L) rightRule := by
  intro ρ h
  rcases family_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,rfl⟩
  refine ⟨M.extend Γ B,M.extend Γ (L.join A B),L.right A B,?_,?_,?_⟩ <;>
    simp [Syntax.join,Syntax.right,Syntax.extend,Term.eval,algebra,operation,IndexedBase.algebra,
      Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
      Contextual.algebra,DependentJudgments.operation]

theorem elimination_inputs (out : Judgment (Fin 6)) (ρ : Fin 6 → Value M.toStructuralModel)
    (h : ∀ i, ((eliminationSchema out).premise i).Eval (algebra M S P T K R L) ρ) :
    ∃ (Γ : M.Context) (A B D : M.Family Γ) (_hD : T.proposition D)
      (a : M.Section (M.extend Γ A) (M.subTy D (M.weaken Γ A)))
      (b : M.Section (M.extend Γ B) (M.subTy D (M.weaken Γ B))),
      ρ = ![.context Γ,.family Γ A,.family Γ B,.family Γ D,
        .term (M.extend Γ A) (M.subTy D (M.weaken Γ A)) a,
        .term (M.extend Γ B) (M.subTy D (M.weaken Γ B)) b] := by
  let ρa : Fin 4 → Value M.toStructuralModel := ![ρ 0,ρ 1,ρ 3,ρ 4]
  let ρb : Fin 4 → Value M.toStructuralModel := ![ρ 0,ρ 2,ρ 3,ρ 5]
  have ha : ∀ i, ((Truncation.eliminationSchema (.eq (.var 0) (.var 0))).premise i).Eval (Truncation.algebra M S P T) ρa := by
    intro i; fin_cases i
    · exact h 0
    · exact h 2
    · exact h 3
    · exact h 4
  have hb : ∀ i, ((Truncation.eliminationSchema (.eq (.var 0) (.var 0))).premise i).Eval (Truncation.algebra M S P T) ρb := by
    intro i; fin_cases i
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 5
  rcases Truncation.elimination_inputs M S P T _ ρa ha with ⟨Γ,A,D,hD,a,ea⟩
  rcases Truncation.elimination_inputs M S P T _ ρb hb with ⟨Γ',B,D',_,b,eb⟩
  have hΓ := congrFun ea 0
  have hA := congrFun ea 1
  have hDval := congrFun ea 2
  have haval := congrFun ea 3
  have hΓ' := congrFun eb 0
  have hB := congrFun eb 1
  have hDval' := congrFun eb 2
  have hbval := congrFun eb 3
  change ρ 0 = .context Γ at hΓ
  change ρ 0 = .context Γ' at hΓ'
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family Γ' B at hB
  change ρ 3 = .family Γ D at hDval
  change ρ 3 = .family Γ' D' at hDval'
  change ρ 4 = .term (M.extend Γ A) (M.subTy D (M.weaken Γ A)) a at haval
  change ρ 5 = .term (M.extend Γ' B) (M.subTy D' (M.weaken Γ' B)) b at hbval
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  have eD := eq_of_heq (Value.family.inj (hDval'.symm.trans hDval)).2
  subst D'
  refine ⟨Γ,A,B,D,hD,a,b,?_⟩
  funext i; fin_cases i <;> assumption

theorem elimination_valid : Satisfies (algebra M S P T K R L) eliminationRule := by
  intro ρ h
  rcases elimination_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,D,hD,a,b,rfl⟩
  refine ⟨M.extend Γ (L.join A B),M.subTy D (M.weaken Γ (L.join A B)),L.eliminate A B D hD a b,?_,?_,?_⟩ <;>
    simp [Syntax.join,Syntax.eliminate,Syntax.extend,Syntax.subTy,Syntax.weaken,Term.eval,
      algebra,operation,IndexedBase.algebra,Proposition.algebra,PredicateCode.algebra,
      Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hD]

theorem betaLeft_valid : Satisfies (algebra M S P T K R L) betaLeftRule := by
  intro ρ h
  rcases elimination_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,D,hD,a,b,rfl⟩
  change (Syntax.subTm _ _).eval (algebra M S P T K R L) _ = _
  simp [Syntax.eliminate,Syntax.left,Term.eval,FinitaryTerm.fold,algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
    Contextual.algebra,operation,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,inputs_values,
    Value.familyAt_family,dite_eq_left hD,Value.termAt_term,DependentJudgments.operation,Value.termIn_term]
  constructor
  · rw [M.subTy_comp,L.left_over]
  · exact L.betaLeft A B D hD a b

theorem betaRight_valid : Satisfies (algebra M S P T K R L) betaRightRule := by
  intro ρ h
  rcases elimination_inputs M S P T K R L _ ρ h with ⟨Γ,A,B,D,hD,a,b,rfl⟩
  change (Syntax.subTm _ _).eval (algebra M S P T K R L) _ = _
  simp [Syntax.eliminate,Syntax.right,Term.eval,FinitaryTerm.fold,algebra,IndexedBase.algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
    Contextual.algebra,operation,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,inputs_values,
    Value.familyAt_family,dite_eq_left hD,Value.termAt_term,DependentJudgments.operation,Value.termIn_term]
  constructor
  · rw [M.subTy_comp,L.right_over]
  · exact L.betaRight A B D hD a b
end SquareKit.Internal.DependentJudgments.LocalLogic
