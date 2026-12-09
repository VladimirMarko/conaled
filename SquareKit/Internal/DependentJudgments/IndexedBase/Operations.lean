import SquareKit.Internal.DependentJudgments.IndexedBase.Syntax

/-! Base and fiber interpretation uses the existing structural model fields and substitution laws. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.IndexedBase
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
def operation (M : StructuralModel.{u}) (op : Operation) (args : Fin 1 → Value M) : Value M :=
  match op with
  | .base => match args 0 with | .context Γ => .family Γ (M.base Γ) | _ => .invalid
  | .fiber => match args 0 with
    | .term Γ _ _ => match (args 0).termAt Γ (M.base Γ) with
      | some n => .family Γ (M.fiber n)
      | none => .invalid
    | _ => .invalid
variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
  (K : PredicateCode.Capability M.toStructuralModel T) (B : Proposition.Capability M.toStructuralModel P T)
def algebra : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (Proposition.algebra M S P T K B).operation op | .inr op => operation M.toStructuralModel op
  Predicate | .inl p => (Proposition.algebra M S P T K B).Predicate p | .inr p => nomatch p

theorem base_valid : Satisfies (algebra M S P T K B) baseRule := by
  intro ρ h
  rcases h 0 with ⟨Γ,hΓ⟩
  change ρ 0 = .context Γ at hΓ
  refine ⟨Γ,M.base Γ,hΓ,?_⟩
  simp [Syntax.base,Term.eval,algebra,operation,hΓ]

theorem term_input {V : Type} (ρ : V → Value M.toStructuralModel) (g n : Expression V)
    (h : (Syntax.term g (Syntax.base g) n).Eval (algebra M S P T K B) ρ) :
    ∃ (Γ : M.Context) (x : M.Section Γ (M.base Γ)),
      g.eval (algebra M S P T K B) ρ = .context Γ ∧
      n.eval (algebra M S P T K B) ρ = .term Γ (M.base Γ) x := by
  rcases h with ⟨Γ,A,x,hΓ,hA,hx⟩
  change g.eval (algebra M S P T K B) ρ = .context Γ at hΓ
  change (Syntax.base g).eval (algebra M S P T K B) ρ = .family Γ A at hA
  change n.eval (algebra M S P T K B) ρ = .term Γ A x at hx
  have he : (Syntax.base g).eval (algebra M S P T K B) ρ = .family Γ (M.base Γ) := by
    change operation M.toStructuralModel .base ![g.eval (algebra M S P T K B) ρ] = _
    simp [operation,hΓ]
  rw [he] at hA
  have eA := eq_of_heq (Value.family.inj hA).2
  subst A
  exact ⟨Γ,x,hΓ,hx⟩

theorem fiber_valid : Satisfies (algebra M S P T K B) fiberRule := by
  intro ρ h
  rcases term_input M S P T K B ρ (.var 0) (.var 1) (h 0) with ⟨Γ,x,hΓ,hx⟩
  change ρ 1 = .term Γ (M.base Γ) x at hx
  refine ⟨Γ,M.fiber x,hΓ,?_⟩
  simp [Syntax.fiber,Term.eval,algebra,operation,hx]

theorem baseSub_valid : Satisfies (algebra M S P T K B) baseSubRule := by
  intro ρ h
  rcases h 0 with ⟨Δ,Γ,σ,hΔ,hΓ,hσ⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .context Δ at hΔ
  change ρ 2 = .substitution Δ Γ σ at hσ
  change (Syntax.subTy (Syntax.base (.var 0)) (.var 2)).eval (algebra M S P T K B) ρ = _
  simp [Syntax.subTy,Syntax.base,Term.eval,algebra,operation,Proposition.algebra,PredicateCode.algebra,
    Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,DependentJudgments.operation,hΓ,hΔ,hσ,M.base_sub]

theorem fiberSub_valid : Satisfies (algebra M S P T K B) fiberSubRule := by
  intro ρ h
  rcases term_input M S P T K B ρ (.var 0) (.var 1) (h 0) with ⟨Γ,x,hΓ,hx⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .term Γ (M.base Γ) x at hx
  rcases h 1 with ⟨Δ,Γ',σ,hΔ,hΓ',hσ⟩
  change ρ 0 = .context Γ' at hΓ'
  cases Value.context.inj (hΓ'.symm.trans hΓ)
  change ρ 3 = .substitution Δ Γ σ at hσ
  have he := Value.term_eq (M.base_sub σ) (cast_heq (congrArg (M.Section Δ) (M.base_sub σ)) (M.subTm x σ)).symm
  change (Syntax.subTy (Syntax.fiber (.var 1)) (.var 3)).eval (algebra M S P T K B) ρ = _
  simp only [Syntax.subTm,Syntax.fiber,Term.eval,FinitaryTerm.fold,algebra,
    Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,
    Contextual.algebra,DependentJudgments.operation,
    Matrix.cons_val_zero,Matrix.cons_val_one,hx,hσ,operation,Value.termAt_term,Value.familyAt_family,
    Value.termIn_term,he]
  exact congrArg (Value.family Δ) (M.fiber_sub x σ)


end SquareKit.Internal.DependentJudgments.IndexedBase
