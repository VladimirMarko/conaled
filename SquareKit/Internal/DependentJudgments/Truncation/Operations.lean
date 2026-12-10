import SquareKit.Internal.DependentJudgments.Truncation.Capability
import SquareKit.Internal.DependentJudgments.Truncation.Syntax

/-! Guarded interpretation of local truncation, introduction and elimination. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Truncation
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable def operation (M : StructuralModel.{u}) (T : Capability M)
    (op : Operation) (args : Fin op.arity → Value M) : Value M := by
  classical
  exact match op with
  | .trunc => match args 0 with
    | .family Γ A => .family Γ (T.trunc A)
    | _ => .invalid
  | .intro => match args 0 with
    | .family Γ A => .substitution (M.extend Γ A) (M.extend Γ (T.trunc A)) (T.intro A)
    | _ => .invalid
  | .eliminate => match args 0 with
    | .family Γ A => match (args 1).familyAt Γ with
      | none => .invalid
      | some B => if h : T.proposition B then
          match (args 2).termAt (M.extend Γ A) (M.subTy B (M.weaken Γ A)) with
          | none => .invalid
          | some t => .term (M.extend Γ (T.trunc A)) (M.subTy B (M.weaken Γ (T.trunc A)))
              (T.eliminate A B h t)
        else .invalid
    | _ => .invalid

def algebra (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
    (P : Pi.Capability M.toStructuralModel) (T : Capability M.toStructuralModel) : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (Pi.algebra M S P).operation op | .inr op => operation M.toStructuralModel T op
  Predicate
    | .inl p => (Pi.algebra M S P).Predicate p
    | .inr .proposition => fun (args : Fin 2 → Value M.toStructuralModel) => ∃ Γ A, args 0 = .context Γ ∧ args 1 = .family Γ A ∧ T.proposition A

variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
    (P : Pi.Capability M.toStructuralModel) (T : Capability M.toStructuralModel)
theorem familySchema_valid (out : Judgment (Fin 2))
    (h : ∀ (Γ : M.Context) (A : M.Family Γ), out.Eval (algebra M S P T) ![.context Γ, .family Γ A]) :
    Satisfies (algebra M S P T) (familySchema out) := by
  intro ρ hp
  rcases hp 0 with ⟨Γ, A, hΓ, hA⟩
  have he : ρ = ![.context Γ, .family Γ A] := by
    funext i
    fin_cases i
    · exact hΓ
    · exact hA
  subst ρ
  exact h Γ A

theorem formation_valid : Satisfies (algebra M S P T) formationRule := by
  apply familySchema_valid
  intro Γ A
  exact ⟨Γ, T.trunc A, rfl, rfl⟩
theorem proposition_valid : Satisfies (algebra M S P T) propositionRule := by
  apply familySchema_valid
  intro Γ A
  exact ⟨Γ, T.trunc A, rfl, rfl, T.trunc_proposition A⟩
theorem intro_valid : Satisfies (algebra M S P T) introRule := by
  apply familySchema_valid
  intro Γ A
  refine ⟨M.extend Γ A, M.extend Γ (T.trunc A), T.intro A, ?_, ?_, rfl⟩ <;>
    simp [extend, trunc, Term.eval, algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
      DependentJudgments.operation, operation]

theorem introOver_valid : Satisfies (algebra M S P T) introOverRule := by
  apply familySchema_valid
  intro Γ A
  change (comp _ _).eval (algebra M S P T) _ = _
  simp [comp, weaken, trunc, introMap, Term.eval, algebra, Pi.algebra, Sigma.algebra,
    Contextual.algebra, DependentJudgments.operation, operation, T.intro_over]

theorem elimination_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((eliminationSchema out).premise i).Eval (algebra M S P T) ρ) :
    ∃ (Γ : M.Context) (A B : M.Family Γ) (_hB : T.proposition B)
      (t : M.Section (M.extend Γ A) (M.subTy B (M.weaken Γ A))),
      ρ = ![.context Γ, .family Γ A, .family Γ B, .term (M.extend Γ A) (M.subTy B (M.weaken Γ A)) t] := by
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have hb := h 2
  change ∃ Γ' B, ρ 0 = .context Γ' ∧ ρ 2 = .family Γ' B ∧ T.proposition B at hb
  rw [hΓ] at hb
  rcases hb with ⟨Γ', B, he, hB, hprop⟩
  cases Value.context.inj he
  have hext : (extend (.var 0) (.var 1)).eval (algebra M S P T) ρ = .context (M.extend Γ A) := by
    simp [extend, Term.eval, algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
      DependentJudgments.operation, hΓ, hA]
  have hty : (subTy (.var 2) (weaken (.var 0) (.var 1))).eval (algebra M S P T) ρ =
      .family (M.extend Γ A) (M.subTy B (M.weaken Γ A)) := by
    simp [subTy, weaken, Term.eval, algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
      DependentJudgments.operation, hΓ, hA, hB]
  have ht := h 3
  change ∃ Γ' B' t, (extend (.var 0) (.var 1)).eval (algebra M S P T) ρ = .context Γ' ∧
    (subTy (.var 2) (weaken (.var 0) (.var 1))).eval (algebra M S P T) ρ = .family Γ' B' ∧
    ρ 3 = .term Γ' B' t at ht
  rw [hext, hty] at ht
  rcases ht with ⟨Γ', B', t, h1, h2, h3⟩
  cases Value.context.inj h1
  have eB := eq_of_heq (Value.family.inj h2).2
  subst B'
  refine ⟨Γ, A, B, hprop, t, ?_⟩
  funext i
  fin_cases i <;> assumption

theorem elimination_valid : Satisfies (algebra M S P T) eliminationRule := by
  intro ρ h
  rcases elimination_inputs M S P T _ ρ h with ⟨Γ, A, B, hB, t, rfl⟩
  refine ⟨M.extend Γ (T.trunc A), M.subTy B (M.weaken Γ (T.trunc A)), T.eliminate A B hB t, ?_, ?_, ?_⟩ <;>
    simp [extend, trunc, subTy, weaken, eliminate, Term.eval, algebra, Pi.algebra, Sigma.algebra,
      Contextual.algebra, DependentJudgments.operation, operation, hB]

theorem beta_valid : Satisfies (algebra M S P T) betaRule := by
  intro ρ h
  rcases elimination_inputs M S P T _ ρ h with ⟨Γ, A, B, hB, t, rfl⟩
  change (subTm _ _).eval (algebra M S P T) _ = _
  simp only [eliminate, introMap, Term.eval, FinitaryTerm.fold, algebra, Pi.algebra, Sigma.algebra,
    Contextual.algebra, operation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Value.familyAt_family, dite_eq_left hB, Value.termAt_term,
    DependentJudgments.operation, Value.termIn_term]
  apply Value.term_eq
  · rw [M.subTy_comp, T.intro_over]
  · exact T.beta A B hB t

end SquareKit.Internal.DependentJudgments.Truncation
