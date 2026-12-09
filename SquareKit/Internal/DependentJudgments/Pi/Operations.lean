import SquareKit.Internal.DependentJudgments.Pi.Capability
import SquareKit.Internal.DependentJudgments.Pi.Syntax

/-! Totalized dependent-function operations and proofs of their guarded rules. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Pi
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable def operation (M : StructuralModel.{u}) (P : Capability M)
    (op : Operation) (args : Fin op.arity → Value M) : Value M :=
  match op with
  | .pi => match Sigma.inputs M (args 0) (args 1) with
    | none => .invalid
    | some p => .family p.context (P.pi p.first p.second)
  | .lam => match Sigma.inputs M (args 0) (args 1) with
    | none => .invalid
    | some p => match (args 2).termAt (M.extend p.context p.first) p.second with
      | none => .invalid
      | some t => .term p.context (P.pi p.first p.second) (P.lam p.first p.second t)
  | .unlam => match Sigma.inputs M (args 0) (args 1) with
    | none => .invalid
    | some p => match (args 2).termAt p.context (P.pi p.first p.second) with
      | none => .invalid
      | some t => .term (M.extend p.context p.first) p.second (P.unlam p.first p.second t)
noncomputable def algebra (M : PathTransport.Typed.Model.{u})
    (S : Sigma.Capability M.toStructuralModel) (P : Capability M.toStructuralModel) : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (Sigma.algebra M S).operation op | .inr op => operation M.toStructuralModel P op
  Predicate | .inl p => (Sigma.algebra M S).Predicate p | .inr p => nomatch p

variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
  (P : Capability M.toStructuralModel)
theorem families_inputs {V : Type} (ρ : V → Value M.toStructuralModel) (g a b : Expression V)
    (ha : (family g a).Eval (algebra M S P) ρ)
    (hb : (family (extend g a) b).Eval (algebra M S P) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
      g.eval (algebra M S P) ρ = .context Γ ∧ a.eval (algebra M S P) ρ = .family Γ A ∧
      b.eval (algebra M S P) ρ = .family (M.extend Γ A) B := by
  rcases ha with ⟨Γ, A, hΓ, hA⟩
  change g.eval (algebra M S P) ρ = .context Γ at hΓ
  change a.eval (algebra M S P) ρ = .family Γ A at hA
  have he : (extend g a).eval (algebra M S P) ρ = .context (M.extend Γ A) := by
    change DependentJudgments.operation M.toStructuralModel .extend
      ![g.eval (algebra M S P) ρ, a.eval (algebra M S P) ρ] = _
    rw [hΓ, hA]
    simp [DependentJudgments.operation]
  change ∃ Γ' B, (extend g a).eval (algebra M S P) ρ = .context Γ' ∧
    b.eval (algebra M S P) ρ = .family Γ' B at hb
  rw [he] at hb
  rcases hb with ⟨Γ', B, hh, hB⟩
  cases Value.context.inj hh
  exact ⟨Γ, A, B, hΓ, hA, hB⟩

theorem formation_valid : Satisfies (algebra M S P) formationRule := by
  intro ρ h
  rcases families_inputs M S P ρ (.var 0) (.var 1) (.var 2) (h 0) (h 1) with ⟨Γ, A, B, hΓ, hA, hB⟩
  refine ⟨Γ, P.pi A B, hΓ, ?_⟩
  change operation M.toStructuralModel P .pi ![ρ 1, ρ 2] = _
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family (M.extend Γ A) B at hB
  simp [operation, hA, hB]

theorem branch_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((branchSchema out).premise i).Eval (algebra M S P) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A))
      (t : M.Section (M.extend Γ A) B),
      ρ = ![.context Γ, .family Γ A, .family (M.extend Γ A) B, .term (M.extend Γ A) B t] := by
  rcases families_inputs M S P ρ (.var 0) (.var 1) (.var 2) (h 0) (h 1) with ⟨Γ, A, B, hΓ, hA, hB⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family (M.extend Γ A) B at hB
  have ht := h 2
  change ∃ Γ' B' t, (extend (.var 0) (.var 1)).eval (algebra M S P) ρ = .context Γ' ∧
    ρ 2 = .family Γ' B' ∧ ρ 3 = .term Γ' B' t at ht
  have he : (extend (.var 0) (.var 1)).eval (algebra M S P) ρ = .context (M.extend Γ A) := by
    simp [extend, Term.eval, algebra, Sigma.algebra, Contextual.algebra, DependentJudgments.operation, hΓ, hA]
  rw [he, hB] at ht
  rcases ht with ⟨Γ', B', t, h1, h2, h3⟩
  cases Value.context.inj h1
  have eB := eq_of_heq (Value.family.inj h2).2
  subst B'
  refine ⟨Γ, A, B, t, ?_⟩
  funext i
  fin_cases i <;> assumption

theorem lam_valid : Satisfies (algebra M S P) lamRule := by
  intro ρ h
  rcases branch_inputs M S P _ ρ h with ⟨Γ, A, B, t, rfl⟩
  refine ⟨Γ, P.pi A B, P.lam A B t, rfl, ?_, ?_⟩ <;>
    simp [pi, lam, Term.eval, algebra, operation]

theorem beta_valid : Satisfies (algebra M S P) betaRule := by
  intro ρ h
  rcases branch_inputs M S P _ ρ h with ⟨Γ, A, B, t, rfl⟩
  change (unlam _ _ _).eval (algebra M S P) _ = _
  simp [unlam, lam, Term.eval, algebra, operation, P.beta]

theorem function_inputs (out : Judgment (Fin 4)) (ρ : Fin 4 → Value M.toStructuralModel)
    (h : ∀ i, ((functionSchema out).premise i).Eval (algebra M S P) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A))
      (t : M.Section Γ (P.pi A B)),
      ρ = ![.context Γ, .family Γ A, .family (M.extend Γ A) B, .term Γ (P.pi A B) t] := by
  rcases families_inputs M S P ρ (.var 0) (.var 1) (.var 2) (h 0) (h 1) with ⟨Γ, A, B, hΓ, hA, hB⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  change ρ 2 = .family (M.extend Γ A) B at hB
  have ht := h 2
  change ∃ Γ' B' t, ρ 0 = .context Γ' ∧
    (pi (.var 1) (.var 2)).eval (algebra M S P) ρ = .family Γ' B' ∧
      ρ 3 = .term Γ' B' t at ht
  have he : (pi (.var 1) (.var 2)).eval (algebra M S P) ρ = .family Γ (P.pi A B) := by
    simp [pi, Term.eval, algebra, operation, hA, hB]
  rw [hΓ, he] at ht
  rcases ht with ⟨Γ', B', t, h1, h2, h3⟩
  cases Value.context.inj h1
  have eB := eq_of_heq (Value.family.inj h2).2
  subst B'
  refine ⟨Γ, A, B, t, ?_⟩
  funext i
  fin_cases i <;> assumption

theorem unlam_valid : Satisfies (algebra M S P) unlamRule := by
  intro ρ h
  rcases function_inputs M S P _ ρ h with ⟨Γ, A, B, t, rfl⟩
  refine ⟨M.extend Γ A, B, P.unlam A B t, ?_, rfl, ?_⟩ <;>
    simp [extend, unlam, Term.eval, algebra, Sigma.algebra, Contextual.algebra,
      DependentJudgments.operation, operation]

theorem eta_valid : Satisfies (algebra M S P) etaRule := by
  intro ρ h
  rcases function_inputs M S P _ ρ h with ⟨Γ, A, B, t, rfl⟩
  change (lam _ _ _).eval (algebra M S P) _ = _
  simp [unlam, lam, Term.eval, algebra, operation, P.eta]

end SquareKit.Internal.DependentJudgments.Pi
