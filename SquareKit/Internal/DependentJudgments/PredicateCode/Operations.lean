import SquareKit.Internal.DependentJudgments.PredicateCode.Capability
import SquareKit.Internal.DependentJudgments.PredicateCode.Syntax

/-! Guarded predicate-code operations and their interpretation laws. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.PredicateCode
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false

def operation (M : StructuralModel.{u}) (T : Truncation.Capability M) (K : Capability M T)
    (op : Operation) (args : Fin op.arity → Value M) : Value M :=
  match op with
  | .codes => match args 0 with
    | .family Γ A => .family Γ (K.codes A)
    | _ => .invalid
  | .collect => match Sigma.inputs M (args 0) (args 1) with
    | none => .invalid
    | some p => .term p.context (K.codes p.first) (K.collect p.first p.second)
  | .holds => match args 0 with
    | .family Γ A => match (args 1).termAt Γ (K.codes A) with
      | none => .invalid
      | some c => .family (M.extend Γ A) (K.holds A c)
    | _ => .invalid

def algebra (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
    (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
    (K : Capability M.toStructuralModel T) : Algebra signature where
  Carrier := Value M.toStructuralModel
  operation | .inl op => (Truncation.algebra M S P T).operation op | .inr op => operation M.toStructuralModel T K op
  Predicate | .inl p => (Truncation.algebra M S P T).Predicate p | .inr p => nomatch p

variable (M : PathTransport.Typed.Model.{u}) (S : Sigma.Capability M.toStructuralModel)
    (P : Pi.Capability M.toStructuralModel) (T : Truncation.Capability M.toStructuralModel)
    (K : Capability M.toStructuralModel T)
theorem formation_valid : Satisfies (algebra M S P T K) formationRule := by
  intro ρ h
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  refine ⟨Γ, K.codes A, hΓ, ?_⟩
  change ρ 1 = .family Γ A at hA
  change operation M.toStructuralModel T K .codes ![ρ 1] = _
  rw [hA]
  rfl

theorem family_inputs (out : Judgment (Fin 3)) (ρ : Fin 3 → Value M.toStructuralModel)
    (h : ∀ i, ((familySchema out).premise i).Eval (algebra M S P T K) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (B : M.Family (M.extend Γ A)),
      ρ = ![.context Γ, .family Γ A, .family (M.extend Γ A) B] := by
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have he : (extend (.var 0) (.var 1)).eval (algebra M S P T K) ρ = .context (M.extend Γ A) := by
    simp [extend, Term.eval, algebra, Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
      DependentJudgments.operation, hΓ, hA]
  have hb := h 1
  change ∃ Γ' B, (extend (.var 0) (.var 1)).eval (algebra M S P T K) ρ = .context Γ' ∧
    ρ 2 = .family Γ' B at hb
  rw [he] at hb
  rcases hb with ⟨Γ', B, h1, hB⟩
  cases Value.context.inj h1
  refine ⟨Γ, A, B, ?_⟩
  funext i
  fin_cases i <;> assumption

theorem collect_valid : Satisfies (algebra M S P T K) collectRule := by
  intro ρ h
  rcases family_inputs M S P T K _ ρ h with ⟨Γ, A, B, rfl⟩
  refine ⟨Γ, K.codes A, K.collect A B, rfl, rfl, ?_⟩
  simp [collect, Term.eval, algebra, operation]

theorem collectBeta_valid : Satisfies (algebra M S P T K) collectBetaRule := by
  intro ρ h
  rcases family_inputs M S P T K _ ρ h with ⟨Γ, A, B, rfl⟩
  change (holds _ _).eval (algebra M S P T K) _ = (trunc _).eval (algebra M S P T K) _
  simp [holds, collect, trunc, Term.eval, algebra, operation, Truncation.algebra, Truncation.operation, K.holds_collect]

theorem code_inputs (out : Judgment (Fin 3)) (ρ : Fin 3 → Value M.toStructuralModel)
    (h : ∀ i, ((codeSchema out).premise i).Eval (algebra M S P T K) ρ) :
    ∃ (Γ : M.Context) (A : M.Family Γ) (c : M.Section Γ (K.codes A)),
      ρ = ![.context Γ, .family Γ A, .term Γ (K.codes A) c] := by
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have he : (codes (.var 1)).eval (algebra M S P T K) ρ = .family Γ (K.codes A) := by
    simp [codes, Term.eval, algebra, operation, hA]
  have hc := h 1
  change ∃ Γ' D c, ρ 0 = .context Γ' ∧ (codes (.var 1)).eval (algebra M S P T K) ρ = .family Γ' D ∧
    ρ 2 = .term Γ' D c at hc
  rw [hΓ, he] at hc
  rcases hc with ⟨Γ', D, c, h1, h2, h3⟩
  cases Value.context.inj h1
  have eD := eq_of_heq (Value.family.inj h2).2
  subst D
  refine ⟨Γ, A, c, ?_⟩
  funext i
  fin_cases i <;> assumption

theorem holds_valid : Satisfies (algebra M S P T K) holdsRule := by
  intro ρ h
  rcases code_inputs M S P T K _ ρ h with ⟨Γ, A, c, rfl⟩
  refine ⟨M.extend Γ A, K.holds A c, ?_, ?_⟩ <;>
    simp [extend, holds, Term.eval, algebra, Truncation.algebra, Pi.algebra, Sigma.algebra,
      Contextual.algebra, DependentJudgments.operation, operation]

theorem proposition_valid : Satisfies (algebra M S P T K) propositionRule := by
  intro ρ h
  rcases code_inputs M S P T K _ ρ h with ⟨Γ, A, c, rfl⟩
  refine ⟨M.extend Γ A, K.holds A c, ?_, ?_, K.holds_proposition A c⟩ <;>
    simp [extend, holds, Term.eval, algebra, Truncation.algebra, Pi.algebra, Sigma.algebra,
      Contextual.algebra, DependentJudgments.operation, operation]

end SquareKit.Internal.DependentJudgments.PredicateCode
