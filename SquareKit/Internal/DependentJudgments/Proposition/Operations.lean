import SquareKit.Internal.DependentJudgments.Proposition.Capability
import SquareKit.Internal.DependentJudgments.Proposition.Syntax

/-! Interpretation of proposition witnesses, recognition and dependent-function closure. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open GuardedTheory PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (P : Pi.Capability M)
set_option backward.isDefEq.respectTransparency false

variable (T : Truncation.Capability M) (B : Capability M P T)
def operation (args : Fin 1 → Value M) : Value M := by
  classical
  exact match args 0 with
  | .family Γ A => if h : T.proposition A then .term Γ (isPropType M P A) (B.witness A h) else .invalid
  | _ => .invalid

def algebra (N : PathTransport.Typed.Model.{u}) (S : Sigma.Capability N.toStructuralModel)
    (P : Pi.Capability N.toStructuralModel) (T : Truncation.Capability N.toStructuralModel)
    (K : PredicateCode.Capability N.toStructuralModel T) (B : Capability N.toStructuralModel P T) : Algebra signature where
  Carrier := Value N.toStructuralModel
  operation | .inl op => (PredicateCode.algebra N S P T K).operation op
            | .inr .witness => operation N.toStructuralModel P T B
  Predicate | .inl p => (PredicateCode.algebra N S P T K).Predicate p | .inr p => nomatch p



variable (N : PathTransport.Typed.Model.{u}) (S : Sigma.Capability N.toStructuralModel)
    (P' : Pi.Capability N.toStructuralModel) (T' : Truncation.Capability N.toStructuralModel)
    (K : PredicateCode.Capability N.toStructuralModel T') (B' : Capability N.toStructuralModel P' T')

theorem isPropType_eval {V : Type} (ρ : V → Value N.toStructuralModel) (g a : Expression V)
    (Γ : N.Context) (A : N.Family Γ)
    (hg : g.eval (algebra N S P' T' K B') ρ = .context Γ)
    (ha : a.eval (algebra N S P' T' K B') ρ = .family Γ A) :
    (Syntax.isPropType g a).eval (algebra N S P' T' K B') ρ =
      .family Γ (isPropType N.toStructuralModel P' A) := by
  simp only [Term.eval, algebra, PredicateCode.algebra, Truncation.algebra, Pi.algebra,
    Sigma.algebra, Contextual.algebra] at hg ha
  simp [Syntax.pi,Syntax.duplicate,Syntax.body,Syntax.identity,Syntax.extend,
    Syntax.subTy,Syntax.subTm,Syntax.weaken,Syntax.generic,Term.eval,FinitaryTerm.fold,
    algebra,PredicateCode.algebra,Truncation.algebra,Pi.algebra,Sigma.algebra,Contextual.algebra,
    DependentJudgments.operation,Contextual.operation,Contextual.point,Pi.operation,hg,ha,
    isPropType,body,duplicate]

theorem witness_valid : Satisfies (algebra N S P' T' K B') witnessRule := by
  intro ρ h
  rcases h 0 with ⟨Γ, A, hΓ, hA, hp⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  refine ⟨Γ, isPropType N.toStructuralModel P' A, B'.witness A hp, hΓ, ?_, ?_⟩
  · exact isPropType_eval N S P' T' K B' ρ (.var 0) (.var 1) Γ A hΓ hA
  · change operation N.toStructuralModel P' T' B' ![ρ 1] = _
    simp [operation, hA, hp]

theorem recognize_valid : Satisfies (algebra N S P' T' K B') recognizeRule := by
  intro ρ h
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have he := isPropType_eval N S P' T' K B' ρ (.var 0) (.var 1) Γ A hΓ hA
  have ht := h 1
  change ∃ Γ' D t, ρ 0 = .context Γ' ∧
    (Syntax.isPropType (.var 0) (.var 1)).eval (algebra N S P' T' K B') ρ = .family Γ' D ∧
    ρ 2 = .term Γ' D t at ht
  rw [hΓ, he] at ht
  rcases ht with ⟨Γ', D, t, h1, h2, _⟩
  cases Value.context.inj h1
  have eD := eq_of_heq (Value.family.inj h2).2
  subst D
  exact ⟨Γ, A, hΓ, hA, B'.recognize A t⟩

theorem family_valid : Satisfies (algebra N S P' T' K B') familyRule := by
  intro ρ h
  rcases h 0 with ⟨Γ, A, hΓ, hA, _⟩
  exact ⟨Γ, A, hΓ, hA⟩

theorem pi_valid : Satisfies (algebra N S P' T' K B') piRule := by
  intro ρ h
  rcases h 0 with ⟨Γ, A, hΓ, hA⟩
  change ρ 0 = .context Γ at hΓ
  change ρ 1 = .family Γ A at hA
  have he : (Syntax.extend (.var 0) (.var 1)).eval (algebra N S P' T' K B') ρ = .context (N.extend Γ A) := by
    simp [Syntax.extend, Term.eval, algebra, PredicateCode.algebra, Truncation.algebra,
      Pi.algebra, Sigma.algebra, Contextual.algebra, DependentJudgments.operation, hΓ, hA]
  have hb := h 1
  change ∃ Γ' D, (Syntax.extend (.var 0) (.var 1)).eval (algebra N S P' T' K B') ρ = .context Γ' ∧
    ρ 2 = .family Γ' D ∧ T'.proposition D at hb
  rw [he] at hb
  rcases hb with ⟨Γ', D, h1, hD, hp⟩
  cases Value.context.inj h1
  refine ⟨Γ, P'.pi A D, hΓ, ?_, B'.pi_proposition A D hp⟩
  simp [Syntax.pi, Term.eval, algebra, PredicateCode.algebra, Truncation.algebra,
    Pi.algebra, Pi.operation, hA, hD]


end SquareKit.Internal.DependentJudgments.Proposition
