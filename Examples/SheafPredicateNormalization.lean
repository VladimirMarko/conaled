import SquareKit.Internal.DependentJudgments.Proposition.Normalization
import SquareKit.Internal.DependentJudgments.SheafProposition

/-! Predicate-family recovery interpreted in the actual sheaf model. -/
noncomputable section
namespace Examples.SheafPredicateNormalization
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

private abbrev premises : List (Proposition.Judgment (Fin 4)) :=
  [Proposition.Normalization.family (.var 0) (.var 1),
   Proposition.Normalization.family (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2),
   Proposition.Normalization.term (Proposition.Normalization.extend (.var 0) (.var 1))
     (Proposition.Normalization.isPropType (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2)) (.var 3)]
private def indexFamily : Proposition.Normalization.Ty (Ω := premises) (.var 0) (.var 1) :=
  .hypothesis (by simp [premises])
private def fiberFamily : Proposition.Normalization.Ty (Ω := premises)
    (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2) :=
  .hypothesis (by simp [premises])
private def fiberWitness : Proposition.Normalization.Tm (Ω := premises)
    (Proposition.Normalization.extend (.var 0) (.var 1))
    (Proposition.Normalization.isPropType (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2)) (.var 3) :=
  .hypothesis (by simp [premises])

def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Proposition.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
    (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)

def environment (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (F : SplitSheaf.Ty (SplitSheaf.extension A)) (hF : SplitSheaf.IsProposition F) :
    Fin 4 → Value (SplitSheaf.structuralModel Base Fiber) :=
  ![.context Γ, .family Γ A, .family (SplitSheaf.extension A) F,
    .term (SplitSheaf.extension A) (SplitSheaf.propositionType F) ⟨SplitSheaf.propositionWitness F hF⟩]

variable (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (F : SplitSheaf.Ty (SplitSheaf.extension A)) (hF : SplitSheaf.IsProposition F)

private theorem extension_eval :
    (Proposition.Normalization.extend (.var 0) (.var 1)).eval (sourceModel Base Fiber).toAlgebra
      (environment Base Fiber Γ A F hF) = .context (SplitSheaf.extension A) := by
  simp [Proposition.Normalization.extend, Proposition.Syntax.extend, Term.eval,
    sourceModel, Proposition.model, Proposition.algebra, PredicateCode.algebra,
    Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, environment]
  rfl

private theorem premises_valid :
    ∀ p ∈ premises, p.Eval (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A F hF) := by
  intro p hp
  simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Γ, A, rfl, rfl⟩
  · exact ⟨SplitSheaf.extension A, F, extension_eval Base Fiber Γ A F hF, rfl⟩
  · refine ⟨SplitSheaf.extension A, SplitSheaf.propositionType F,
      ULift.up (SplitSheaf.propositionWitness F hF), extension_eval Base Fiber Γ A F hF, ?_, rfl⟩
    exact Proposition.isPropType_eval (SplitSheaf.model Base Fiber)
      (SplitSheaf.sigmaCapability Base Fiber) (SplitSheaf.piCapability Base Fiber)
      (SplitSheaf.truncCapability Base Fiber) (SplitSheaf.predicateCodeCapability Base Fiber)
      (SplitSheaf.propositionCapability Base Fiber) (environment Base Fiber Γ A F hF)
      (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2)
      (SplitSheaf.extension A) F (extension_eval Base Fiber Γ A F hF) rfl

/-- Actual source recovery is interpreted for any proposition family, without finite data. -/
theorem recovery_sound :
    (Proposition.Normalization.substitution
      (Proposition.Normalization.extend (Proposition.Normalization.extend (.var 0) (.var 1))
        (Proposition.Normalization.decoded (.var 1) (.var 2)))
      (Proposition.Normalization.extend (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2))
      (Proposition.Normalization.recoverySub (.var 0) (.var 1) (.var 2))).Eval
      (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A F hF) :=
  (Proposition.Normalization.decodedRecoverySub indexFamily fiberFamily fiberWitness).sound
    (sourceModel Base Fiber) (environment Base Fiber Γ A F hF) (premises_valid Base Fiber Γ A F hF)

/-- The recovered coordinate computation comes from the source derivation. -/
theorem recovery_beta_sound :
    (Atom.eq
      (Proposition.Normalization.subTm
        (Proposition.Normalization.eliminate (.var 2) (.var 2)
          (Proposition.Normalization.generic (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2)))
        (Proposition.Normalization.introMap (.var 2)))
      (Proposition.Normalization.generic (Proposition.Normalization.extend (.var 0) (.var 1)) (.var 2))).Eval
      (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A F hF) :=
  (Proposition.Normalization.decodedRecoveryBeta indexFamily fiberFamily fiberWitness).sound
    (sourceModel Base Fiber) (environment Base Fiber Γ A F hF) (premises_valid Base Fiber Γ A F hF)

end Examples.SheafPredicateNormalization
