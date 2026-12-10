import SquareKit.Internal.DependentJudgments.PredicateCode.Projection
import SquareKit.Internal.DependentJudgments.Finite.Reindexing
import SquareKit.Internal.DependentJudgments.SheafTruncation

/-! The admitted source projection law in the actual sheaf interpretation. -/
noncomputable section
namespace Examples.SheafTruncationProjection
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Truncation.Reindexing.model (SplitSheaf.model Base Fiber) (SplitSheaf.truncStable Base Fiber)
    (SplitSheaf.sigmaStable Base Fiber) (SplitSheaf.piStable Base Fiber)

theorem source_projection (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) :
    Truncation.introOverRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ, .family Γ A] := by
  apply Truncation.Reindexing.introOverDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  change Fin 1 at i
  fin_cases i
  exact ⟨Γ, A, rfl, rfl⟩

/-- Recover the actual morphism equation by evaluating the source derivation. -/
theorem projection (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) :
    SplitSheaf.truncIntro A ≫ SplitSheaf.p (SplitSheaf.trunc A) = SplitSheaf.p A := by
  have h := source_projection Base Fiber Γ A
  change (Truncation.comp _ _).eval (sourceModel Base Fiber).toAlgebra _ = _ at h
  simp only [Truncation.weaken, Truncation.trunc, Truncation.introMap,
    Term.eval, FinitaryTerm.fold, sourceModel, Truncation.Reindexing.model,
    Truncation.algebra, Truncation.operation, Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, Matrix.cons_val_zero, Matrix.cons_val_one,
    Value.familyAt_family, Value.substitutionAt_substitution] at h
  have e := congrArg (Value.substitutionAt (M := (SplitSheaf.model Base Fiber).toStructuralModel)
    ((SplitSheaf.model Base Fiber).extend Γ A) Γ) h
  simp only [Value.substitutionAt_substitution, Option.some.injEq] at e
  exact congrArg ULift.down e

/-- The source naturality rule is checked for arbitrary sheaf substitutions. -/
theorem source_naturality (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (σ : Δ ⟶ Γ) :
    Truncation.Reindexing.introSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ, .family Γ A, .context Δ, .substitution Δ Γ ⟨σ⟩] := by
  apply Truncation.Reindexing.introSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  change Fin 2 at i
  fin_cases i
  · exact ⟨Γ, A, rfl, rfl⟩
  · exact ⟨Δ, Γ, ULift.up σ, rfl, rfl, rfl⟩

/-- Both routes around the introduction square preserve the original base. -/
theorem projection_under_substitution
    (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (σ : Δ ⟶ Γ) :
    SplitSheaf.truncIntro (SplitSheaf.tySub A σ) ≫ SplitSheaf.truncMap A σ ≫
        SplitSheaf.p (SplitSheaf.trunc A) = SplitSheaf.p (SplitSheaf.tySub A σ) ≫ σ ∧
    SplitSheaf.lift A σ ≫ SplitSheaf.truncIntro A ≫ SplitSheaf.p (SplitSheaf.trunc A) =
        SplitSheaf.p (SplitSheaf.tySub A σ) ≫ σ := by
  have h := projection Base Fiber Δ (SplitSheaf.tySub A σ)
  have left : SplitSheaf.truncIntro (SplitSheaf.tySub A σ) ≫ SplitSheaf.truncMap A σ ≫
      SplitSheaf.p (SplitSheaf.trunc A) = SplitSheaf.p (SplitSheaf.tySub A σ) ≫ σ := by
    rw [SplitSheaf.truncMap_projection, ← Category.assoc, h]
  refine ⟨left, ?_⟩
  rw [← Category.assoc, ← SplitSheaf.truncIntro_natural, Category.assoc]
  exact left
/-- The same normalizer certificate survives the complete finite stable theory. -/
abbrev finiteDecodedProjectionRule :=
  ((((PredicateCode.Projection.decodedProjectionRule.inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl
    LocalLogic.extraSignature).inl Finite.extraSignature)

def finiteDecodedProjectionDerivation : Derivation Finite.Reindexing.theory
    (List.ofFn finiteDecodedProjectionRule.premise) finiteDecodedProjectionRule.conclusion := by
  have d := (((PredicateCode.Projection.decodedProjectionDerivation.inl Proposition.rule).inl IndexedBase.rule).inl
    LocalLogic.rule).inl Finite.rule
  simpa only [finiteDecodedProjectionRule, Rule.inl, List.map_ofFn, Function.comp_def] using
    Finite.Reindexing.retain.transport d
end Examples.SheafTruncationProjection
