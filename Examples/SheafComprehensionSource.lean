import SquareKit.Internal.DependentJudgments.Finite.Reindexing
import SquareKit.Internal.DependentJudgments.LocalLogic.Reindexing
import SquareKit.Internal.DependentJudgments.Proposition.Reindexing
import SquareKit.Internal.DependentJudgments.PredicateCode.Reindexing
import SquareKit.Internal.DependentJudgments.Truncation.Reindexing
import SquareKit.SmoothFiniteLogic
import SquareKit.Internal.DependentJudgments.SheafLocalLogic
import SquareKit.SplitSheafDecidableEquality
import SquareKit.SmoothFiniteModel
import SquareKit.SplitSheafLogic
import SquareKit.Internal.DependentJudgments.Pi.Reindexing
import SquareKit.Internal.DependentJudgments.SheafProposition
import SquareKit.Internal.DependentJudgments.SheafPredicateCode
import SquareKit.Internal.DependentJudgments.SheafTruncation
import SquareKit.Internal.DependentJudgments.SheafPi
import SquareKit.Internal.DependentJudgments.SheafModel
import SquareKit.Internal.DependentJudgments.SheafSigma
import SquareKit.Internal.DependentJudgments.Sigma.Authoring
import SquareKit.SheafUniverse
import SquareKit.SplitSheafPredicateCode
import SquareKit.SmoothFiniteObject

/-! The guarded comprehension derivation interpreted in sheaves, including
contexts with finite parameters and arbitrary closed proposition families. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.SheafComprehensionSource
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Every guarded comprehension rule receives its sheaf interpretation. -/
def model (B : Sheaf J (Type w)) (A : SplitSheaf.Ty B) :=
  comprehensionModel (SplitSheaf.structuralModel B A)

/-- Dependent sum rules retain the contextual identity interpreter. -/
def sigmaModel (B : Sheaf J (Type w)) (A : SplitSheaf.Ty B) :=
  Sigma.model (SplitSheaf.model B A) (SplitSheaf.sigmaCapability B A)

/-- Source variable substitution works for arbitrary sheaf maps and families. -/
theorem source_variable (B : Sheaf J (Type w)) (F : SplitSheaf.Ty B)
    (Γ Δ : Sheaf J (Type w)) (A : SplitSheaf.Ty Γ) (σ : Δ ⟶ Γ)
    (t : SplitSheaf.Tm (SplitSheaf.tySub A σ)) :
    variablePairRule.conclusion.Eval (algebra (SplitSheaf.structuralModel B F))
      ![.context Γ, .context Δ, .family Γ A, .substitution Δ Γ ⟨σ⟩,
        .term Δ (SplitSheaf.tySub A σ) ⟨t⟩] :=
  variablePairRule_eval (SplitSheaf.structuralModel B F) Γ Δ A ⟨σ⟩ ⟨t⟩

/-- The same source beta derivation runs in every supported sheaf context. -/
theorem source_function_beta (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A)) (t : SplitSheaf.Tm B) :
    Internal.DependentJudgments.Pi.betaRule.conclusion.Eval
      (Internal.DependentJudgments.Pi.algebra (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber))
      ![.context Γ, .family Γ A, .family (SplitSheaf.extension A) B,
        .term (SplitSheaf.extension A) B ⟨t⟩] := by
  apply Internal.DependentJudgments.Pi.betaDerivation.sound
    (Internal.DependentJudgments.Pi.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
      (SplitSheaf.piCapability Base Fiber))
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  change Fin 3 at i
  fin_cases i
  · exact ⟨Γ, A, rfl, rfl⟩
  · refine ⟨SplitSheaf.extension A, B, ?_, rfl⟩
    simp [Internal.DependentJudgments.Pi.extend, GuardedTheory.Term.eval, Internal.DependentJudgments.Pi.model, Internal.DependentJudgments.Pi.algebra, Sigma.algebra,
      Contextual.algebra, Internal.DependentJudgments.operation,
      SplitSheaf.model, SplitSheaf.structuralModel]
  · refine ⟨SplitSheaf.extension A, B, ULift.up t, ?_, rfl, rfl⟩
    simp [Internal.DependentJudgments.Pi.extend, GuardedTheory.Term.eval, Internal.DependentJudgments.Pi.model, Internal.DependentJudgments.Pi.algebra, Sigma.algebra,
      Contextual.algebra, Internal.DependentJudgments.operation,
      SplitSheaf.model, SplitSheaf.structuralModel]

/-- Local truncation admission uses the same contextual sum/function model. -/
def truncationModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Truncation.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)

/-- The source computation rule is checked with an arbitrary proposition target. -/
theorem source_truncation_beta (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A B : SplitSheaf.Ty Γ)
    (hB : SplitSheaf.IsProposition B) (t : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) :
    Truncation.betaRule.conclusion.Eval
      (Truncation.algebra (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber))
      ![.context Γ, .family Γ A, .family Γ B,
        .term (SplitSheaf.extension A) (SplitSheaf.tySub B (SplitSheaf.p A)) ⟨t⟩] := by
  apply Truncation.betaDerivation.sound (truncationModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  change Fin 4 at i
  fin_cases i
  · exact ⟨Γ, A, rfl, rfl⟩
  · exact ⟨Γ, B, rfl, rfl⟩
  · exact ⟨Γ, B, rfl, rfl, hB⟩
  · refine ⟨SplitSheaf.extension A, SplitSheaf.tySub B (SplitSheaf.p A), ULift.up t, ?_, ?_, rfl⟩ <;>
      simp [Truncation.extend, Truncation.subTy, Truncation.weaken, GuardedTheory.Term.eval,
        truncationModel, Truncation.model, Truncation.algebra, Internal.DependentJudgments.Pi.algebra,
        Sigma.algebra, Contextual.algebra, Internal.DependentJudgments.operation,
        SplitSheaf.model, SplitSheaf.structuralModel]

/-- No truth or decidability assumption on the proposition parameter is needed. -/
theorem arbitrary_proposition_source_beta
    (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    Truncation.betaRule.conclusion.Eval
      (Truncation.algebra (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber))
      ![.context Γ, .family Γ (SplitSheaf.proofType P hP), .family Γ (SplitSheaf.proofType P hP),
        .term (SplitSheaf.extension (SplitSheaf.proofType P hP))
          (SplitSheaf.tySub (SplitSheaf.proofType P hP) (SplitSheaf.p (SplitSheaf.proofType P hP)))
          ⟨SplitSheaf.q (SplitSheaf.proofType P hP)⟩] :=
  source_truncation_beta Base Fiber Γ _ _ (SplitSheaf.proofType_proposition P hP) _

/-- Codes record local inhabitation of an arbitrary dependent family. -/
theorem collected_family_truth {Γ : Sheaf J (Type (max u v))}
    (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A)) :
    SplitSheaf.holdsType A (SplitSheaf.collectType A B) = SplitSheaf.trunc B :=
  SplitSheaf.holdsType_collect A B

/-- Predicate-code source rules use the same preceding constructor interpretations. -/
def predicateCodeModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  PredicateCode.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
    (SplitSheaf.predicateCodeCapability Base Fiber)

theorem source_collect_beta (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A)) :
    PredicateCode.collectBetaRule.conclusion.Eval
      (PredicateCode.algebra (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
        (SplitSheaf.predicateCodeCapability Base Fiber))
      ![.context Γ, .family Γ A, .family (SplitSheaf.extension A) B] := by
  apply PredicateCode.collectBetaDerivation.sound (predicateCodeModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  change Fin 2 at i
  fin_cases i
  · exact ⟨Γ, A, rfl, rfl⟩
  · refine ⟨SplitSheaf.extension A, B, ?_, rfl⟩
    simp [PredicateCode.extend, GuardedTheory.Term.eval, predicateCodeModel, PredicateCode.model,
      PredicateCode.algebra, Truncation.algebra, Internal.DependentJudgments.Pi.algebra,
      Sigma.algebra, Contextual.algebra, Internal.DependentJudgments.operation,
      SplitSheaf.model, SplitSheaf.structuralModel]

/-- A concrete interpretation on the original smooth site, at its small section universe. -/
def smoothSourceModel :=
  predicateCodeModel (SmoothOpenSite.finiteOrdinal 1)
    (SplitSheaf.constant (SmoothOpenSite.finiteOrdinal 1) (SmoothOpenSite.finiteOrdinal 1))

/-- The smooth classifier has small sections because the site itself is small. -/
abbrev smoothPredicateCodes : Sheaf SmoothOpenSite.topology Type :=
  SheafPredicateCode.codes SmoothOpenSite.topology

/-- A predicate on a small finite object retains its local image after lifting. -/
theorem lifted_finite_image (n : Nat)
    (P : Subfunctor (SmoothOpenSite.finiteOrdinal n).obj) :
    SheafUniverse.predicate.{0, 0, 0, 1} (SheafImage.localImage P (𝟙 _)) =
      SheafImage.localImage (SheafUniverse.predicate P) (SheafUniverse.map (𝟙 _)) :=
  SheafUniverse.predicate_image P (𝟙 _)
/-- Recovery uses a pairwise identity term, without a host proposition premise. -/
def propositionModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Proposition.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
    (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)

theorem source_proposition_recovery (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (t : SplitSheaf.Tm (SplitSheaf.propositionType A)) :
    Proposition.recoveryConclusion.Eval (propositionModel Base Fiber).toAlgebra
      ![.context Γ, .family Γ A, .term Γ (SplitSheaf.propositionType A) ⟨t⟩] := by
  apply Proposition.recoveryDerivation.sound (propositionModel Base Fiber)
  intro p hp
  simp only [Proposition.recoveryAssumptions, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Γ, A, rfl, rfl⟩
  · refine ⟨Γ, SplitSheaf.propositionType A, ULift.up t, rfl, ?_, rfl⟩
    exact Proposition.isPropType_eval (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
      (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
      (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)
      _ (.var 0) (.var 1) Γ A rfl rfl
/-- Abstraction commutes with arbitrary parameter maps, without invertibility assumptions. -/
theorem source_function_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A)) (t : SplitSheaf.Tm B) (σ : Δ ⟶ Γ) :
    Internal.DependentJudgments.Pi.Reindexing.lamSubRule.conclusion.Eval
      (Internal.DependentJudgments.Pi.algebra (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber))
      ![.context Γ,.family Γ A,.family (SplitSheaf.extension A) B,
        .term (SplitSheaf.extension A) B ⟨t⟩,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply Internal.DependentJudgments.Pi.Reindexing.lamSubDerivation.sound
    (Internal.DependentJudgments.Pi.Reindexing.model (SplitSheaf.model Base Fiber)
      (SplitSheaf.piStable Base Fiber) (SplitSheaf.sigmaStable Base Fiber))
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 4 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · refine ⟨SplitSheaf.extension A,B,?_,rfl⟩
    simp [Internal.DependentJudgments.Pi.extend,GuardedTheory.Term.eval,
      Internal.DependentJudgments.Pi.Reindexing.model,Internal.DependentJudgments.Pi.algebra,
      Sigma.algebra,Contextual.algebra,Internal.DependentJudgments.operation,
      SplitSheaf.model,SplitSheaf.structuralModel]
  · refine ⟨SplitSheaf.extension A,B,ULift.up t,?_,rfl,rfl⟩
    simp [Internal.DependentJudgments.Pi.extend,GuardedTheory.Term.eval,
      Internal.DependentJudgments.Pi.Reindexing.model,Internal.DependentJudgments.Pi.algebra,
      Sigma.algebra,Contextual.algebra,Internal.DependentJudgments.operation,
      SplitSheaf.model,SplitSheaf.structuralModel]
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
/-- Local disjunction with falsehood preserves an arbitrary closed proposition. -/
def arbitraryPropositionOrFalse (Γ : Sheaf J (Type w))
    (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    SplitSheaf.extension (SplitSheaf.localOr (SplitSheaf.proofType P hP) (SplitSheaf.falseType Γ)) ≅
      SplitSheaf.extension (SplitSheaf.proofType P hP) :=
  SplitSheaf.localOrFalseIso _ (SplitSheaf.proofType_proposition P hP)

open SquareKit.SmoothOpenSite

theorem source_finite_substitution (Γ Δ : Sheaf topology Type)
    (n : SplitSheaf.Tm (naturalType Γ)) (σ : Δ ⟶ Γ) :
    IndexedBase.fiberSubRule.conclusion.Eval finiteSourceModel.toAlgebra
      ![.context Γ,.term Γ (naturalType Γ) ⟨n⟩,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply IndexedBase.fiberSubDerivation.sound finiteSourceModel
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 2 at i
  fin_cases i
  · refine ⟨Γ,naturalType Γ,ULift.up n,rfl,?_,rfl⟩
    rfl
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩

/-- Every actual natural-bound map is represented by a source term. -/
def arbitraryBoundSourceIso (Γ : Sheaf topology Type) (n : Γ ⟶ naturalObject) :
    SplitSheaf.extension (finiteType (SplitSheaf.constantTerm naturalObject n)) ≅ boundedFamily n :=
  finiteTypeIso (SplitSheaf.constantTerm naturalObject n)
/-- Falsehood elimination into an arbitrary closed proposition survives base change. -/
theorem arbitrary_proposition_false_naturality (Γ Δ : Sheaf J (Type w))
    (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) (σ : Δ ⟶ Γ) :
    SplitSheaf.falseEliminateMap (SplitSheaf.tySub (SplitSheaf.proofType P hP) σ)
        (SplitSheaf.proposition_sub _ (SplitSheaf.proofType_proposition P hP) σ) ≫
        SplitSheaf.lift (SplitSheaf.proofType P hP) σ =
      SplitSheaf.falseMap σ ≫ SplitSheaf.falseEliminateMap (SplitSheaf.proofType P hP)
        (SplitSheaf.proofType_proposition P hP) :=
  SplitSheaf.falseEliminateMap_natural _ (SplitSheaf.proofType_proposition P hP) σ

end Examples.SheafComprehensionSource

namespace Examples.SheafLocalLogic
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  LocalLogic.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
    (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)
    (SplitSheaf.localLogicCapability Base Fiber)

theorem source_join_beta (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A B D : SplitSheaf.Ty Γ) (hD : SplitSheaf.IsProposition D)
    (a : SplitSheaf.Tm (SplitSheaf.tySub D (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (SplitSheaf.tySub D (SplitSheaf.p B))) :
    LocalLogic.betaLeftRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.family Γ B,.family Γ D,
        .term (SplitSheaf.extension A) (SplitSheaf.tySub D (SplitSheaf.p A)) ⟨a⟩,
        .term (SplitSheaf.extension B) (SplitSheaf.tySub D (SplitSheaf.p B)) ⟨b⟩] := by
  apply LocalLogic.betaLeftDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 6 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · exact ⟨Γ,B,rfl,rfl⟩
  · exact ⟨Γ,D,rfl,rfl⟩
  · exact ⟨Γ,D,rfl,rfl,hD⟩
  · refine ⟨SplitSheaf.extension A,SplitSheaf.tySub D (SplitSheaf.p A),ULift.up a,?_,?_,rfl⟩ <;>
      simp [LocalLogic.Syntax.extend,LocalLogic.Syntax.subTy,LocalLogic.Syntax.weaken,
        GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,LocalLogic.model,LocalLogic.algebra,IndexedBase.algebra,
        Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Internal.DependentJudgments.Pi.algebra,Sigma.algebra,
        Contextual.algebra,operation,SplitSheaf.model,SplitSheaf.structuralModel]
  · refine ⟨SplitSheaf.extension B,SplitSheaf.tySub D (SplitSheaf.p B),ULift.up b,?_,?_,rfl⟩ <;>
      simp [LocalLogic.Syntax.extend,LocalLogic.Syntax.subTy,LocalLogic.Syntax.weaken,
        GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,LocalLogic.model,LocalLogic.algebra,IndexedBase.algebra,
        Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Internal.DependentJudgments.Pi.algebra,Sigma.algebra,
        Contextual.algebra,operation,SplitSheaf.model,SplitSheaf.structuralModel]
end Examples.SheafLocalLogic

namespace Examples.SheafFiniteSource
open CategoryTheory SquareKit SplitSheaf SmoothOpenSite Internal.DependentJudgments
theorem source_finite_decision (Γ : Sheaf topology Type) (n : Tm (naturalType Γ))
    (x y : Tm (finiteType n)) :
    Finite.decisionRule.conclusion.Eval finiteLogicModel.toAlgebra
      ![.context Γ,.term Γ (naturalType Γ) ⟨n⟩,.term Γ (finiteType n) ⟨x⟩,.term Γ (finiteType n) ⟨y⟩] := by
  apply Finite.decisionDerivation.sound finiteLogicModel
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 3 at i
  fin_cases i
  · refine ⟨Γ,naturalType Γ,ULift.up n,rfl,?_,rfl⟩
    rfl
  · refine ⟨Γ,finiteType n,ULift.up x,rfl,?_,rfl⟩
    simp [Finite.Syntax.fiber,GuardedTheory.Term.eval,GuardedTheory.Term.app,finiteLogicModel,Finite.model,Finite.algebra,
      LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,finiteModel,SplitSheaf.model,
      SplitSheaf.structuralModel,finiteType,naturalType]
  · refine ⟨Γ,finiteType n,ULift.up y,rfl,?_,rfl⟩
    simp [Finite.Syntax.fiber,GuardedTheory.Term.eval,GuardedTheory.Term.app,finiteLogicModel,Finite.model,Finite.algebra,
      LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,finiteModel,SplitSheaf.model,
      SplitSheaf.structuralModel,finiteType,naturalType]
end Examples.SheafFiniteSource

namespace Examples.SheafTruncationReindex
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Truncation.Reindexing.model (SplitSheaf.model Base Fiber) (SplitSheaf.truncStable Base Fiber)
    (SplitSheaf.sigmaStable Base Fiber) (SplitSheaf.piStable Base Fiber)

theorem source_eliminate_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A B : SplitSheaf.Ty Γ) (hB : SplitSheaf.IsProposition B)
    (t : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    Truncation.Reindexing.eliminateSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.family Γ B,
        .term (SplitSheaf.extension A) (SplitSheaf.tySub B (SplitSheaf.p A)) ⟨t⟩,
        .context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply Truncation.Reindexing.eliminateSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 5 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · exact ⟨Γ,B,rfl,rfl⟩
  · exact ⟨Γ,B,rfl,rfl,hB⟩
  · refine ⟨SplitSheaf.extension A,SplitSheaf.tySub B (SplitSheaf.p A),ULift.up t,?_,?_,rfl⟩ <;>
      simp [Truncation.extend,Truncation.Reindexing.subTy,Truncation.weaken,
        GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,
        Truncation.Reindexing.model,Truncation.algebra,Internal.DependentJudgments.Pi.algebra,
        Sigma.algebra,Contextual.algebra,operation,SplitSheaf.model,SplitSheaf.structuralModel]
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
end Examples.SheafTruncationReindex

namespace Examples.SheafPredicateCodeReindex
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  PredicateCode.Reindexing.model (SplitSheaf.model Base Fiber)
    (SplitSheaf.sigmaStable Base Fiber) (SplitSheaf.piStable Base Fiber)
    (SplitSheaf.truncStable Base Fiber) (SplitSheaf.predicateCodeStable Base Fiber)

theorem source_collect_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A)) (σ : Δ ⟶ Γ) :
    PredicateCode.Reindexing.collectSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.family (SplitSheaf.extension A) B,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply PredicateCode.Reindexing.collectSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 3 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · refine ⟨SplitSheaf.extension A,B,?_,rfl⟩
    simp [PredicateCode.extend,GuardedTheory.Term.eval,GuardedTheory.Term.app,
      sourceModel,PredicateCode.Reindexing.model,PredicateCode.algebra,Truncation.algebra,
      Internal.DependentJudgments.Pi.algebra,Sigma.algebra,Contextual.algebra,
      operation,SplitSheaf.model,SplitSheaf.structuralModel]
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩

theorem source_holds_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (c : SplitSheaf.Tm (SplitSheaf.predicateCodes A)) (σ : Δ ⟶ Γ) :
    PredicateCode.Reindexing.holdsSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.term Γ (SplitSheaf.predicateCodes A) ⟨c⟩,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply PredicateCode.Reindexing.holdsSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 3 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · exact ⟨Γ,SplitSheaf.predicateCodes A,ULift.up c,rfl,rfl,rfl⟩
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
end Examples.SheafPredicateCodeReindex

namespace Examples.SheafPropositionReindex
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Proposition.Reindexing.model (SplitSheaf.model Base Fiber)
    (SplitSheaf.sigmaStable Base Fiber) (SplitSheaf.piStable Base Fiber)
    (SplitSheaf.truncStable Base Fiber) (SplitSheaf.predicateCodeStable Base Fiber)
    (SplitSheaf.propositionStable Base Fiber)

theorem source_witness_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ) (hA : SplitSheaf.IsProposition A) (σ : Δ ⟶ Γ) :
    Proposition.Reindexing.witnessSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply Proposition.Reindexing.witnessSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 2 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl,hA⟩
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
end Examples.SheafPropositionReindex

namespace Examples.SheafLocalLogicReindex
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  LocalLogic.Reindexing.model (SplitSheaf.model Base Fiber)
    (SplitSheaf.sigmaStable Base Fiber) (SplitSheaf.piStable Base Fiber)
    (SplitSheaf.truncStable Base Fiber) (SplitSheaf.predicateCodeStable Base Fiber)
    (SplitSheaf.propositionStable Base Fiber) (SplitSheaf.localLogicStable Base Fiber)

theorem source_eliminate_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (A B D : SplitSheaf.Ty Γ) (hD : SplitSheaf.IsProposition D)
    (a : SplitSheaf.Tm (SplitSheaf.tySub D (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (SplitSheaf.tySub D (SplitSheaf.p B))) (σ : Δ ⟶ Γ) :
    LocalLogic.Reindexing.eliminateSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ A,.family Γ B,.family Γ D,
        .term (SplitSheaf.extension A) (SplitSheaf.tySub D (SplitSheaf.p A)) ⟨a⟩,
        .term (SplitSheaf.extension B) (SplitSheaf.tySub D (SplitSheaf.p B)) ⟨b⟩,
        .context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply LocalLogic.Reindexing.eliminateSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 7 at i
  fin_cases i
  · exact ⟨Γ,A,rfl,rfl⟩
  · exact ⟨Γ,B,rfl,rfl⟩
  · exact ⟨Γ,D,rfl,rfl⟩
  · exact ⟨Γ,D,rfl,rfl,hD⟩
  · refine ⟨SplitSheaf.extension A,SplitSheaf.tySub D (SplitSheaf.p A),ULift.up a,?_,?_,rfl⟩ <;>
      simp [LocalLogic.Syntax.extend,LocalLogic.Reindexing.subTy,LocalLogic.Reindexing.weaken,
        GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,LocalLogic.Reindexing.model,LocalLogic.algebra,IndexedBase.algebra,
        Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Internal.DependentJudgments.Pi.algebra,Sigma.algebra,
        Contextual.algebra,operation,SplitSheaf.model,SplitSheaf.structuralModel]
  · refine ⟨SplitSheaf.extension B,SplitSheaf.tySub D (SplitSheaf.p B),ULift.up b,?_,?_,rfl⟩ <;>
      simp [LocalLogic.Syntax.extend,LocalLogic.Reindexing.subTy,LocalLogic.Reindexing.weaken,
        GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,LocalLogic.Reindexing.model,LocalLogic.algebra,IndexedBase.algebra,
        Proposition.algebra,PredicateCode.algebra,Truncation.algebra,Internal.DependentJudgments.Pi.algebra,Sigma.algebra,
        Contextual.algebra,operation,SplitSheaf.model,SplitSheaf.structuralModel]
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩

theorem source_false_eliminate_substitution (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ Δ : Sheaf J (Type (max u v))) (D : SplitSheaf.Ty Γ) (hD : SplitSheaf.IsProposition D) (σ : Δ ⟶ Γ) :
    LocalLogic.Reindexing.falseEliminateSubRule.conclusion.Eval (sourceModel Base Fiber).toAlgebra
      ![.context Γ,.family Γ D,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply LocalLogic.Reindexing.falseEliminateSubDerivation.sound (sourceModel Base Fiber)
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 2 at i
  fin_cases i
  · exact ⟨Γ,D,rfl,rfl,hD⟩
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
end Examples.SheafLocalLogicReindex

namespace Examples.SheafFiniteReindex
open CategoryTheory SquareKit SplitSheaf SmoothOpenSite Internal.DependentJudgments
def sourceModel := Finite.Reindexing.model finiteModel (sigmaStable naturalObject ordinalType)
  (piStable naturalObject ordinalType) (truncStable naturalObject ordinalType)
  (predicateCodeStable naturalObject ordinalType) (propositionStable naturalObject ordinalType)
  (localLogicStable naturalObject ordinalType) finiteStable

theorem source_decision_substitution (Γ Δ : Sheaf topology Type) (n : Tm (naturalType Γ))
    (x y : Tm (finiteType n)) (σ : Δ ⟶ Γ) :
    Finite.Reindexing.decisionSubRule.conclusion.Eval sourceModel.toAlgebra
      ![.context Γ,.term Γ (naturalType Γ) ⟨n⟩,.term Γ (finiteType n) ⟨x⟩,.term Γ (finiteType n) ⟨y⟩,
        .context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply Finite.Reindexing.decisionSubDerivation.sound sourceModel
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 4 at i
  fin_cases i
  · refine ⟨Γ,naturalType Γ,ULift.up n,rfl,?_,rfl⟩
    rfl
  · refine ⟨Γ,finiteType n,ULift.up x,rfl,?_,rfl⟩
    simp [Finite.Syntax.fiber,GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,Finite.Reindexing.model,Finite.algebra,
      LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,finiteModel,SplitSheaf.model,
      SplitSheaf.structuralModel,finiteType,naturalType]
  · refine ⟨Γ,finiteType n,ULift.up y,rfl,?_,rfl⟩
    simp [Finite.Syntax.fiber,GuardedTheory.Term.eval,GuardedTheory.Term.app,sourceModel,Finite.Reindexing.model,Finite.algebra,
      LocalLogic.algebra,IndexedBase.algebra,IndexedBase.operation,finiteModel,SplitSheaf.model,
      SplitSheaf.structuralModel,finiteType,naturalType]
  · exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩

theorem source_zero_substitution (Γ Δ : Sheaf topology Type) (σ : Δ ⟶ Γ) :
    Finite.Reindexing.zeroSubRule.conclusion.Eval sourceModel.toAlgebra
      ![.context Γ,.context Δ,.substitution Δ Γ ⟨σ⟩] := by
  apply Finite.Reindexing.zeroSubDerivation.sound sourceModel
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨i,rfl⟩
  change Fin 1 at i
  fin_cases i
  exact ⟨Δ,Γ,ULift.up σ,rfl,rfl,rfl⟩
end Examples.SheafFiniteReindex
