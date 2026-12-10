import SquareKit.Internal.DependentJudgments.Finite.Fibers
import SquareKit.SmoothFiniteLogic

/-! Interpretation of the derived finite-fiber source witness in smooth sheaves. -/
noncomputable section
namespace Examples.SheafFiniteFiber
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev premises : Fin 5 → Finite.Judgment (Fin 6) :=
  ![Finite.Fiber.family (.var 0) (.var 1),
    Finite.Fiber.term (.var 0) (Finite.Syntax.base (.var 0)) (.var 2),
    Finite.Fiber.term (Finite.Fiber.extend (.var 0) (.var 1))
      (Finite.Fiber.subTy (Finite.Syntax.fiber (.var 2)) (Finite.Fiber.weaken (.var 0) (.var 1))) (.var 3),
    Finite.Fiber.term (.var 0) (Finite.Syntax.fiber (.var 2)) (.var 4),
    Finite.Fiber.term (Finite.Fiber.injectivityContext (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3))
      (Finite.Fiber.injectivityBody (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3)) (.var 5)]
private def hypothesis (i : Fin 5) : Derivation Finite.Reindexing.theory
    (List.ofFn premises) (premises i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)

abbrev sourceFiber : Finite.Expression (Fin 6) :=
  Finite.Fiber.fiber (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3) (.var 4)
def sourceWitness := Finite.Fiber.finiteFiberIsProp (hypothesis 0) (hypothesis 1)
  (hypothesis 2) (hypothesis 3) (hypothesis 4)
def sourceProposition := Finite.Fiber.finiteFiberProposition (hypothesis 0) (hypothesis 1)
  (hypothesis 2) (hypothesis 3) (hypothesis 4)
def sourceRecovery := Finite.Fiber.finiteFiberRecovery (hypothesis 0) (hypothesis 1)
  (hypothesis 2) (hypothesis 3) (hypothesis 4)

def sourceModel := Finite.Reindexing.model SmoothOpenSite.finiteModel
  (SplitSheaf.sigmaStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.piStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.truncStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.predicateCodeStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.propositionStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.localLogicStable SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  SmoothOpenSite.finiteStable

abbrev Context := Sheaf SmoothOpenSite.topology Type
variable {Γ : Context}
abbrev pairContext (A : SplitSheaf.Ty Γ) := SplitSheaf.extension (SplitSheaf.duplicate A)
abbrev pairBase (A : SplitSheaf.Ty Γ) : pairContext A ⟶ Γ :=
  SplitSheaf.p (SplitSheaf.duplicate A) ≫ SplitSheaf.p A
abbrev first (A : SplitSheaf.Ty Γ) :=
  SplitSheaf.tmSub (SplitSheaf.q A) (SplitSheaf.p (SplitSheaf.duplicate A))
abbrev second (A : SplitSheaf.Ty Γ) := SplitSheaf.q (SplitSheaf.duplicate A)
abbrev image (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A)))
    (x : SplitSheaf.Tm (SplitSheaf.tySub A (pairBase A))) :=
  SplitSheaf.tmSub e (SplitSheaf.pair A (pairBase A) x)
abbrev imageRelation (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) :=
  SplitSheaf.identityType (SplitSheaf.tySub B (pairBase A))
    (image A B e (first A)) (image A B e (second A))
abbrev injectivityContext (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) :=
  SplitSheaf.extension (imageRelation A B e)
abbrev injectivityBody (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) :=
  SplitSheaf.tySub (SplitSheaf.duplicateBody A) (SplitSheaf.p (imageRelation A B e))
abbrev fiber (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) (i : SplitSheaf.Tm B) :=
  SplitSheaf.sigma A (SplitSheaf.identityType (SplitSheaf.tySub B (SplitSheaf.p A))
    e (SplitSheaf.tmSub i (SplitSheaf.p A)))

variable (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
  (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
  (i : SplitSheaf.Tm (SmoothOpenSite.finiteType n))
  (d : SplitSheaf.Tm (injectivityBody A (SmoothOpenSite.finiteType n) e))
def environment : Fin 6 → Value SmoothOpenSite.finiteModel.toStructuralModel :=
  ![.context Γ, .family Γ A, .term Γ (SmoothOpenSite.naturalType Γ) ⟨n⟩,
    .term (SplitSheaf.extension A) (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)) ⟨e⟩,
    .term Γ (SmoothOpenSite.finiteType n) ⟨i⟩,
    .term (injectivityContext A (SmoothOpenSite.finiteType n) e)
      (injectivityBody A (SmoothOpenSite.finiteType n) e) ⟨d⟩]


attribute [local simp] Finite.Fiber.family Finite.Fiber.term Finite.Fiber.context
  Finite.Fiber.extend Finite.Fiber.subTy Finite.Fiber.subTm Finite.Fiber.weaken
  Finite.Fiber.generic Finite.Fiber.comp Finite.Fiber.pair Finite.Fiber.identity
  Finite.Fiber.duplicate Finite.Fiber.pairwiseContext Finite.Fiber.pairwiseBody
  Finite.Fiber.genericBase Finite.Fiber.genericFirst Finite.Fiber.genericSecond
  Finite.Fiber.applyAt Finite.Fiber.imageRelation Finite.Fiber.injectivityContext
  Finite.Fiber.injectivityBody Finite.Fiber.fiber Finite.Fiber.fiberBody Finite.Fiber.sigma
  Finite.Syntax.base Finite.Syntax.fiber
  Finite.Syntax.family Finite.Syntax.term Finite.Syntax.context
  Finite.Syntax.extend Finite.Syntax.subTy Finite.Syntax.weaken Finite.Syntax.identity
  Finite.Reindexing.subTm Finite.Reindexing.generic Finite.Reindexing.comp Finite.Reindexing.pairSub
  Term.eval Term.app FinitaryTerm.fold sourceModel Finite.Reindexing.model
  Finite.algebra LocalLogic.algebra IndexedBase.algebra Proposition.algebra
  PredicateCode.algebra Truncation.algebra SquareKit.Internal.DependentJudgments.Pi.algebra Sigma.algebra Contextual.algebra
  Finite.operation LocalLogic.operation IndexedBase.operation Proposition.operation
  PredicateCode.operation Truncation.operation SquareKit.Internal.DependentJudgments.Pi.operation Sigma.operation Contextual.operation
  SquareKit.Internal.DependentJudgments.operation
  environment SmoothOpenSite.finiteModel SplitSheaf.model SplitSheaf.structuralModel

private theorem pair_projection_assoc {Δ Θ : Context} (B : SplitSheaf.Ty Γ)
    (σ : Δ ⟶ Γ) (x : SplitSheaf.Tm (SplitSheaf.tySub B σ)) (τ : Γ ⟶ Θ) :
    SplitSheaf.pair B σ x ≫ SplitSheaf.p B ≫ τ = σ ≫ τ := by
  rw [← Category.assoc, SplitSheaf.pair_p]

local macro "normalize_fiber_source" : tactic =>
  `(tactic| simp only [Finite.Fiber.family,
    Finite.Fiber.term,
    Finite.Fiber.context,
    Finite.Fiber.extend,
    Finite.Fiber.subTy,
    Finite.Fiber.subTm,
    Finite.Fiber.weaken,
    Finite.Fiber.generic,
    Finite.Fiber.comp,
    Finite.Fiber.pair,
    Finite.Fiber.identity,
    Finite.Fiber.duplicate,
    Finite.Fiber.pairwiseContext,
    Finite.Fiber.pairwiseBody,
    Finite.Fiber.genericBase,
    Finite.Fiber.genericFirst,
    Finite.Fiber.genericSecond,
    Finite.Fiber.applyAt,
    Finite.Fiber.imageRelation,
    Finite.Fiber.injectivityContext,
    Finite.Fiber.injectivityBody,
    Finite.Fiber.fiber,
    Finite.Fiber.fiberBody,
    Finite.Fiber.sigma,
    Finite.Syntax.base,
    Finite.Syntax.fiber,
    Finite.Syntax.family,
    Finite.Syntax.term,
    Finite.Syntax.context,
    Finite.Syntax.extend,
    Finite.Syntax.subTy,
    Finite.Syntax.weaken,
    Finite.Syntax.identity,
    Finite.Reindexing.subTm,
    Finite.Reindexing.generic,
    Finite.Reindexing.comp,
    Finite.Reindexing.pairSub,
    Term.eval,
    Term.app,
    FinitaryTerm.fold,
    sourceModel,
    Finite.Reindexing.model,
    Finite.algebra,
    LocalLogic.algebra,
    IndexedBase.algebra,
    Proposition.algebra,
    PredicateCode.algebra,
    Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra,
    Sigma.algebra,
    Contextual.algebra,
    Finite.operation,
    LocalLogic.operation,
    IndexedBase.operation,
    Proposition.operation,
    PredicateCode.operation,
    Truncation.operation,
    SquareKit.Internal.DependentJudgments.Pi.operation,
    Sigma.operation,
    Contextual.operation,
    SquareKit.Internal.DependentJudgments.operation,
    environment,
    SmoothOpenSite.finiteModel,
    SplitSheaf.model,
    SplitSheaf.structuralModel,
    premises,
    injectivityContext,
    injectivityBody,
    imageRelation,
    image,
    first,
    second,
    pairContext,
    pairBase,
    SplitSheaf.duplicate,
    SplitSheaf.duplicateBody,
    Contextual.point,
    Value.termIn_term,
    Value.termAt_term,
    Value.familyAt_family,
    Value.substitutionAt_substitution,
    Matrix.cons_val_zero,
    Matrix.cons_val_one,
    Matrix.cons_val_two,
    Matrix.cons_val_three,
    Matrix.cons_val_four,
    Matrix.head_cons,
    Matrix.tail_cons,
    Option.map_some,
    Option.bind_some, Id.run, pair_projection_assoc,
    SplitSheaf.tySub_comp, SplitSheaf.pair_p, Category.assoc])

private theorem premises_valid : ∀ p ∈ List.ofFn premises,
    p.Eval sourceModel.toAlgebra (environment A n e i d) := by
  simp only [SmoothOpenSite.finiteType, SplitSheaf.tySub_comp] at e i d ⊢
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨k,rfl⟩
  fin_cases k
  · exact ⟨Γ,A,rfl,rfl⟩
  · refine ⟨Γ,SmoothOpenSite.naturalType Γ,ULift.up n,rfl,?_,rfl⟩
    normalize_fiber_source
  · refine ⟨SplitSheaf.extension A,SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A),
      ULift.up e,?_,?_,rfl⟩ <;> normalize_fiber_source
  · refine ⟨Γ,SmoothOpenSite.finiteType n,ULift.up i,rfl,?_,rfl⟩
    normalize_fiber_source
  · refine ⟨injectivityContext A (SmoothOpenSite.finiteType n) e,
      injectivityBody A (SmoothOpenSite.finiteType n) e,ULift.up d,?_,?_,rfl⟩ <;>
      normalize_fiber_source <;>
      simp (disch := rfl) [Value.termAt, Value.familyAt,
        ← Category.assoc, pure] <;> first | rfl | exact ⟨rfl, rfl⟩

/-- The exact chosen two-Pi source witness is interpreted under actual sheaf inputs. -/
theorem witness_sound :
    (Finite.Fiber.term (.var 0) (Finite.Fiber.isPropType (.var 0) sourceFiber) sourceWitness.1).Eval
      sourceModel.toAlgebra (environment A n e i d) :=
  sourceWitness.2.sound sourceModel (environment A n e i d) (premises_valid A n e i d)


/-- Injectivity is required in every local fiber, not just on global sections. -/
def LocallyInjective (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A))) : Prop :=
  ∀ U (γ : Γ.obj.obj U), Function.Injective
    (fun a : A.family.obj (Γ.obj.elementsMk U γ) =>
      (show B.family.obj (Γ.obj.elementsMk U γ) from
        e.val ((SplitSheaf.extension A).obj.elementsMk U ⟨γ,a⟩)))

def injectivitySection (A B : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A)))
    (h : LocallyInjective A B e) : SplitSheaf.Tm (injectivityBody A B e) := by
  unfold injectivityBody SplitSheaf.duplicateBody
  rw [SplitSheaf.identityType_sub]
  apply SplitSheaf.prove
  intro U z
  exact h U z.1.1.1 z.2.down.down

theorem fiber_eval : sourceFiber.eval sourceModel.toAlgebra (environment A n e i d) =
    .family Γ (fiber A (SmoothOpenSite.finiteType n) e i) := by
  simp only [sourceFiber, fiber]
  normalize_fiber_source
  simp only [Sigma.inputs, SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability]
  simp (disch := rfl) [Value.familyAt, pure]


theorem proposition_type_eval :
    (Finite.Fiber.isPropType (.var 0) sourceFiber).eval sourceModel.toAlgebra
      (environment A n e i d) =
      .family Γ (SplitSheaf.propositionType (fiber A (SmoothOpenSite.finiteType n) e i)) := by
  simp only [Finite.Fiber.isPropType, Finite.Fiber.pi, Finite.Syntax.pi,
    Finite.Fiber.duplicate, Finite.Fiber.pairwiseBody, Finite.Fiber.subTy,
    Finite.Fiber.weaken, Finite.Fiber.extend, Finite.Fiber.identity,
    Finite.Fiber.subTm, Finite.Fiber.generic]
  normalize_fiber_source
  simp [fiber, Sigma.inputs,
    SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability,
    SplitSheaf.piStable, SplitSheaf.piCapability,
    SplitSheaf.propositionType, SplitSheaf.duplicate, SplitSheaf.duplicateBody,
    Value.termAt, Value.familyAt, pure]


private theorem witness_exists :
    ∃ t : SplitSheaf.Tm (SplitSheaf.propositionType (fiber A (SmoothOpenSite.finiteType n) e i)),
      sourceWitness.1.eval sourceModel.toAlgebra (environment A n e i d) =
        .term Γ (SplitSheaf.propositionType (fiber A (SmoothOpenSite.finiteType n) e i)) ⟨t⟩ := by
  obtain ⟨Γ',B,t,hΓ,hB,ht⟩ := witness_sound A n e i d
  change Value.context Γ = Value.context Γ' at hΓ
  cases Value.context.inj hΓ
  have hb := congrArg (Value.familyAt (M := SmoothOpenSite.finiteModel.toStructuralModel) Γ)
    ((proposition_type_eval A n e i d).symm.trans hB)
  simp only [Value.familyAt_family, Option.some.injEq] at hb
  cases hb
  exact ⟨t.down,ht⟩

/-- The interpreted term is fixed by evaluation of the derived source expression. -/
def interpretedWitness :
    SplitSheaf.Tm (SplitSheaf.propositionType (fiber A (SmoothOpenSite.finiteType n) e i)) :=
  Classical.choose (witness_exists A n e i d)

theorem interpretedWitness_eval :
    sourceWitness.1.eval sourceModel.toAlgebra (environment A n e i d) =
      .term Γ (SplitSheaf.propositionType (fiber A (SmoothOpenSite.finiteType n) e i))
        ⟨interpretedWitness A n e i d⟩ :=
  Classical.choose_spec (witness_exists A n e i d)

include d in
theorem fiber_proposition : SplitSheaf.IsProposition (fiber A (SmoothOpenSite.finiteType n) e i) :=
  SplitSheaf.proposition_recognize _ (interpretedWitness A n e i d)


abbrev recoveryContext := Finite.Fiber.extend (.var 0) (Finite.Fiber.trunc sourceFiber)
abbrev recoveryType := Finite.Fiber.subTy sourceFiber
  (Finite.Fiber.weaken (.var 0) (Finite.Fiber.trunc sourceFiber))
abbrev recoveryExpression := Finite.Fiber.eliminate sourceFiber sourceFiber
  (Finite.Fiber.generic (.var 0) sourceFiber)

theorem recovery_context_eval : recoveryContext.eval sourceModel.toAlgebra
    (environment A n e i d) =
    .context (SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i))) := by
  simp [Finite.Fiber.trunc, sourceFiber, fiber, Sigma.inputs, Contextual.point,
    SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability, SplitSheaf.truncStable,
    SplitSheaf.truncCapability, pure, Id.run]

theorem recovery_type_eval : recoveryType.eval sourceModel.toAlgebra
    (environment A n e i d) =
    .family (SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))
      (SplitSheaf.tySub (fiber A (SmoothOpenSite.finiteType n) e i)
        (SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))) := by
  simp [Finite.Fiber.trunc, sourceFiber, fiber, Sigma.inputs, Contextual.point,
    SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability, SplitSheaf.truncStable,
    SplitSheaf.truncCapability, pure, Id.run]

private theorem recovery_exists :
    ∃ t : SplitSheaf.Tm (SplitSheaf.tySub (fiber A (SmoothOpenSite.finiteType n) e i)
        (SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))),
      recoveryExpression.eval sourceModel.toAlgebra (environment A n e i d) =
        .term (SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))
          (SplitSheaf.tySub (fiber A (SmoothOpenSite.finiteType n) e i)
            (SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))) ⟨t⟩ := by
  obtain ⟨Γ',B,t,hΓ,hB,ht⟩ :=
    sourceRecovery.sound sourceModel (environment A n e i d) (premises_valid A n e i d)
  have hg := (recovery_context_eval A n e i d).symm.trans hΓ
  cases Value.context.inj hg
  have hb := congrArg (Value.familyAt (M := SmoothOpenSite.finiteModel.toStructuralModel)
    (SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i))))
    ((recovery_type_eval A n e i d).symm.trans hB)
  simp only [Value.familyAt_family, Option.some.injEq] at hb
  cases hb
  exact ⟨t.down,ht⟩

def interpretedRecovery : SplitSheaf.Tm (SplitSheaf.tySub (fiber A (SmoothOpenSite.finiteType n) e i)
    (SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))) :=
  Classical.choose (recovery_exists A n e i d)

theorem interpretedRecovery_eval :
    recoveryExpression.eval sourceModel.toAlgebra (environment A n e i d) =
      .term (SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)))
        (SplitSheaf.tySub (fiber A (SmoothOpenSite.finiteType n) e i)
          (SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i))))
        ⟨interpretedRecovery A n e i d⟩ :=
  Classical.choose_spec (recovery_exists A n e i d)

def recoveryMap : SplitSheaf.extension (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)) ⟶
    SplitSheaf.extension (fiber A (SmoothOpenSite.finiteType n) e i) :=
  SplitSheaf.pair _ _ (interpretedRecovery A n e i d)

theorem recovery_projection : recoveryMap A n e i d ≫
    SplitSheaf.p (fiber A (SmoothOpenSite.finiteType n) e i) =
    SplitSheaf.p (SplitSheaf.trunc (fiber A (SmoothOpenSite.finiteType n) e i)) := rfl

theorem recoveryMap_eq : recoveryMap A n e i d =
    SplitSheaf.truncRecMap (fiber A (SmoothOpenSite.finiteType n) e i)
      (fiber A (SmoothOpenSite.finiteType n) e i) (fiber_proposition A n e i d)
      (SplitSheaf.q (fiber A (SmoothOpenSite.finiteType n) e i)) := by
  unfold recoveryMap
  have h := (SplitSheaf.proposition_terms _
    (SplitSheaf.proposition_sub _ (fiber_proposition A n e i d) _)).elim
      (interpretedRecovery A n e i d)
      (SplitSheaf.truncRec _ _ (fiber_proposition A n e i d) (SplitSheaf.q _))
  rw [h]
  exact SplitSheaf.pair_read _ _ _

theorem recovery_beta : SplitSheaf.truncIntro (fiber A (SmoothOpenSite.finiteType n) e i) ≫
    recoveryMap A n e i d = 𝟙 _ := by
  rw [recoveryMap_eq, SplitSheaf.truncRecMap_beta]
  rfl

abbrev subfamily (B : SplitSheaf.Ty Γ)
    (P : Subfunctor (SplitSheaf.extension B).obj) (hP : SheafPredicate.Closed P) :=
  SplitSheaf.sigma B (SplitSheaf.proofType P hP)
def inclusion (B : SplitSheaf.Ty Γ)
    (P : Subfunctor (SplitSheaf.extension B).obj) (hP : SheafPredicate.Closed P) :
    SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p (subfamily B P hP))) :=
  SplitSheaf.readTerm B ((SplitSheaf.sigmaIso B (SplitSheaf.proofType P hP)).hom ≫
    SplitSheaf.p (SplitSheaf.proofType P hP)) rfl

theorem inclusion_injective (B : SplitSheaf.Ty Γ)
    (P : Subfunctor (SplitSheaf.extension B).obj) (hP : SheafPredicate.Closed P) :
    LocallyInjective (subfamily B P hP) B (inclusion B P hP) := by
  intro U γ a b h
  rcases a with ⟨a,ha⟩
  rcases b with ⟨b,hb⟩
  change a = b at h
  subst b
  exact congrArg (Sigma.mk a) ((SplitSheaf.proofType_proposition P hP _).elim ha hb)

theorem membership (B : SplitSheaf.Ty Γ)
    (P : Subfunctor (SplitSheaf.extension B).obj) (hP : SheafPredicate.Closed P)
    (i : SplitSheaf.Tm B) (x : Γ.obj.Elements) :
    Nonempty ((fiber (subfamily B P hP) B (inclusion B P hP) i).family.obj x) ↔
      P.obj x.obj ⟨x.val,i.val x⟩ := by
  constructor
  · rintro ⟨⟨⟨b,hb⟩,hi⟩⟩
    exact hi.down.down ▸ hb.down.down
  · intro h
    exact ⟨⟨⟨i.val x,⟨⟨h⟩⟩⟩,⟨⟨rfl⟩⟩⟩⟩

/-- The source-derived witness applies to an arbitrary closed finite subobject. -/
def subfamilyWitness
    (P : Subfunctor (SplitSheaf.extension (SmoothOpenSite.finiteType n)).obj)
    (hP : SheafPredicate.Closed P) :
    SplitSheaf.Tm (SplitSheaf.propositionType
      (fiber (subfamily (SmoothOpenSite.finiteType n) P hP) (SmoothOpenSite.finiteType n)
        (inclusion (SmoothOpenSite.finiteType n) P hP) i)) :=
  interpretedWitness _ n _ i (injectivitySection _ _ _ (inclusion_injective _ P hP))

def subfamilyRecovery
    (P : Subfunctor (SplitSheaf.extension (SmoothOpenSite.finiteType n)).obj)
    (hP : SheafPredicate.Closed P) :=
  recoveryMap (subfamily (SmoothOpenSite.finiteType n) P hP) n
    (inclusion (SmoothOpenSite.finiteType n) P hP) i
    (injectivitySection _ _ _ (inclusion_injective _ P hP))

theorem subfamilyRecovery_beta
    (P : Subfunctor (SplitSheaf.extension (SmoothOpenSite.finiteType n)).obj)
    (hP : SheafPredicate.Closed P) :
    SplitSheaf.truncIntro (fiber (subfamily (SmoothOpenSite.finiteType n) P hP)
      (SmoothOpenSite.finiteType n) (inclusion (SmoothOpenSite.finiteType n) P hP) i) ≫
      subfamilyRecovery n i P hP = 𝟙 _ :=
  recovery_beta _ n _ i _

/-- Empty fibers are inhabited only at empty-covered stages. -/
theorem empty_fiber (x : Γ.obj.Elements) :
    Nonempty ((fiber
      (subfamily (SmoothOpenSite.finiteType n) (SheafPredicate.bottom _) SheafPredicate.bottom_closed)
      (SmoothOpenSite.finiteType n)
      (inclusion (SmoothOpenSite.finiteType n) (SheafPredicate.bottom _) SheafPredicate.bottom_closed) i).family.obj x) ↔
      (⊥ : Sieve x.obj.unop) ∈ SmoothOpenSite.topology x.obj.unop :=
  (membership _ _ SheafPredicate.bottom_closed i x).trans (SheafPredicate.mem_bottom _)

/-- No injectivity condition is placed on the parameter substitution. -/
theorem locallyInjective_sub {Δ : Context} (B : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub B (SplitSheaf.p A)))
    (h : LocallyInjective A B f) (σ : Δ ⟶ Γ) :
    LocallyInjective (SplitSheaf.tySub A σ) (SplitSheaf.tySub B σ)
      (SplitSheaf.tmSub f (SplitSheaf.lift A σ)) :=
  fun U γ => h U (σ.hom.app U γ)

/-- Instantiate the source construction after an arbitrary base change. This
is not an equality theorem for the whole chosen source witness. -/
def witness_under_substitution {Δ : Context} (σ : Δ ⟶ Γ)
    (h : LocallyInjective A (SmoothOpenSite.finiteType n) e) :
    SplitSheaf.Tm (SplitSheaf.propositionType
      (fiber (SplitSheaf.tySub A σ) (SmoothOpenSite.finiteType (SplitSheaf.tmSub n σ))
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) (SplitSheaf.tmSub i σ))) :=
  interpretedWitness _ _ _ _
    (injectivitySection _ _ _ (locallyInjective_sub A _ e h σ))


/-- A concrete use of the source result on the empty closed subobject. -/
def emptyWitness := subfamilyWitness n i (SheafPredicate.bottom _) SheafPredicate.bottom_closed

abbrev singletonPredicate (P : Subfunctor Γ.obj) :=
  P.preimage (SplitSheaf.p (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))).hom

theorem singletonPredicate_closed (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    SheafPredicate.Closed (singletonPredicate P) :=
  SheafImage.preimage_isSheaf P _ hP

/-- An arbitrary proposition is retained as membership, without deciding it. -/
def singletonWitness (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :=
  subfamilyWitness (SmoothOpenSite.numeral (Γ := Γ) 1) (SmoothOpenSite.finiteOnePoint Γ)
    (singletonPredicate P) (singletonPredicate_closed P hP)

theorem singleton_membership (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (x : Γ.obj.Elements) :
    Nonempty ((fiber
      (subfamily (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))
        (singletonPredicate P) (singletonPredicate_closed P hP))
      (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))
      (inclusion (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))
        (singletonPredicate P) (singletonPredicate_closed P hP))
      (SmoothOpenSite.finiteOnePoint Γ)).family.obj x) ↔ P.obj x.obj x.val :=
  membership _ _ _ _ x

end Examples.SheafFiniteFiber
