import SquareKit.Internal.DependentJudgments.Finite.Normalization
import Examples.SheafFiniteFiber

/-! Original-domain normalization interpreted in smooth sheaves, with no chosen finite index. -/
noncomputable section
namespace Examples.SheafFiniteNormalization
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
open Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev premises : Fin 4 → Finite.Judgment (Fin 5) :=
  ![family (.var 0) (.var 1), term (.var 0) (Finite.Syntax.base (.var 0)) (.var 2),
    term (extend (.var 0) (.var 1))
      (subTy (Finite.Syntax.fiber (.var 2)) (weaken (.var 0) (.var 1))) (.var 3),
    term (injectivityContext (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3))
      (injectivityBody (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3)) (.var 4)]
private def hypothesis (i : Fin 4) : Derivation Finite.Reindexing.theory
    (List.ofFn premises) (premises i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)

abbrev sourceModel := SheafFiniteFiber.sourceModel
abbrev Context := SheafFiniteFiber.Context
abbrev pairContext := @SheafFiniteFiber.pairContext
abbrev pairBase := @SheafFiniteFiber.pairBase
abbrev first := @SheafFiniteFiber.first
abbrev second := @SheafFiniteFiber.second
abbrev image := @SheafFiniteFiber.image
abbrev imageRelation := @SheafFiniteFiber.imageRelation
abbrev injectivityContext := @SheafFiniteFiber.injectivityContext
abbrev injectivityBody := @SheafFiniteFiber.injectivityBody
variable {Γ : Context}
variable (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
  (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
  (d : SplitSheaf.Tm (injectivityBody A (SmoothOpenSite.finiteType n) e))

def environment : Fin 5 → Value SmoothOpenSite.finiteModel.toStructuralModel :=
  ![.context Γ, .family Γ A, .term Γ (SmoothOpenSite.naturalType Γ) ⟨n⟩,
    .term (SplitSheaf.extension A) (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)) ⟨e⟩,
    .term (injectivityContext A (SmoothOpenSite.finiteType n) e)
      (injectivityBody A (SmoothOpenSite.finiteType n) e) ⟨d⟩]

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
    sourceModel, SheafFiniteFiber.sourceModel,
    SheafFiniteFiber.injectivityContext, SheafFiniteFiber.injectivityBody,
    SheafFiniteFiber.imageRelation, SheafFiniteFiber.image,
    SheafFiniteFiber.pairBase, SheafFiniteFiber.pairContext, SheafFiniteFiber.first, SheafFiniteFiber.second,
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
    p.Eval sourceModel.toAlgebra (environment A n e d) := by
  simp only [SmoothOpenSite.finiteType, SplitSheaf.tySub_comp] at e d ⊢
  intro p hp
  rcases List.mem_ofFn.mp hp with ⟨k,rfl⟩
  fin_cases k
  · exact ⟨Γ,A,rfl,rfl⟩
  · refine ⟨Γ,SmoothOpenSite.naturalType Γ,ULift.up n,rfl,?_,rfl⟩
    normalize_fiber_source
  · refine ⟨SplitSheaf.extension A,SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A),
      ULift.up e,?_,?_,rfl⟩ <;> normalize_fiber_source
  · refine ⟨injectivityContext A (SmoothOpenSite.finiteType n) e,
      injectivityBody A (SmoothOpenSite.finiteType n) e,ULift.up d,?_,?_,rfl⟩ <;>
      normalize_fiber_source <;>
      simp (disch := rfl) [Value.termAt, Value.familyAt,
        ← Category.assoc, pure] <;> first | rfl | exact ⟨rfl, rfl⟩

/-- The original finite-map environment validates its four source assumptions. -/
theorem environment_valid : ∀ p ∈ List.ofFn premises,
    p.Eval sourceModel.toAlgebra (environment A n e d) :=
  premises_valid A n e d

abbrev sourceDomain : Finite.Expression (Fin 5) := Normalization.normalDomain (.var 0) (.var 1) (.var 2) (.var 3)
abbrev sourceForward : Finite.Expression (Fin 5) := Normalization.forwardMap (.var 0) (.var 1) (.var 2) (.var 3)
abbrev sourceReverse : Finite.Expression (Fin 5) := Normalization.reverseMap (.var 0) (.var 1) (.var 2) (.var 3)

/-- Both source substitutions are admitted in the actual model for arbitrary original data. -/
theorem forward_sound :
    (substitution (extend (.var 0) (.var 1)) (extend (.var 0) sourceDomain) sourceForward).Eval
      sourceModel.toAlgebra (environment A n e d) :=
  (Normalization.forwardMapSub (hypothesis 0) (hypothesis 1) (hypothesis 2)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)

theorem reverse_sound :
    (substitution (extend (.var 0) sourceDomain) (extend (.var 0) (.var 1)) sourceReverse).Eval
      sourceModel.toAlgebra (environment A n e d) :=
  (Normalization.reverseMapSub (hypothesis 0) (hypothesis 1) (hypothesis 2) (hypothesis 3)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)

/-- The semantic retraction is the interpretation of the source judgmental equation. -/
theorem reverse_forward_sound :
    (Atom.eq (comp sourceReverse sourceForward) (identitySub (extend (.var 0) (.var 1)))).Eval
      sourceModel.toAlgebra (environment A n e d) :=
  (Normalization.reverseForward (hypothesis 0) (hypothesis 1) (hypothesis 2) (hypothesis 3)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)

/-- The fiber family over a varying finite index, before propositional truncation. -/
def graph : SplitSheaf.Ty (SplitSheaf.extension (SmoothOpenSite.finiteType n)) :=
  SheafFiniteFiber.fiber (SplitSheaf.tySub A (SplitSheaf.p (SmoothOpenSite.finiteType n)))
    (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p (SmoothOpenSite.finiteType n)))
    (SplitSheaf.tmSub e (SplitSheaf.lift A (SplitSheaf.p (SmoothOpenSite.finiteType n))))
    (SplitSheaf.q (SmoothOpenSite.finiteType n))

def predicate : SplitSheaf.Tm (SplitSheaf.predicateCodes (SmoothOpenSite.finiteType n)) :=
  SplitSheaf.collectType (SmoothOpenSite.finiteType n) (graph A n e)

def body : SplitSheaf.Ty (SplitSheaf.extension (SmoothOpenSite.finiteType n)) :=
  SplitSheaf.holdsType (SmoothOpenSite.finiteType n) (predicate A n e)

def domain : SplitSheaf.Ty Γ := SplitSheaf.sigma (SmoothOpenSite.finiteType n) (body A n e)

private theorem pair_generic_lift {Δ : Context} (σ : Δ ⟶ Γ) :
    SplitSheaf.pair A (SplitSheaf.p (SplitSheaf.tySub A σ) ≫ σ) (SplitSheaf.q (SplitSheaf.tySub A σ)) =
      SplitSheaf.lift A σ := rfl

private theorem natural_read_sub {Δ : Context} (σ : Δ ⟶ Γ) :
    SplitSheaf.constantRead (SplitSheaf.tmSub n σ) = σ ≫ SplitSheaf.constantRead n := rfl

/-- Source collection uses the actual embedding fibers at the generic finite index. -/
theorem graph_eval :
    (Normalization.indexedFiber (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra
      (environment A n e d) = .family (SplitSheaf.extension (SmoothOpenSite.finiteType n)) (graph A n e) := by
  simp only [Normalization.indexedFiber, Normalization.indexContext, Normalization.indexedDomain,
    Normalization.indexedBound, Normalization.indexedMap, Normalization.indexProjection,
    Finite.Fiber.lift, graph, SheafFiniteFiber.fiber]
  normalize_fiber_source
  have htype :
      SplitSheaf.tySub (SmoothOpenSite.finiteType n)
        (SplitSheaf.lift A (SplitSheaf.p (SmoothOpenSite.finiteType n)) ≫ SplitSheaf.p A) =
      SplitSheaf.tySub (SmoothOpenSite.finiteType (SplitSheaf.tmSub n (SplitSheaf.p (SmoothOpenSite.finiteType n))))
        (SplitSheaf.p (SplitSheaf.tySub A (SplitSheaf.p (SmoothOpenSite.finiteType n)))) := rfl
  simp only [SmoothOpenSite.finiteType, SplitSheaf.tySub_comp, Category.assoc] at htype
  simp only [Sigma.inputs, SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability]
  simp (disch := rfl) [Value.familyAt, Value.termAt, pure, pair_generic_lift]
  rw [ite_eq_left htype]
  simp [natural_read_sub]



private theorem finite_eval :
    (Finite.Syntax.fiber (.var 2)).eval sourceModel.toAlgebra (environment A n e d) =
      .family Γ (SmoothOpenSite.finiteType n) := by
  normalize_fiber_source

theorem predicate_eval :
    (Normalization.normalCode (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra
      (environment A n e d) = .term Γ (SplitSheaf.predicateCodes (SmoothOpenSite.finiteType n)) ⟨predicate A n e⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inr .collect)))))
    ![(Finite.Syntax.fiber (.var 2)).eval sourceModel.toAlgebra (environment A n e d),
      (Normalization.indexedFiber (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [finite_eval A n e d, graph_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, PredicateCode.operation,
    Sigma.inputs, Value.familyAt, SplitSheaf.predicateCodeStable, SplitSheaf.predicateCodeCapability, predicate,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]


include d in
/-- Propositionhood of the interpreted graph comes from the source fiber proof. -/
theorem graph_isProposition : SplitSheaf.IsProposition (graph A n e) := by
  let htype := Normalization.indexedFiberType (hypothesis 0) (hypothesis 1) (hypothesis 2)
  let hwitness := Normalization.indexedFiberWitness (hypothesis 0) (hypothesis 1) (hypothesis 2) (hypothesis 3)
  have h := (Finite.Fiber.recognize htype hwitness.2).sound sourceModel (environment A n e d)
    (premises_valid A n e d)
  rcases h with ⟨Δ,F,hΔ,hF,hprop⟩
  have heq := hF.symm.trans (graph_eval A n e d)
  cases heq
  exact hprop


theorem body_eval :
    (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra
      (environment A n e d) = .family (SplitSheaf.extension (SmoothOpenSite.finiteType n)) (body A n e) := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inr .holds)))))
    ![(Finite.Syntax.fiber (.var 2)).eval sourceModel.toAlgebra (environment A n e d),
      (Normalization.normalCode (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [finite_eval A n e d, predicate_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, PredicateCode.operation,
    Value.termAt, SplitSheaf.predicateCodeStable, SplitSheaf.predicateCodeCapability, body,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem domain_eval : sourceDomain.eval sourceModel.toAlgebra (environment A n e d) = .family Γ (domain A n e) := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .sigma))))))))
    ![(Finite.Syntax.fiber (.var 2)).eval sourceModel.toAlgebra (environment A n e d),
      (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [finite_eval A n e d, body_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Sigma.operation, Sigma.inputs,
    Value.familyAt, SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability, domain,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]


private theorem original_context_eval :
    (Finite.Fiber.extend (.var 0) (.var 1)).eval sourceModel.toAlgebra (environment A n e d) =
      .context (SplitSheaf.extension A) := by
  normalize_fiber_source

private theorem domain_context_eval :
    (Finite.Fiber.extend (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d) =
      .context (SplitSheaf.extension (domain A n e)) := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .extend)))))))))
    ![.context Γ, sourceDomain.eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [domain_eval A n e d]
  normalize_fiber_source

private theorem forward_exists : ∃ f : SplitSheaf.extension A ⟶ SplitSheaf.extension (domain A n e),
    sourceForward.eval sourceModel.toAlgebra (environment A n e d) =
      .substitution (SplitSheaf.extension A) (SplitSheaf.extension (domain A n e)) ⟨f⟩ := by
  rcases forward_sound A n e d with ⟨Δ,Θ,f,hΔ,hΘ,hf⟩
  have hΔ' := (original_context_eval A n e d).symm.trans hΔ
  have hΘ' := (domain_context_eval A n e d).symm.trans hΘ
  cases hΔ'
  cases hΘ'
  exact ⟨f.down,hf⟩

private theorem reverse_exists : ∃ f : SplitSheaf.extension (domain A n e) ⟶ SplitSheaf.extension A,
    sourceReverse.eval sourceModel.toAlgebra (environment A n e d) =
      .substitution (SplitSheaf.extension (domain A n e)) (SplitSheaf.extension A) ⟨f⟩ := by
  rcases reverse_sound A n e d with ⟨Δ,Θ,f,hΔ,hΘ,hf⟩
  have hΔ' := (domain_context_eval A n e d).symm.trans hΔ
  have hΘ' := (original_context_eval A n e d).symm.trans hΘ
  cases hΔ'
  cases hΘ'
  exact ⟨f.down,hf⟩

/-- The map selected by evaluating the source forward substitution. -/
def forward : SplitSheaf.extension A ⟶ SplitSheaf.extension (domain A n e) :=
  Classical.choose (forward_exists A n e d)

/-- The map selected by evaluating the source recovery substitution. -/
def reverse : SplitSheaf.extension (domain A n e) ⟶ SplitSheaf.extension A :=
  Classical.choose (reverse_exists A n e d)

theorem forward_eval : sourceForward.eval sourceModel.toAlgebra (environment A n e d) =
    .substitution (SplitSheaf.extension A) (SplitSheaf.extension (domain A n e)) ⟨forward A n e d⟩ :=
  Classical.choose_spec (forward_exists A n e d)

theorem reverse_eval : sourceReverse.eval sourceModel.toAlgebra (environment A n e d) =
    .substitution (SplitSheaf.extension (domain A n e)) (SplitSheaf.extension A) ⟨reverse A n e d⟩ :=
  Classical.choose_spec (reverse_exists A n e d)


/-- The interpreted maps satisfy the retraction law proved by the source calculus. -/
theorem forward_reverse : forward A n e d ≫ reverse A n e d = 𝟙 (SplitSheaf.extension A) := by
  have h := reverse_forward_sound A n e d
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
    ![sourceReverse.eval sourceModel.toAlgebra (environment A n e d),
      sourceForward.eval sourceModel.toAlgebra (environment A n e d)] =
    sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .id)))))))))
      ![(Finite.Fiber.extend (.var 0) (.var 1)).eval sourceModel.toAlgebra (environment A n e d)] at h
  rw [reverse_eval A n e d, forward_eval A n e d, original_context_eval A n e d] at h
  simpa [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, Value.substitutionAt,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel] using h


private theorem original_projection_eval :
    (Finite.Fiber.weaken (.var 0) (.var 1)).eval sourceModel.toAlgebra (environment A n e d) =
      .substitution (SplitSheaf.extension A) Γ ⟨SplitSheaf.p A⟩ := by
  normalize_fiber_source

private theorem domain_projection_eval :
    (Finite.Fiber.weaken (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d) =
      .substitution (SplitSheaf.extension (domain A n e)) Γ ⟨SplitSheaf.p (domain A n e)⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))))
    ![.context Γ, sourceDomain.eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [domain_eval A n e d]
  normalize_fiber_source

/-- The interpreted forward map remains over the original parameter sheaf. -/
theorem forward_projection : forward A n e d ≫ SplitSheaf.p (domain A n e) = SplitSheaf.p A := by
  have h := (Normalization.forwardMapOver (hypothesis 0) (hypothesis 1) (hypothesis 2)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
    ![(Finite.Fiber.weaken (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d),
      sourceForward.eval sourceModel.toAlgebra (environment A n e d)] =
    (Finite.Fiber.weaken (.var 0) (.var 1)).eval sourceModel.toAlgebra (environment A n e d) at h
  rw [forward_eval A n e d, original_projection_eval A n e d, domain_projection_eval A n e d] at h
  simpa [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, Value.substitutionAt,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel] using h

/-- The interpreted reverse map remains over the original parameter sheaf. -/
theorem reverse_projection : reverse A n e d ≫ SplitSheaf.p A = SplitSheaf.p (domain A n e) := by
  have h := (Normalization.reverseMapOver (hypothesis 0) (hypothesis 1) (hypothesis 2) (hypothesis 3)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
    ![(Finite.Fiber.weaken (.var 0) (.var 1)).eval sourceModel.toAlgebra (environment A n e d),
      sourceReverse.eval sourceModel.toAlgebra (environment A n e d)] =
    (Finite.Fiber.weaken (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d) at h
  rw [reverse_eval A n e d, domain_projection_eval A n e d, original_projection_eval A n e d] at h
  simpa [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, Value.substitutionAt,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel] using h


/-- Transport an original cover through the source-derived recovery map. -/
def normalizedCover {X : Context} (q : SplitSheaf.extension A ⟶ X) :
    SplitSheaf.extension (domain A n e) ⟶ X := reverse A n e d ≫ q

theorem normalizedCover_localImage {X : Context} (q : SplitSheaf.extension A ⟶ X) :
    SheafImage.localImage ⊤ (normalizedCover A n e d q) = SheafImage.localImage ⊤ q := by
  unfold SheafImage.localImage
  congr 1
  ext U x
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨(reverse A n e d).hom.app U a, trivial, rfl⟩
  · rintro ⟨a, _, rfl⟩
    refine ⟨(forward A n e d).hom.app U a, trivial, ?_⟩
    have h := congrArg (fun f => f.hom.app U a) (forward_reverse A n e d)
    change q.hom.app U ((reverse A n e d).hom.app U ((forward A n e d).hom.app U a)) = q.hom.app U a
    exact congrArg (q.hom.app U) h

/-- Covering by local witnesses is preserved, without selecting global witnesses. -/
theorem normalizedCover_surjective {X : Context} (q : SplitSheaf.extension A ⟶ X)
    (hq : SheafImage.localImage ⊤ q = ⊤) :
    SheafImage.localImage ⊤ (normalizedCover A n e d q) = ⊤ :=
  (normalizedCover_localImage A n e d q).trans hq

theorem normalizedCover_recovery {X : Context} (q : SplitSheaf.extension A ⟶ X) :
    forward A n e d ≫ normalizedCover A n e d q = q := by
  rw [normalizedCover, ← Category.assoc, forward_reverse, Category.id_comp]


def sourceHomotopy := Normalization.forwardReversePath (hypothesis 0) (hypothesis 1) (hypothesis 2) (hypothesis 3)
abbrev sourceHomotopyType : Finite.Expression (Fin 5) :=
  identity (subTy sourceDomain (weaken (.var 0) sourceDomain))
    (subTm (generic (.var 0) sourceDomain) (comp sourceForward sourceReverse)) (generic (.var 0) sourceDomain)

/-- The constructed source identity term is admitted in the actual smooth sheaf model. -/
theorem homotopy_sound : (term (extend (.var 0) sourceDomain) sourceHomotopyType sourceHomotopy.1).Eval
    sourceModel.toAlgebra (environment A n e d) :=
  sourceHomotopy.2.sound sourceModel (environment A n e d) (premises_valid A n e d)

private theorem roundTrip_projection : (reverse A n e d ≫ forward A n e d) ≫ SplitSheaf.p (domain A n e) =
    SplitSheaf.p (domain A n e) := by
  rw [Category.assoc, forward_projection, reverse_projection]

private theorem roundTrip_type :
    SplitSheaf.tySub (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e)))
      (reverse A n e d ≫ forward A n e d) = SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e)) := by
  rw [SplitSheaf.tySub_comp, roundTrip_projection]

private def roundTripValue : SplitSheaf.Tm (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e))) :=
  roundTrip_type A n e d ▸ SplitSheaf.tmSub (SplitSheaf.q (domain A n e)) (reverse A n e d ≫ forward A n e d)


private theorem generic_eval : (generic (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d) =
    .term (SplitSheaf.extension (domain A n e)) (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e)))
      ⟨SplitSheaf.q (domain A n e)⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .generic)))))))))
    ![.context Γ, sourceDomain.eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [domain_eval A n e d]
  normalize_fiber_source

private theorem roundTrip_eval : (comp sourceForward sourceReverse).eval sourceModel.toAlgebra (environment A n e d) =
    .substitution (SplitSheaf.extension (domain A n e)) (SplitSheaf.extension (domain A n e))
      ⟨reverse A n e d ≫ forward A n e d⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
    ![sourceForward.eval sourceModel.toAlgebra (environment A n e d),
      sourceReverse.eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [forward_eval A n e d, reverse_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

private theorem carrier_eval : (subTy sourceDomain (weaken (.var 0) sourceDomain)).eval sourceModel.toAlgebra
    (environment A n e d) = .family (SplitSheaf.extension (domain A n e))
      (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e))) := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))))))
    ![sourceDomain.eval sourceModel.toAlgebra (environment A n e d),
      (weaken (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [domain_eval A n e d, domain_projection_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

private theorem roundTripValue_eval :
    (subTm (generic (.var 0) sourceDomain) (comp sourceForward sourceReverse)).eval sourceModel.toAlgebra
      (environment A n e d) = .term (SplitSheaf.extension (domain A n e))
        (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e))) ⟨roundTripValue A n e d⟩ := by
  have raw : (subTm (generic (.var 0) sourceDomain) (comp sourceForward sourceReverse)).eval sourceModel.toAlgebra
      (environment A n e d) = .term (SplitSheaf.extension (domain A n e))
        (SplitSheaf.tySub (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e))) (reverse A n e d ≫ forward A n e d))
        ⟨SplitSheaf.tmSub (SplitSheaf.q (domain A n e)) (reverse A n e d ≫ forward A n e d)⟩ := by
    change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTm)))))))))
      ![(generic (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d),
        (comp sourceForward sourceReverse).eval sourceModel.toAlgebra (environment A n e d)] = _
    rw [generic_eval A n e d, roundTrip_eval A n e d]
    simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]
  exact raw.trans (Value.term_eq (roundTrip_type A n e d)
    (SplitSheaf.ulift_transport_heq (roundTrip_type A n e d) _).symm)

private theorem homotopy_type_eval : sourceHomotopyType.eval sourceModel.toAlgebra (environment A n e d) =
    .family (SplitSheaf.extension (domain A n e))
      (SplitSheaf.identityType (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e)))
        (roundTripValue A n e d) (SplitSheaf.q (domain A n e))) := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .identity)))))))))
    ![(subTy sourceDomain (weaken (.var 0) sourceDomain)).eval sourceModel.toAlgebra (environment A n e d),
      (subTm (generic (.var 0) sourceDomain) (comp sourceForward sourceReverse)).eval sourceModel.toAlgebra (environment A n e d),
      (generic (.var 0) sourceDomain).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [carrier_eval A n e d, roundTripValue_eval A n e d, generic_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra, Contextual.operation,

    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel, Value.termAt]


private theorem homotopy_exists :
    Nonempty (SplitSheaf.Tm (SplitSheaf.identityType
      (SplitSheaf.tySub (domain A n e) (SplitSheaf.p (domain A n e)))
      (roundTripValue A n e d) (SplitSheaf.q (domain A n e)))) := by
  obtain ⟨Γ', B, t, hΓ, hB, _⟩ := homotopy_sound A n e d
  have hΓ' := (domain_context_eval A n e d).symm.trans hΓ
  cases Value.context.inj hΓ'
  have hb := congrArg (Value.familyAt (M := SmoothOpenSite.finiteModel.toStructuralModel)
    (SplitSheaf.extension (domain A n e))) ((homotopy_type_eval A n e d).symm.trans hB)
  simp only [Value.familyAt_family, Option.some.injEq] at hb
  cases hb
  exact ⟨t.down⟩

private theorem roundTripValue_eq : roundTripValue A n e d = SplitSheaf.q (domain A n e) := by
  obtain ⟨h⟩ := homotopy_exists A n e d
  apply SplitPresheaf.Tm.ext
  funext x
  exact (h.val x).down.down

private theorem pair_transport {Δ : Context} (B : SplitSheaf.Ty Γ)
    {σ τ : Δ ⟶ Γ} (h : σ = τ) (t : SplitSheaf.Tm (SplitSheaf.tySub B σ)) :
    SplitSheaf.pair B τ (congrArg (SplitSheaf.tySub B) h ▸ t) = SplitSheaf.pair B σ t := by
  cases h
  rfl

/-- The source identity term supplies the other inverse in the sheaf interpretation. -/
theorem reverse_forward : reverse A n e d ≫ forward A n e d = 𝟙 (SplitSheaf.extension (domain A n e)) := by
  have h := pair_transport (domain A n e) (roundTrip_projection A n e d)
    (SplitSheaf.tmSub (SplitSheaf.q (domain A n e)) (reverse A n e d ≫ forward A n e d))
  change SplitSheaf.pair (domain A n e) (SplitSheaf.p (domain A n e)) (roundTripValue A n e d) = _ at h
  rw [roundTripValue_eq] at h
  exact h.symm

/-- Normalization of the original domain by the interpreted source maps. -/
def normalizationIso : SplitSheaf.extension A ≅ SplitSheaf.extension (domain A n e) where
  hom := forward A n e d
  inv := reverse A n e d
  hom_inv_id := forward_reverse A n e d
  inv_hom_id := reverse_forward A n e d


include d in
/-- Normalization preserves inhabited fibers, including at empty-covered stages. -/
theorem domain_inhabited (x : Γ.obj.Elements) :
    Nonempty ((domain A n e).family.obj x) ↔ Nonempty (A.family.obj x) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨(SplitSheaf.readTerm A (reverse A n e d) (reverse_projection A n e d)).val
      ((SplitSheaf.extension (domain A n e)).obj.elementsMk x.obj ⟨x.val, a⟩)⟩
  · rintro ⟨a⟩
    exact ⟨(SplitSheaf.readTerm (domain A n e) (forward A n e d) (forward_projection A n e d)).val
      ((SplitSheaf.extension A).obj.elementsMk x.obj ⟨x.val, a⟩)⟩

/-- Arbitrary closed membership predicates instantiate the source normalizer. -/
def subfamilyIso (P : Subfunctor (SplitSheaf.extension (SmoothOpenSite.finiteType n)).obj)
    (hP : SheafPredicate.Closed P) :=
  normalizationIso (SheafFiniteFiber.subfamily (SmoothOpenSite.finiteType n) P hP) n
    (SheafFiniteFiber.inclusion (SmoothOpenSite.finiteType n) P hP)
    (SheafFiniteFiber.injectivitySection _ _ _ (SheafFiniteFiber.inclusion_injective _ P hP))

/-- The singleton case retains an arbitrary proposition rather than deciding membership. -/
def singletonIso (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :=
  subfamilyIso (SmoothOpenSite.numeral (Γ := Γ) 1)
    (SheafFiniteFiber.singletonPredicate P) (SheafFiniteFiber.singletonPredicate_closed P hP)

/-- Empty membership is normalized by the same source construction. -/
def emptyIso := subfamilyIso n (SheafPredicate.bottom _) SheafPredicate.bottom_closed

theorem singleton_domain_inhabited (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (x : Γ.obj.Elements) :
    Nonempty ((domain
      (SheafFiniteFiber.subfamily (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))
        (SheafFiniteFiber.singletonPredicate P) (SheafFiniteFiber.singletonPredicate_closed P hP))
      (SmoothOpenSite.numeral (Γ := Γ) 1)
      (SheafFiniteFiber.inclusion _ (SheafFiniteFiber.singletonPredicate P)
        (SheafFiniteFiber.singletonPredicate_closed P hP))).family.obj x) ↔ P.obj x.obj x.val := by
  rw [domain_inhabited _ _ _ (SheafFiniteFiber.injectivitySection _ _ _
    (SheafFiniteFiber.inclusion_injective _ _ _))]
  constructor
  · rintro ⟨⟨_, h⟩⟩
    exact h.down.down
  · intro h
    exact ⟨⟨(SmoothOpenSite.finiteOnePoint Γ).val x, ⟨⟨h⟩⟩⟩⟩

/-- Empty membership can yield normalized sections only over empty-covered stages. -/
theorem empty_domain_section (x : Γ.obj.Elements)
    (h : Nonempty ((domain
      (SheafFiniteFiber.subfamily (SmoothOpenSite.finiteType n)
        (SheafPredicate.bottom _) SheafPredicate.bottom_closed) n
      (SheafFiniteFiber.inclusion _ (SheafPredicate.bottom _) SheafPredicate.bottom_closed)).family.obj x)) :
    (⊥ : Sieve x.obj.unop) ∈ SmoothOpenSite.topology x.obj.unop := by
  obtain ⟨⟨_, h⟩⟩ := (domain_inhabited _ _ _ (SheafFiniteFiber.injectivitySection _ _ _
    (SheafFiniteFiber.inclusion_injective _ _ _)) x).mp h
  exact (SheafPredicate.mem_bottom _).mp h.down.down


/-- The empty singleton subobject has sections exactly at empty-covered stages. -/
theorem empty_singleton_domain_inhabited (x : Γ.obj.Elements) :
    Nonempty ((domain
      (SheafFiniteFiber.subfamily (SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := Γ) 1))
        (SheafPredicate.bottom _) SheafPredicate.bottom_closed)
      (SmoothOpenSite.numeral (Γ := Γ) 1)
      (SheafFiniteFiber.inclusion _ (SheafPredicate.bottom _) SheafPredicate.bottom_closed)).family.obj x) ↔
    (⊥ : Sieve x.obj.unop) ∈ SmoothOpenSite.topology x.obj.unop := by
  rw [domain_inhabited _ _ _ (SheafFiniteFiber.injectivitySection _ _ _
    (SheafFiniteFiber.inclusion_injective _ _ _))]
  constructor
  · rintro ⟨⟨_, h⟩⟩
    exact (SheafPredicate.mem_bottom _).mp h.down.down
  · intro h
    exact ⟨⟨(SmoothOpenSite.finiteOnePoint Γ).val x, ⟨⟨(SheafPredicate.mem_bottom _).mpr h⟩⟩⟩⟩

/-- The finite-index inclusion of the decoded predicate subtype. -/
def indexMap : SplitSheaf.extension (domain A n e) ⟶ SplitSheaf.extension (SmoothOpenSite.finiteType n) :=
  (SplitSheaf.sigmaIso (SmoothOpenSite.finiteType n) (body A n e)).hom ≫ SplitSheaf.p (body A n e)

private theorem unpack_eval :
    (unpack (Finite.Syntax.fiber (.var 2)) (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3))).eval
      sourceModel.toAlgebra (environment A n e d) =
    .substitution (SplitSheaf.extension (domain A n e)) (SplitSheaf.extension (body A n e))
      ⟨(SplitSheaf.sigmaIso (SmoothOpenSite.finiteType n) (body A n e)).hom⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .unpack))))))))
    ![(Finite.Syntax.fiber (.var 2)).eval sourceModel.toAlgebra (environment A n e d),
      (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [finite_eval A n e d, body_eval A n e d]
  simp [sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Sigma.operation, Sigma.inputs,
    Value.familyAt, SplitSheaf.sigmaStable, SplitSheaf.sigmaCapability, domain,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

private theorem body_projection_eval :
    (weaken (Normalization.indexContext (.var 0) (.var 2))
      (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3))).eval sourceModel.toAlgebra (environment A n e d) =
    .substitution (SplitSheaf.extension (body A n e)) (SplitSheaf.extension (SmoothOpenSite.finiteType n))
      ⟨SplitSheaf.p (body A n e)⟩ := by
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))))
    ![(Normalization.indexContext (.var 0) (.var 2)).eval sourceModel.toAlgebra (environment A n e d),
      (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3)).eval sourceModel.toAlgebra (environment A n e d)] = _
  rw [body_eval A n e d]
  normalize_fiber_source

/-- The source forward map retains the original finite label. -/
theorem forward_index : forward A n e d ≫ indexMap A n e =
    SplitSheaf.pair (SmoothOpenSite.finiteType n) (SplitSheaf.p A) e := by
  have h := (Normalization.forwardIndexSub (hypothesis 0) (hypothesis 1) (hypothesis 2)).sound
    sourceModel (environment A n e d) (premises_valid A n e d)
  change sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
    ![(weaken (Normalization.indexContext (.var 0) (.var 2))
        (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3))).eval sourceModel.toAlgebra (environment A n e d),
      sourceModel.operation (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))))))
        ![(unpack (Finite.Syntax.fiber (.var 2)) (Normalization.normalBody (.var 0) (.var 1) (.var 2) (.var 3))).eval
            sourceModel.toAlgebra (environment A n e d), sourceForward.eval sourceModel.toAlgebra (environment A n e d)]] =
    (graphBase (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3)).eval sourceModel.toAlgebra (environment A n e d) at h
  rw [unpack_eval A n e d, forward_eval A n e d] at h
  rw [body_projection_eval A n e d] at h
  simp [graphBase, Finite.Fiber.pair, Finite.Syntax.fiber, Finite.Fiber.weaken,
    sourceModel, SheafFiniteFiber.sourceModel, Finite.Reindexing.model, Finite.algebra, LocalLogic.algebra,
    IndexedBase.algebra, IndexedBase.operation, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
    SquareKit.Internal.DependentJudgments.Pi.algebra, Sigma.algebra, Contextual.algebra,
    SquareKit.Internal.DependentJudgments.operation, environment, Value.substitutionAt,
    SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel, Value.familyAt,
    Value.termAt] at h
  simpa [indexMap, Category.assoc] using h

variable {Δ : Context}

theorem graph_sub (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (graph A n e) (SplitSheaf.lift (SmoothOpenSite.finiteType n) σ) =
      graph (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := rfl

theorem predicate_sub (σ : Δ ⟶ Γ) :
    SheafPredicateCode.substitute (SmoothOpenSite.finiteType n) (predicate A n e) σ =
      predicate (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  exact SplitSheaf.collectType_sub _ _ _

theorem body_sub (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (body A n e) (SplitSheaf.lift (SmoothOpenSite.finiteType n) σ) =
      body (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  unfold body
  rw [SplitSheaf.holdsType_sub, predicate_sub]
  rfl

theorem domain_sub (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (domain A n e) σ =
      domain (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  unfold domain
  rw [SplitSheaf.sigma_sub, body_sub]
  rfl

def domainMap (σ : Δ ⟶ Γ) :
    SplitSheaf.extension (domain (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
      (SplitSheaf.tmSub e (SplitSheaf.lift A σ))) ⟶ SplitSheaf.extension (domain A n e) :=
  eqToHom (congrArg SplitSheaf.extension (domain_sub A n e σ).symm) ≫ SplitSheaf.lift (domain A n e) σ

private theorem sigmaIndex_sub (C : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension C))
    (σ : Δ ⟶ Γ) (B' : SplitSheaf.Ty (SplitSheaf.extension (SplitSheaf.tySub C σ)))
    (h : SplitSheaf.tySub B (SplitSheaf.lift C σ) = B') :
    eqToHom (congrArg SplitSheaf.extension (congrArg (SplitSheaf.sigma (SplitSheaf.tySub C σ)) h).symm) ≫
      SplitSheaf.lift (SplitSheaf.sigma C B) σ ≫ (SplitSheaf.sigmaIso C B).hom ≫ SplitSheaf.p B =
        (SplitSheaf.sigmaIso (SplitSheaf.tySub C σ) B').hom ≫ SplitSheaf.p B' ≫ SplitSheaf.lift C σ := by
  cases h
  rfl

theorem indexMap_sub (σ : Δ ⟶ Γ) :
    domainMap A n e σ ≫ indexMap A n e =
      indexMap (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
        (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) ≫ SplitSheaf.lift (SmoothOpenSite.finiteType n) σ := by
  simpa only [domainMap, indexMap, domain, SmoothOpenSite.finiteType_sub, Category.assoc] using
    sigmaIndex_sub (SmoothOpenSite.finiteType n) (body A n e) σ _ (body_sub A n e σ)

theorem indexMap_ext {X : Context} (f g : X ⟶ SplitSheaf.extension (domain A n e))
    (h : f ≫ indexMap A n e = g ≫ indexMap A n e) : f = g := by
  apply (cancel_mono (SplitSheaf.sigmaIso (SmoothOpenSite.finiteType n) (body A n e)).hom).mp
  ext U x
  apply SplitSheaf.proposition_projection (body A n e)
    (SplitSheaf.holdsType_proposition _ _) U
  exact congrArg (fun k => k.hom.app U x) h


/-- Actual parameter substitution commutes with the source-evaluated forward map. -/
theorem forward_sub (σ : Δ ⟶ Γ)
    (dσ : SplitSheaf.Tm (injectivityBody (SplitSheaf.tySub A σ)
      (SmoothOpenSite.finiteType (SplitSheaf.tmSub n σ)) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)))) :
    forward (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
      (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) dσ ≫ domainMap A n e σ =
      SplitSheaf.lift A σ ≫ forward A n e d := by
  apply indexMap_ext A n e
  rw [Category.assoc, indexMap_sub, ← Category.assoc, forward_index, Category.assoc, forward_index]
  rfl

/-- Recovery commutes with every parameter map, without an injectivity condition on it. -/
theorem reverse_sub (σ : Δ ⟶ Γ)
    (dσ : SplitSheaf.Tm (injectivityBody (SplitSheaf.tySub A σ)
      (SmoothOpenSite.finiteType (SplitSheaf.tmSub n σ)) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)))) :
    reverse (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ)
      (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) dσ ≫ SplitSheaf.lift A σ =
      domainMap A n e σ ≫ reverse A n e d := by
  apply (cancel_mono (normalizationIso A n e d).hom).mp
  change (_ ≫ _) ≫ forward A n e d = (_ ≫ _) ≫ forward A n e d
  rw [Category.assoc, ← forward_sub A n e d σ dσ]
  rw [← Category.assoc, reverse_forward, Category.id_comp, Category.assoc, reverse_forward, Category.comp_id]


namespace NoninjectiveBaseChange
open Opposite

abbrev controlBase := SmoothOpenSite.finiteOrdinal 1
abbrev controlSource := SmoothOpenSite.finiteFamily 2 controlBase
abbrev controlMap : controlSource ⟶ controlBase := SmoothOpenSite.finiteFamilyProjection 2 controlBase

theorem controlMap_noninjective :
    ¬ Function.Injective (controlMap.hom.app (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))) := by
  intro hi
  let U := op (op (SmoothPresentationSite.free 0))
  let zero := (SmoothOpenSite.finiteLabel 2).app U (0 : Fin 2)
  let one := (SmoothOpenSite.finiteLabel 2).app U (1 : Fin 2)
  let γ := (SmoothOpenSite.finiteLabel 1).app U (0 : Fin 1)
  have h : (zero, γ) = (one, γ) := hi (show controlMap.hom.app U (zero, γ) =
    controlMap.hom.app U (one, γ) from rfl)
  have hlabels := SmoothOpenSite.finiteLabel_real_injective 2 (congrArg Prod.fst h)
  exact (by decide : (0 : Fin 2) ≠ 1) hlabels


abbrev bound := SmoothOpenSite.numeral (Γ := controlBase) 1
abbrev original := SmoothOpenSite.finiteType bound
abbrev pulled := SplitSheaf.tySub original controlMap

def originalWitness := SheafFiniteFiber.injectivitySection original original (SplitSheaf.q original)
  (fun _ _ _ _ h => h)

def pulledWitness := SheafFiniteFiber.injectivitySection pulled
  (SmoothOpenSite.finiteType (SplitSheaf.tmSub bound controlMap))
  (SplitSheaf.tmSub (SplitSheaf.q original) (SplitSheaf.lift original controlMap))
  (fun _ _ _ _ h => h)

/-- Both actual source-evaluated maps commute with a map which forgets a binary coordinate. -/
theorem maps_commute :
    forward pulled (SplitSheaf.tmSub bound controlMap)
      (SplitSheaf.tmSub (SplitSheaf.q original) (SplitSheaf.lift original controlMap)) pulledWitness ≫
      domainMap original bound (SplitSheaf.q original) controlMap =
        SplitSheaf.lift original controlMap ≫ forward original bound (SplitSheaf.q original) originalWitness ∧
    reverse pulled (SplitSheaf.tmSub bound controlMap)
      (SplitSheaf.tmSub (SplitSheaf.q original) (SplitSheaf.lift original controlMap)) pulledWitness ≫
      SplitSheaf.lift original controlMap =
        domainMap original bound (SplitSheaf.q original) controlMap ≫
          reverse original bound (SplitSheaf.q original) originalWitness :=
  ⟨forward_sub _ _ _ _ _ _, reverse_sub _ _ _ _ _ _⟩

end NoninjectiveBaseChange


namespace ChangingLabels

abbrev parameter := SmoothOpenSite.finiteOrdinal 2
abbrev bound := SmoothOpenSite.numeral (Γ := parameter) 2
abbrev finite := SmoothOpenSite.finiteType bound

def injectivity : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody finite finite (SplitSheaf.q finite)) :=
  SheafFiniteFiber.injectivitySection _ _ _ (fun _ _ _ _ h => h)

/-- The two-component parameter supplies its own varying finite label. -/
def originalSection : parameter ⟶ SplitSheaf.extension finite :=
  SheafRelation.lift (𝟙 parameter) (𝟙 parameter) ≫ (SmoothOpenSite.finiteNumeralIso 2 parameter).inv

def normalizedSection := originalSection ≫ forward finite bound (SplitSheaf.q finite) injectivity

/-- Reading the normalized label recovers the whole parameter, not one fixed label. -/
theorem label_recovered : normalizedSection ≫ indexMap finite bound (SplitSheaf.q finite) ≫
    (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _ = 𝟙 parameter := by
  rw [normalizedSection, Category.assoc, ← Category.assoc (forward _ _ _ _), forward_index]
  change originalSection ≫ (𝟙 _) ≫ (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ _ = _
  simp only [Category.id_comp, originalSection, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem labels_differ :
    (normalizedSection ≫ indexMap finite bound (SplitSheaf.q finite) ≫
      (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _).hom.app
        (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))
        ((SmoothOpenSite.finiteLabel 2).app _ (0 : Fin 2)) ≠
    (normalizedSection ≫ indexMap finite bound (SplitSheaf.q finite) ≫
      (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _).hom.app
        (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))
        ((SmoothOpenSite.finiteLabel 2).app _ (1 : Fin 2)) := by
  rw [label_recovered]
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (SmoothOpenSite.finiteLabel_real_injective 2 h)

end ChangingLabels

end Examples.SheafFiniteNormalization
