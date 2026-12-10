import SquareKit.Internal.DependentJudgments.Proposition.Pairwise
import SquareKit.Internal.DependentJudgments.SheafProposition
import SquareKit.Internal.DependentJudgments.Sigma.ReindexAuthoring
import SquareKit.Internal.DependentJudgments.Pi.Theory

/-! The derived Sigma path consumes an actual Pi-encoded proposition witness
in the admitted sheaf interpretation. -/
noncomputable section
namespace Examples.SheafPairwiseSource
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

private abbrev g : Proposition.Expression (Fin 7) := .var 0
private abbrev a : Proposition.Expression (Fin 7) := .var 1
private abbrev b : Proposition.Expression (Fin 7) := .var 2
private abbrev z : Proposition.Expression (Fin 7) := .var 3
private abbrev w : Proposition.Expression (Fin 7) := .var 4
private abbrev p : Proposition.Expression (Fin 7) := .var 5
private abbrev f : Proposition.Expression (Fin 7) := .var 6

abbrev premises : Fin 6 → Proposition.Judgment (Fin 7) :=
  ![Proposition.Syntax.family g a,
    Proposition.Syntax.family (Proposition.Syntax.extend g a) b,
    Proposition.Syntax.term g (Proposition.Syntax.sigma a b) z,
    Proposition.Syntax.term g (Proposition.Syntax.sigma a b) w,
    Proposition.Syntax.term g
      (Proposition.Syntax.identity a (Proposition.Syntax.sigmaFirst g a b z)
        (Proposition.Syntax.sigmaFirst g a b w)) p,
    Proposition.Syntax.term (Proposition.Syntax.extend g a)
      (Proposition.Syntax.isPropType (Proposition.Syntax.extend g a) b) f]

abbrev conclusion : Proposition.Judgment (Fin 7) :=
  Proposition.Syntax.term g (Proposition.Syntax.identity (Proposition.Syntax.sigma a b) z w)
    (Proposition.Pairwise.sourcePropFiberPath g a b z w p
      (Proposition.Pairwise.openWitness (Proposition.Syntax.extend g a) b f))

def sourceDerivation : Derivation Proposition.theory (List.ofFn premises) conclusion := by
  have hyp (i : Fin 6) : Derivation Proposition.theory (List.ofFn premises) (premises i) :=
    .hypothesis (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact Proposition.Pairwise.Tm.propFiberPathWitness (hyp 0) (hyp 1) (hyp 2) (hyp 3) (hyp 4) (hyp 5)

/-- Read the first coordinate of a Sigma section using the actual sheaf display. -/
def first {Γ : Sheaf J (Type (max u v))} (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A)) (s : SplitSheaf.Tm (SplitSheaf.sigma A B)) :
    SplitSheaf.Tm A :=
  SplitSheaf.tmSub (SplitSheaf.q A)
    (SplitSheaf.pair (SplitSheaf.sigma A B) (𝟙 Γ) s ≫
      (SplitSheaf.sigmaIso A B).hom ≫ SplitSheaf.p B)

def sourceModel (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base) :=
  Proposition.model (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
    (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
    (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)

def environment (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (s t : SplitSheaf.Tm (SplitSheaf.sigma A B))
    (h : SplitSheaf.Tm (SplitSheaf.identityType A (first A B s) (first A B t)))
    (q : SplitSheaf.Tm (SplitSheaf.propositionType B)) :
    Fin 7 → Value (SplitSheaf.structuralModel Base Fiber) :=
  ![.context Γ, .family Γ A, .family (SplitSheaf.extension A) B,
    .term Γ (SplitSheaf.sigma A B) ⟨s⟩, .term Γ (SplitSheaf.sigma A B) ⟨t⟩,
    .term Γ (SplitSheaf.identityType A (first A B s) (first A B t)) ⟨h⟩,
    .term (SplitSheaf.extension A) (SplitSheaf.propositionType B) ⟨q⟩]

private theorem first_eval (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (ρ : Fin 7 → Value (SplitSheaf.structuralModel Base Fiber))
    (s : SplitSheaf.Tm (SplitSheaf.sigma A B)) (k : Fin 7)
    (h0 : ρ 0 = .context Γ) (h1 : ρ 1 = .family Γ A)
    (h2 : ρ 2 = .family (SplitSheaf.extension A) B)
    (hk : ρ k = .term Γ (SplitSheaf.sigma A B) ⟨s⟩) :
    (Proposition.Syntax.sigmaFirst (.var 0) (.var 1) (.var 2) (.var k)).eval
      (sourceModel Base Fiber).toAlgebra ρ = .term Γ A ⟨first A B s⟩ := by
  simp [Proposition.Syntax.sigmaFirstSub,
    Proposition.Syntax.sigmaUnpackSub, Proposition.Syntax.sectionSub,
    Proposition.Syntax.comp, Proposition.Syntax.unpack, Proposition.Syntax.pairSub,
    Proposition.Syntax.identitySub, Proposition.Syntax.sigma,
    Proposition.Syntax.generic, Proposition.Syntax.extend, Proposition.Syntax.weaken,
    Term.eval, Term.app, FinitaryTerm.fold, sourceModel, Proposition.model, Proposition.algebra, PredicateCode.algebra,
    Truncation.algebra, Pi.algebra, Sigma.algebra, Contextual.algebra,
    Sigma.operation, Sigma.inputs, Internal.DependentJudgments.operation, h0, h1, h2, hk,
    SplitSheaf.model, SplitSheaf.structuralModel, SplitSheaf.sigmaCapability, first]
  rfl

/-- A chosen source pair-path is valid for arbitrary sheaf Sigma sections and
an actual section of the fiber's exact dependent-function proposition type. -/
theorem pair_path (Base : Sheaf J (Type (max u v))) (Fiber : SplitSheaf.Ty Base)
    (Γ : Sheaf J (Type (max u v))) (A : SplitSheaf.Ty Γ)
    (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (s t : SplitSheaf.Tm (SplitSheaf.sigma A B))
    (h : SplitSheaf.Tm (SplitSheaf.identityType A (first A B s) (first A B t)))
    (q : SplitSheaf.Tm (SplitSheaf.propositionType B)) :
    conclusion.Eval (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A B s t h q) := by
  apply sourceDerivation.sound (sourceModel Base Fiber)
  intro atom ha
  rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
  fin_cases i
  · exact ⟨Γ, A, rfl, rfl⟩
  · refine ⟨SplitSheaf.extension A, B, ?_, rfl⟩
    simp [g, a, b, Proposition.Syntax.extend, Term.eval, Term.app, environment, sourceModel,
      Proposition.model, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
      Pi.algebra, Sigma.algebra, Contextual.algebra, Internal.DependentJudgments.operation,
      SplitSheaf.model, SplitSheaf.structuralModel]
  · refine ⟨Γ, SplitSheaf.sigma A B, ULift.up s, rfl, ?_, rfl⟩
    simp [g, a, b, z, Proposition.Syntax.sigma, Term.eval, Term.app, environment, sourceModel,
      Proposition.model, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
      Pi.algebra, Sigma.algebra, Sigma.operation, Sigma.inputs, SplitSheaf.sigmaCapability, SplitSheaf.model, SplitSheaf.structuralModel]
  · refine ⟨Γ, SplitSheaf.sigma A B, ULift.up t, rfl, ?_, rfl⟩
    simp [g, a, b, w, Proposition.Syntax.sigma, Term.eval, Term.app, environment, sourceModel,
      Proposition.model, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
      Pi.algebra, Sigma.algebra, Sigma.operation, Sigma.inputs, SplitSheaf.sigmaCapability, SplitSheaf.model, SplitSheaf.structuralModel]
  · refine ⟨Γ, SplitSheaf.identityType A (first A B s) (first A B t), ULift.up h, rfl, ?_, rfl⟩
    change (Proposition.Syntax.identity (.var 1)
      (Proposition.Syntax.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 3))
      (Proposition.Syntax.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 4))).eval
      (sourceModel Base Fiber).toAlgebra _ = _
    have hs := first_eval Base Fiber Γ A B (environment Base Fiber Γ A B s t h q) s 3 rfl rfl rfl rfl
    have ht := first_eval Base Fiber Γ A B (environment Base Fiber Γ A B s t h q) t 4 rfl rfl rfl rfl
    change Contextual.operation (SplitSheaf.model Base Fiber) .identity
      ![.family Γ A,
        (Proposition.Syntax.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 3)).eval
          (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A B s t h q),
        (Proposition.Syntax.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 4)).eval
          (sourceModel Base Fiber).toAlgebra (environment Base Fiber Γ A B s t h q)] = _
    rw [hs, ht]
    simp [Contextual.operation, Contextual.point, SplitSheaf.model, SplitSheaf.structuralModel]
  · refine ⟨SplitSheaf.extension A, SplitSheaf.propositionType B, ULift.up q, ?_, ?_, rfl⟩
    · simp [g, a, b, f, Proposition.Syntax.extend, Term.eval, Term.app, environment, sourceModel,
        Proposition.model, Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
        Pi.algebra, Sigma.algebra, Contextual.algebra, Internal.DependentJudgments.operation,
        SplitSheaf.model, SplitSheaf.structuralModel]
    · apply Proposition.isPropType_eval (SplitSheaf.model Base Fiber) (SplitSheaf.sigmaCapability Base Fiber)
        (SplitSheaf.piCapability Base Fiber) (SplitSheaf.truncCapability Base Fiber)
        (SplitSheaf.predicateCodeCapability Base Fiber) (SplitSheaf.propositionCapability Base Fiber)
      · simp [g, a, Term.eval, FinitaryTerm.fold, environment,
          Proposition.algebra, PredicateCode.algebra, Truncation.algebra,
          Pi.algebra, Sigma.algebra, Contextual.algebra, Internal.DependentJudgments.operation,
          SplitSheaf.model, SplitSheaf.structuralModel]
      · rfl

end Examples.SheafPairwiseSource

/-! Derived-rule instantiation accepts stronger-theory premises and target-only syntax. -/
namespace Examples.GuardedRuleInstantiation
open SquareKit SquareKit.Internal.DependentJudgments
open GuardedTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V W : Type}
private abbrev piContext (Γ : Pi.Expression V) : Pi.Judgment V :=
  .pred (.inl (.inl (.inl .context))) ![Γ]
@[local simp] private theorem subst_piFamily (Γ A : Pi.Expression V) (ρ : V → Pi.Expression W) :
    (Pi.family Γ A).subst ρ = Pi.family (Γ.subst ρ) (A.subst ρ) := by
  simp only [Pi.family, Atom.subst]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_piExtend (Γ A : Pi.Expression V) (ρ : V → Pi.Expression W) :
    (Pi.extend Γ A).subst ρ = Pi.extend (Γ.subst ρ) (A.subst ρ) := by
  simp only [Pi.extend, Term.subst, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_pi (A B : Pi.Expression V) (ρ : V → Pi.Expression W) :
    (Pi.pi A B).subst ρ = Pi.pi (A.subst ρ) (B.subst ρ) := by
  simp only [Pi.pi, Term.subst, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_piContext (Γ : Pi.Expression V) (ρ : V → Pi.Expression W) :
    (piContext Γ).subst ρ = piContext (Γ.subst ρ) := by
  simp only [piContext, Atom.subst]
  congr 1
  funext i
  fin_cases i; rfl
@[local simp] private theorem inl_sigmaFamily (Γ A : Sigma.Expression V) :
    (Sigma.family Γ A).inl Pi.extraSignature = Pi.family (Γ.inl Pi.extraSignature) (A.inl Pi.extraSignature) := by
  simp only [Pi.family, Atom.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem inl_sigmaExtend (Γ A : Sigma.Expression V) :
    (Sigma.extend Γ A).inl Pi.extraSignature = Pi.extend (Γ.inl Pi.extraSignature) (A.inl Pi.extraSignature) := by
  simp only [Pi.extend, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem inl_sigmaContext (Γ : Sigma.Expression V) :
    (Sigma.context Γ).inl Pi.extraSignature = piContext (Γ.inl Pi.extraSignature) := by
  simp only [piContext, Atom.inl]
  congr 1
  funext i
  fin_cases i; rfl
@[local simp] private theorem inl_var (v : V) :
    (Term.var v : Sigma.Expression V).inl Pi.extraSignature = .var v := rfl

/-- This is an original-Sigma derived schema, not a new source axiom. -/
abbrev symmetrySchema : Rule Sigma.signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![.eq (.var 0) (.var 1)]
  conclusion := .eq (.var 1) (.var 0)

def symmetryCertificate : Derivation Sigma.theory
    (List.ofFn symmetrySchema.premise) symmetrySchema.conclusion :=
  .symmetric (.hypothesis (List.mem_ofFn.mpr ⟨0, rfl⟩))

/-- The substituted premise is supplied by a stable constructor rule. -/
def stablePremise {V : Type} {Ω : List (Sigma.Judgment V)}
    {Γ Δ A B σ : Sigma.Expression V}
    (hA : Sigma.Reindexing.Ty (Ω := Ω) Γ A)
    (hB : Sigma.Reindexing.Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (hσ : Sigma.Reindexing.Sub (Ω := Ω) Δ Γ σ) :
    Sigma.Reindexing.Equal (Ω := Ω)
      (Sigma.sigma (Sigma.subTy A σ) (Sigma.subTy B (Sigma.lift Δ A σ)))
      (Sigma.subTy (Sigma.sigma A B) σ) := by
  have cert := Sigma.Reindexing.retain symmetryCertificate
  have e := Derivation.instantiateRule (r := symmetrySchema) cert
    ![Sigma.subTy (Sigma.sigma A B) σ,
      Sigma.sigma (Sigma.subTy A σ) (Sigma.subTy B (Sigma.lift Δ A σ))]
    (Ω := Ω) (Fin.cases (by
      simpa [symmetrySchema] using Sigma.Reindexing.Ty.sigmaSub hA hB hσ)
      (fun i => Fin.elim0 i))
  simpa [symmetrySchema] using e

abbrev extensionSchema : Rule Sigma.signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![Sigma.family (.var 0) (.var 1)]
  conclusion := Sigma.context (Sigma.extend (.var 0) (.var 1))

def extensionCertificate : Derivation Sigma.theory
    (List.ofFn extensionSchema.premise) extensionSchema.conclusion :=
  Sigma.Ty.extend (.hypothesis (List.mem_ofFn.mpr ⟨0, rfl⟩))

/-- An original-Sigma schema is instantiated at an actual Pi constructor. -/
def piContainingArgument {V : Type} {Ω : List (Pi.Judgment V)}
    (Γ A B : Pi.Expression V)
    (hA : Derivation Pi.theory Ω (Pi.family Γ A))
    (hB : Derivation Pi.theory Ω (Pi.family (Pi.extend Γ A) B)) :
    Derivation Pi.theory Ω
      (.pred (.inl (.inl (.inl .context))) ![Pi.extend Γ (Pi.pi A B)]) := by
  have hPi : Derivation Pi.theory Ω (Pi.family Γ (Pi.pi A B)) := by
    have e := Derivation.rule (T := Pi.theory) (Γ := Ω) (.inr .formation) ![Γ,A,B]
      (Fin.cases (by simpa [Pi.theory, Theory.extend, Pi.rule, Pi.formationRule] using hA)
        (Fin.cases (by simpa [Pi.theory, Theory.extend, Pi.rule, Pi.formationRule] using hB)
          (fun i => Fin.elim0 i)))
    simpa [Pi.theory, Theory.extend, Pi.rule, Pi.formationRule] using e
  have cert : Derivation Pi.theory (List.ofFn (extensionSchema.inl Pi.extraSignature).premise)
      (extensionSchema.inl Pi.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using extensionCertificate.inl Pi.rule
  have e := Derivation.instantiateRule (r := extensionSchema.inl Pi.extraSignature) cert ![Γ, Pi.pi A B]
    (Ω := Ω) (Fin.cases (by
      simpa [extensionSchema, Rule.inl] using hPi)
      (fun i => Fin.elim0 i))
  change Derivation Pi.theory Ω (piContext (Pi.extend Γ (Pi.pi A B)))
  simpa [extensionSchema, Rule.inl] using e

end
end Examples.GuardedRuleInstantiation
