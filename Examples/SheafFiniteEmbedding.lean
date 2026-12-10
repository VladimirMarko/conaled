import SquareKit.Internal.DependentJudgments.Finite.EmbeddingConverse
import SquareKit.Internal.DependentJudgments.Finite.Embedding
import SquareKit.Internal.DependentJudgments.Proposition.Embedding
import Examples.SheafFiniteNormalization

/-! Original path-map embedding data in the smooth sheaf model. -/
noncomputable section
namespace Examples.SheafFiniteEmbedding
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev Context := SheafFiniteFiber.Context
variable {Γ : Context}

/-- A chosen center and its uniform contraction to every other element. -/
def contractibility (A : SplitSheaf.Ty Γ) : SplitSheaf.Ty Γ :=
  SplitSheaf.sigma A (SplitSheafPi.pi (SplitSheaf.duplicate A) (SplitSheaf.duplicateBody A))

/-- The actual map fiber over the generic codomain element. -/
def mapFiber (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.Ty (SplitSheaf.extension C) :=
  SheafFiniteFiber.fiber (SplitSheaf.tySub A (SplitSheaf.p C))
    (SplitSheaf.tySub C (SplitSheaf.p C))
    (SplitSheaf.tmSub e (SplitSheaf.lift A (SplitSheaf.p C))) (SplitSheaf.q C)

def equivalenceFamily (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) : SplitSheaf.Ty Γ :=
  SplitSheafPi.pi C (contractibility (mapFiber A C e))

/-- Congruence of the original map on the two generic domain points. -/
def pathAction (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.Tm (SplitSheaf.tySub (SheafFiniteFiber.imageRelation A C e)
      (SplitSheaf.p (SplitSheaf.duplicateBody A))) := by
  unfold SheafFiniteFiber.imageRelation
  rw [SplitSheaf.identityType_sub]
  apply SplitSheaf.prove
  intro U z
  exact congrArg (fun a => (show C.family.obj (Γ.obj.elementsMk U z.1.1.1) from
    e.val ((SplitSheaf.extension A).obj.elementsMk U ⟨z.1.1.1,a⟩))) z.2.down.down

/-- Uniform equivalence of the path action, retaining its contractible fibers. -/
def embeddingFamily (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) : SplitSheaf.Ty Γ :=
  SplitSheafPi.pi A (SplitSheafPi.pi (SplitSheaf.duplicate A)
    (equivalenceFamily (SplitSheaf.duplicateBody A) (SheafFiniteFiber.imageRelation A C e) (pathAction A C e)))

/-- Project each chosen path-fiber center to its original-domain path. -/
def injection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A C e)) :
    SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e) := by
  let opened := SplitSheafPi.unlam (SheafFiniteFiber.imageRelation A C e)
    (SplitSheafPi.unlam (SplitSheaf.duplicate A) (SplitSheafPi.unlam A b))
  refine { val := fun z => (opened.val z).1.1, natural := ?_ }
  intro x y f
  exact congrArg (fun z => z.1.1) (opened.natural f)

/-- The original-contract witness supplies the existing finite normalizer. -/
def normalizationIso (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A (SmoothOpenSite.finiteType n) e)) :
    SplitSheaf.extension A ≅ SplitSheaf.extension (SheafFiniteNormalization.domain A n e) :=
  SheafFiniteNormalization.normalizationIso A n e (injection A (SmoothOpenSite.finiteType n) e b)

theorem embedding_locallyInjective (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A C e)) : SheafFiniteFiber.LocallyInjective A C e := by
  intro U γ x y h
  exact ((injection A C e b).val ((SheafFiniteFiber.injectivityContext A C e).obj.elementsMk U
    ⟨⟨⟨γ,x⟩,y⟩,⟨⟨h⟩⟩⟩)).down.down
private theorem sigma_proposition (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (hA : SplitSheaf.IsProposition A) (hB : SplitSheaf.IsProposition B) :
    SplitSheaf.IsProposition (SplitSheaf.sigma A B) := by
  intro z
  constructor
  rintro ⟨a,b⟩ ⟨a',b'⟩
  obtain rfl := (hA z).elim a a'
  congr 1
  exact (hB ((SplitSheaf.extension A).obj.elementsMk z.obj ⟨z.val,a⟩)).elim b b'

theorem contractibility_proposition (A : SplitSheaf.Ty Γ) (hA : SplitSheaf.IsProposition A) :
    SplitSheaf.IsProposition (contractibility A) :=
  sigma_proposition A _ hA (SplitSheaf.pi_proposition _ _ (SplitSheaf.identityType_proposition _ _ _))

theorem mapFiber_proposition (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (hA : SplitSheaf.IsProposition A) :
    SplitSheaf.IsProposition (mapFiber A C e) :=
  sigma_proposition _ _ (SplitSheaf.proposition_sub A hA (SplitSheaf.p C))
    (SplitSheaf.identityType_proposition _ _ _)

theorem embeddingFamily_proposition (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.IsProposition (embeddingFamily A C e) :=
  SplitSheaf.pi_proposition _ _ (SplitSheaf.pi_proposition _ _
    (SplitSheaf.pi_proposition _ _ (contractibility_proposition _
      (mapFiber_proposition _ _ _ (SplitSheaf.identityType_proposition _ _ _)))))

namespace TwoPointCollapse
open Opposite
abbrev base := SmoothOpenSite.finiteOrdinal 1
abbrev domain := SplitSheaf.constant (SmoothOpenSite.finiteOrdinal 2) base
abbrev codomain := SmoothOpenSite.finiteType (SmoothOpenSite.numeral (Γ := base) 1)
def collapse : SplitSheaf.Tm (SplitSheaf.tySub codomain (SplitSheaf.p domain)) :=
  SplitSheaf.tmSub (SmoothOpenSite.finiteOnePoint base) (SplitSheaf.p domain)

theorem not_locallyInjective : ¬ SheafFiniteFiber.LocallyInjective domain codomain collapse := by
  intro h
  let U := op (op (SmoothPresentationSite.free 0))
  let γ := (SmoothOpenSite.finiteLabel 1).app U (0 : Fin 1)
  let zero := (SmoothOpenSite.finiteLabel 2).app U (0 : Fin 2)
  let one := (SmoothOpenSite.finiteLabel 2).app U (1 : Fin 2)
  have he : zero = one := h U γ (a₁ := zero) (a₂ := one) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) (SmoothOpenSite.finiteLabel_real_injective 2 he)

theorem no_embedding : IsEmpty (SplitSheaf.Tm (embeddingFamily domain codomain collapse)) :=
  ⟨fun b => not_locallyInjective (embedding_locallyInjective domain codomain collapse b)⟩
end TwoPointCollapse

end Examples.SheafFiniteEmbedding

noncomputable section
namespace Examples.SheafFiniteEmbedding.Evaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceModel := Proposition.model SmoothOpenSite.finiteModel
  (SplitSheaf.sigmaCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.piCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.truncCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.predicateCodeCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)
  (SplitSheaf.propositionCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType)

variable {V : Type} (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel)
variable {g a b t u w σ τ : Proposition.Expression V} {Γ Δ Θ : Context}

theorem extend_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Syntax.extend g a).eval sourceModel.toAlgebra ρ = .context (SplitSheaf.extension A) := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .extend
    ![g.eval sourceModel.toAlgebra ρ, a.eval sourceModel.toAlgebra ρ] = _
  rw [hg,ha]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem weaken_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Syntax.weaken g a).eval sourceModel.toAlgebra ρ = .substitution (SplitSheaf.extension A) Γ ⟨SplitSheaf.p A⟩ := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .weaken
    ![g.eval sourceModel.toAlgebra ρ, a.eval sourceModel.toAlgebra ρ] = _
  rw [hg,ha]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem generic_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Syntax.generic g a).eval sourceModel.toAlgebra ρ =
      .term (SplitSheaf.extension A) (SplitSheaf.tySub A (SplitSheaf.p A)) ⟨SplitSheaf.q A⟩ := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .generic
    ![g.eval sourceModel.toAlgebra ρ, a.eval sourceModel.toAlgebra ρ] = _
  rw [hg,ha]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem subTy_eval (A : SplitSheaf.Ty Γ) (s : Δ ⟶ Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hs : σ.eval sourceModel.toAlgebra ρ = .substitution Δ Γ ⟨s⟩) :
    (Proposition.Syntax.subTy a σ).eval sourceModel.toAlgebra ρ = .family Δ (SplitSheaf.tySub A s) := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .subTy
    ![a.eval sourceModel.toAlgebra ρ, σ.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hs]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem subTm_eval (A : SplitSheaf.Ty Γ) (z : SplitSheaf.Tm A) (s : Δ ⟶ Γ)
    (hz : t.eval sourceModel.toAlgebra ρ = .term Γ A ⟨z⟩)
    (hs : σ.eval sourceModel.toAlgebra ρ = .substitution Δ Γ ⟨s⟩) :
    (Proposition.Syntax.subTm t σ).eval sourceModel.toAlgebra ρ = .term Δ (SplitSheaf.tySub A s) ⟨SplitSheaf.tmSub z s⟩ := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .subTm
    ![t.eval sourceModel.toAlgebra ρ, σ.eval sourceModel.toAlgebra ρ] = _
  rw [hz,hs]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem identity_eval (A : SplitSheaf.Ty Γ) (x y : SplitSheaf.Tm A)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hx : t.eval sourceModel.toAlgebra ρ = .term Γ A ⟨x⟩)
    (hy : u.eval sourceModel.toAlgebra ρ = .term Γ A ⟨y⟩) :
    (Proposition.Syntax.identity a t u).eval sourceModel.toAlgebra ρ = .family Γ (SplitSheaf.identityType A x y) := by
  change Contextual.operation SmoothOpenSite.finiteModel .identity
    ![a.eval sourceModel.toAlgebra ρ, t.eval sourceModel.toAlgebra ρ, u.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hx,hy]
  simp [Contextual.operation, Contextual.point, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem sigma_eval (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hb : b.eval sourceModel.toAlgebra ρ = .family (SplitSheaf.extension A) B) :
    (Proposition.Syntax.sigma a b).eval sourceModel.toAlgebra ρ = .family Γ (SplitSheaf.sigma A B) := by
  change Sigma.operation SmoothOpenSite.finiteModel.toStructuralModel
    (SplitSheaf.sigmaCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType) .sigma
    ![a.eval sourceModel.toAlgebra ρ, b.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hb]
  simp [Sigma.operation, Sigma.inputs, SplitSheaf.sigmaCapability, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem pi_eval (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A))
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hb : b.eval sourceModel.toAlgebra ρ = .family (SplitSheaf.extension A) B) :
    (Proposition.Syntax.pi a b).eval sourceModel.toAlgebra ρ = .family Γ (SplitSheafPi.pi A B) := by
  change SquareKit.Internal.DependentJudgments.Pi.operation SmoothOpenSite.finiteModel.toStructuralModel
    (SplitSheaf.piCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType) .pi
    ![a.eval sourceModel.toAlgebra ρ, b.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hb]
  simp [SquareKit.Internal.DependentJudgments.Pi.operation, Sigma.inputs, SplitSheaf.piCapability, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem duplicate_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Syntax.duplicate g a).eval sourceModel.toAlgebra ρ = .family (SplitSheaf.extension A) (SplitSheaf.duplicate A) :=
  subTy_eval ρ A (SplitSheaf.p A) ha (weaken_eval ρ A hg ha)

theorem body_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Syntax.body g a).eval sourceModel.toAlgebra ρ =
      .family (SplitSheaf.extension (SplitSheaf.duplicate A)) (SplitSheaf.duplicateBody A) := by
  have hext := extend_eval ρ A hg ha
  have hdup := duplicate_eval ρ A hg ha
  have hw := weaken_eval ρ (SplitSheaf.duplicate A) hext hdup
  exact identity_eval ρ _ _ _ (subTy_eval ρ _ _ hdup hw)
    (subTm_eval ρ _ _ _ (generic_eval ρ A hg ha) hw) (generic_eval ρ _ hext hdup)

theorem contractibility_eval (A : SplitSheaf.Ty Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A) :
    (Proposition.Contractibility.isContr g a).eval sourceModel.toAlgebra ρ = .family Γ (contractibility A) :=
  sigma_eval ρ A _ ha (pi_eval ρ _ _ (duplicate_eval ρ A hg ha) (body_eval ρ A hg ha))



theorem comp_eval (s : Δ ⟶ Γ) (r : Θ ⟶ Δ)
    (hs : σ.eval sourceModel.toAlgebra ρ = .substitution Δ Γ ⟨s⟩)
    (hr : τ.eval sourceModel.toAlgebra ρ = .substitution Θ Δ ⟨r⟩) :
    (Proposition.Syntax.comp σ τ).eval sourceModel.toAlgebra ρ = .substitution Θ Γ ⟨r ≫ s⟩ := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .comp
    ![σ.eval sourceModel.toAlgebra ρ, τ.eval sourceModel.toAlgebra ρ] = _
  rw [hs,hr]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem pairSub_eval (A : SplitSheaf.Ty Γ) (s : Δ ⟶ Γ) (z : SplitSheaf.Tm (SplitSheaf.tySub A s))
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hs : σ.eval sourceModel.toAlgebra ρ = .substitution Δ Γ ⟨s⟩)
    (hz : t.eval sourceModel.toAlgebra ρ = .term Δ (SplitSheaf.tySub A s) ⟨z⟩) :
    (Proposition.Syntax.pairSub a σ t).eval sourceModel.toAlgebra ρ = .substitution Δ (SplitSheaf.extension A) ⟨SplitSheaf.pair A s z⟩ := by
  change SquareKit.Internal.DependentJudgments.operation SmoothOpenSite.finiteModel.toStructuralModel .pair
    ![a.eval sourceModel.toAlgebra ρ, σ.eval sourceModel.toAlgebra ρ, t.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hs,hz]
  simp [SquareKit.Internal.DependentJudgments.operation, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

abbrev liftExpr (g a σ : Proposition.Expression V) :=
  Proposition.Syntax.pairSub a
    (Proposition.Syntax.comp σ (Proposition.Syntax.weaken g (Proposition.Syntax.subTy a σ)))
    (Proposition.Syntax.generic g (Proposition.Syntax.subTy a σ))

theorem lift_eval (A : SplitSheaf.Ty Γ) (s : Δ ⟶ Γ)
    (hg : g.eval sourceModel.toAlgebra ρ = .context Δ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hs : σ.eval sourceModel.toAlgebra ρ = .substitution Δ Γ ⟨s⟩) :
    (liftExpr g a σ).eval sourceModel.toAlgebra ρ = .substitution (SplitSheaf.extension (SplitSheaf.tySub A s)) (SplitSheaf.extension A) ⟨SplitSheaf.lift A s⟩ := by
  have hsub := subTy_eval ρ A s ha hs
  exact pairSub_eval ρ A _ _ ha (comp_eval ρ _ _ hs (weaken_eval ρ _ hg hsub)) (generic_eval ρ _ hg hsub)

open Proposition.Syntax in
abbrev graphExpr (g a c e : Proposition.Expression V) :=
  let w := weaken g c
  let ga := extend g c
  let ar := subTy a w
  let cr := subTy c w
  sigma ar (identity (subTy cr (weaken ga ar))
    (subTm e (liftExpr ga a w))
    (subTm (generic g c) (weaken ga ar)))

theorem graph_recipe (g a c e : Proposition.Expression V) :
    Proposition.Embedding.graph g a c e = graphExpr g a c e := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

theorem graph_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Proposition.Embedding.graph g a c e).eval sourceModel.toAlgebra ρ = .family (SplitSheaf.extension C) (mapFiber A C f) := by
  rw [graph_recipe]
  have hw := weaken_eval ρ C hg hc
  have hgc := extend_eval ρ C hg hc
  have har := subTy_eval ρ A _ ha hw
  have hcr := subTy_eval ρ C _ hc hw
  have hwar := weaken_eval ρ _ hgc har
  exact sigma_eval ρ _ _ har (identity_eval ρ _ _ _ (subTy_eval ρ _ _ hcr hwar)
    (subTm_eval ρ _ _ _ he (lift_eval ρ A _ hgc ha hw))
    (subTm_eval ρ _ _ _ (generic_eval ρ C hg hc) hwar))

theorem equivalence_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Proposition.Embedding.isEquiv g a c e).eval sourceModel.toAlgebra ρ = .family Γ (equivalenceFamily A C f) :=
  pi_eval ρ C _ hc (contractibility_eval ρ _ (extend_eval ρ C hg hc) (graph_eval ρ A C f hg ha hc he))



open Proposition.Syntax in
abbrev imageExpr (g a c e : Proposition.Expression V) :=
  let ga := extend g a
  let d := duplicate g a
  let w := weaken ga d
  let base := comp (weaken g a) w
  identity (subTy c base)
    (subTm e (pairSub a base (subTm (generic g a) w)))
    (subTm e (pairSub a base (generic ga d)))

theorem image_recipe (g a c e : Proposition.Expression V) :
    Proposition.Embedding.imageRelation g a c e = imageExpr g a c e := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

theorem image_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Proposition.Embedding.imageRelation g a c e).eval sourceModel.toAlgebra ρ =
      .family (SheafFiniteFiber.pairContext A) (SheafFiniteFiber.imageRelation A C f) := by
  rw [image_recipe]
  have hga := extend_eval ρ A hg ha
  have hd := duplicate_eval ρ A hg ha
  have hw := weaken_eval ρ _ hga hd
  have hbase := comp_eval ρ _ _ (weaken_eval ρ A hg ha) hw
  have hfirst := subTm_eval ρ _ _ _ (generic_eval ρ A hg ha) hw
  have hsecond := generic_eval ρ _ hga hd
  exact identity_eval ρ _ _ _ (subTy_eval ρ C _ hc hbase)
    (subTm_eval ρ _ _ _ he (pairSub_eval ρ A _ _ ha hbase hfirst))
    (subTm_eval ρ _ _ _ he (pairSub_eval ρ A _ _ ha hbase hsecond))

theorem pathAction_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Proposition.Embedding.pathAction g a c e).eval sourceModel.toAlgebra ρ =
      .term (SplitSheaf.extension (SplitSheaf.duplicateBody A))
        (SplitSheaf.tySub (SheafFiniteFiber.imageRelation A C f) (SplitSheaf.p (SplitSheaf.duplicateBody A))) ⟨pathAction A C f⟩ := by
  let Ω := [Proposition.Syntax.family g a, Proposition.Syntax.family g c,
    Proposition.Syntax.term (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e]
  have hA : Proposition.Pairwise.Ty (Ω := Ω) g a := .hypothesis (by simp [Ω])
  have hC : Proposition.Pairwise.Ty (Ω := Ω) g c := .hypothesis (by simp [Ω])
  have hf : Proposition.Pairwise.Tm (Ω := Ω) (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e := .hypothesis (by simp [Ω])
  have hv : ∀ q ∈ Ω, q.Eval sourceModel.toAlgebra ρ := by
    intro q hq
    rcases (show q = Proposition.Syntax.family g a ∨ q = Proposition.Syntax.family g c ∨
      q = Proposition.Syntax.term (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e from by simpa [Ω] using hq) with rfl | rfl | rfl
    · exact ⟨Γ,A,hg,ha⟩
    · exact ⟨Γ,C,hg,hc⟩
    · exact ⟨SplitSheaf.extension A, SplitSheaf.tySub C (SplitSheaf.p A), ⟨f⟩,
        extend_eval ρ A hg ha, subTy_eval ρ C _ hc (weaken_eval ρ A hg ha), he⟩
  have hs := (Proposition.Embedding.pathActionTyped hA hC hf).sound sourceModel ρ hv
  change ∃ G B z,
    (Proposition.Syntax.extend (Proposition.Syntax.pairwiseContext g a) (Proposition.Syntax.body g a)).eval sourceModel.toAlgebra ρ = .context G ∧
    (Proposition.Syntax.subTy (Proposition.Embedding.imageRelation g a c e) (Proposition.Syntax.weaken (Proposition.Syntax.pairwiseContext g a) (Proposition.Syntax.body g a))).eval sourceModel.toAlgebra ρ = .family G B ∧
    (Proposition.Embedding.pathAction g a c e).eval sourceModel.toAlgebra ρ = .term G B z at hs
  have hpair := extend_eval ρ _ (extend_eval ρ A hg ha) (duplicate_eval ρ A hg ha)
  have hbody := body_eval ρ A hg ha
  have hctx := extend_eval ρ _ hpair hbody
  have htarget := subTy_eval ρ _ _ (image_eval ρ A C f hg ha hc he) (weaken_eval ρ _ hpair hbody)
  rcases hs with ⟨G,B,z,hG,hB,hz⟩
  have eG := Value.context.inj (hG.symm.trans hctx)
  subst G
  have eB := eq_of_heq (Value.family.inj (hB.symm.trans htarget)).2
  subst B
  rw [hz]
  apply congrArg (Value.term _ _)
  apply ULift.ext
  apply (SplitSheaf.proposition_terms _ ?_).elim
  unfold SheafFiniteFiber.imageRelation
  rw [SplitSheaf.identityType_sub]
  exact SplitSheaf.identityType_proposition _ _ _

theorem embedding_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Proposition.Embedding.isEmbedding g a c e).eval sourceModel.toAlgebra ρ = .family Γ (embeddingFamily A C f) := by
  have hd := duplicate_eval ρ A hg ha
  have hp := extend_eval ρ _ (extend_eval ρ A hg ha) hd
  exact pi_eval ρ A _ ha (pi_eval ρ _ _ hd (equivalence_eval ρ _ _ _ hp
    (body_eval ρ A hg ha) (image_eval ρ A C f hg ha hc he) (pathAction_eval ρ A C f hg ha hc he)))

/-- Evaluation retains the chosen source center projection, identified in the identity family. -/
theorem injection_eval {c e : Proposition.Expression V} (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (z : SplitSheaf.Tm (embeddingFamily A C f))
    (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩)
    (ht : t.eval sourceModel.toAlgebra ρ = .term Γ (embeddingFamily A C f) ⟨z⟩) :
    (Proposition.Embedding.injection g a c e t).eval sourceModel.toAlgebra ρ =
      .term (SheafFiniteFiber.injectivityContext A C f) (SheafFiniteFiber.injectivityBody A C f) ⟨injection A C f z⟩ := by
  let Ω := [Proposition.Syntax.family g a, Proposition.Syntax.family g c,
    Proposition.Syntax.term (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e,
    Proposition.Syntax.term g (Proposition.Embedding.isEmbedding g a c e) t]
  have hA : Proposition.Pairwise.Ty (Ω := Ω) g a := .hypothesis (by simp [Ω])
  have hC : Proposition.Pairwise.Ty (Ω := Ω) g c := .hypothesis (by simp [Ω])
  have hf : Proposition.Pairwise.Tm (Ω := Ω) (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e := .hypothesis (by simp [Ω])
  have hz : Proposition.Pairwise.Tm (Ω := Ω) g (Proposition.Embedding.isEmbedding g a c e) t := .hypothesis (by simp [Ω])
  have hv : ∀ q ∈ Ω, q.Eval sourceModel.toAlgebra ρ := by
    intro q hq
    rcases (show q = Proposition.Syntax.family g a ∨ q = Proposition.Syntax.family g c ∨
      q = Proposition.Syntax.term (Proposition.Syntax.extend g a) (Proposition.Syntax.subTy c (Proposition.Syntax.weaken g a)) e ∨
      q = Proposition.Syntax.term g (Proposition.Embedding.isEmbedding g a c e) t from by simpa [Ω] using hq) with rfl | rfl | rfl | rfl
    · exact ⟨Γ,A,hg,ha⟩
    · exact ⟨Γ,C,hg,hc⟩
    · exact ⟨SplitSheaf.extension A, SplitSheaf.tySub C (SplitSheaf.p A), ⟨f⟩,
        extend_eval ρ A hg ha, subTy_eval ρ C _ hc (weaken_eval ρ A hg ha), he⟩
    · exact ⟨Γ,embeddingFamily A C f,⟨z⟩,hg,embedding_eval ρ A C f hg ha hc he,ht⟩
  have hs := (Proposition.Embedding.toInjectivityTyped hA hC hf hz).sound sourceModel ρ hv
  change ∃ G B v,
    (Proposition.Syntax.extend (Proposition.Syntax.pairwiseContext g a) (Proposition.Embedding.imageRelation g a c e)).eval sourceModel.toAlgebra ρ = .context G ∧
    (Proposition.Syntax.subTy (Proposition.Syntax.body g a) (Proposition.Syntax.weaken (Proposition.Syntax.pairwiseContext g a) (Proposition.Embedding.imageRelation g a c e))).eval sourceModel.toAlgebra ρ = .family G B ∧
    (Proposition.Embedding.injection g a c e t).eval sourceModel.toAlgebra ρ = .term G B v at hs
  have hpair := extend_eval ρ _ (extend_eval ρ A hg ha) (duplicate_eval ρ A hg ha)
  have hrel := image_eval ρ A C f hg ha hc he
  have hctx := extend_eval ρ _ hpair hrel
  have htarget := subTy_eval ρ _ _ (body_eval ρ A hg ha) (weaken_eval ρ _ hpair hrel)
  rcases hs with ⟨G,B,v,hG,hB,hv⟩
  have eG := Value.context.inj (hG.symm.trans hctx)
  subst G
  have eB := eq_of_heq (Value.family.inj (hB.symm.trans htarget)).2
  subst B
  rw [hv]
  apply congrArg (Value.term _ _)
  apply ULift.ext
  apply (SplitSheaf.proposition_terms _ ?_).elim
  unfold SplitSheaf.duplicateBody
  rw [SplitSheaf.identityType_sub]
  exact SplitSheaf.identityType_proposition _ _ _

end Examples.SheafFiniteEmbedding.Evaluation

noncomputable section
namespace Examples.SheafFiniteEmbedding.Comparison
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ Δ : Context}
theorem contractibility_sub (A : SplitSheaf.Ty Γ) (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (contractibility A) σ = contractibility (SplitSheaf.tySub A σ) := by
  unfold contractibility
  rw [SplitSheaf.sigma_sub, SplitSheafPi.substitution]
  rfl

theorem mapFiber_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (mapFiber A C e) (SplitSheaf.lift C σ) =
      mapFiber (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := rfl

theorem equivalenceFamily_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (equivalenceFamily A C e) σ =
      equivalenceFamily (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  unfold equivalenceFamily
  rw [SplitSheafPi.substitution, contractibility_sub, mapFiber_sub]

theorem embeddingFamily_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (embeddingFamily A C e) σ =
      embeddingFamily (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  unfold embeddingFamily
  rw [SplitSheafPi.substitution, SplitSheafPi.substitution, equivalenceFamily_sub]
  rfl
def injectivityFamily (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) : SplitSheaf.Ty Γ :=
  SplitSheafPi.pi A (SplitSheafPi.pi (SplitSheaf.duplicate A)
    (SplitSheafPi.pi (SheafFiniteFiber.imageRelation A C e) (SheafFiniteFiber.injectivityBody A C e)))

def closeInjection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e)) : SplitSheaf.Tm (injectivityFamily A C e) :=
  SplitSheafPi.lam A (SplitSheafPi.lam (SplitSheaf.duplicate A) (SplitSheafPi.lam (SheafFiniteFiber.imageRelation A C e) d))

def openInjection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (injectivityFamily A C e)) : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e) :=
  SplitSheafPi.unlam (SheafFiniteFiber.imageRelation A C e)
    (SplitSheafPi.unlam (SplitSheaf.duplicate A) (SplitSheafPi.unlam A d))

theorem injectivityFamily_proposition (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) : SplitSheaf.IsProposition (injectivityFamily A C e) := by
  apply SplitSheaf.pi_proposition
  apply SplitSheaf.pi_proposition
  apply SplitSheaf.pi_proposition
  unfold SheafFiniteFiber.injectivityBody SplitSheaf.duplicateBody
  rw [SplitSheaf.identityType_sub]
  exact SplitSheaf.identityType_proposition _ _ _

theorem injectivityFamily_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    SplitSheaf.tySub (injectivityFamily A C e) σ =
      injectivityFamily (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) := by
  unfold injectivityFamily
  rw [SplitSheafPi.substitution, SplitSheafPi.substitution, SplitSheafPi.substitution]
  rfl

def comparisonSection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.Tm (SplitSheaf.tySub (injectivityFamily A C e) (SplitSheaf.p (embeddingFamily A C e))) :=
  SplitSheaf.transport (injectivityFamily_sub A C e (SplitSheaf.p (embeddingFamily A C e))).symm
    (closeInjection _ _ _ (injection _ _ _
      (SplitSheaf.transport (embeddingFamily_sub A C e (SplitSheaf.p (embeddingFamily A C e)))
        (SplitSheaf.q (embeddingFamily A C e)))))

def comparisonMap (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.extension (embeddingFamily A C e) ⟶ SplitSheaf.extension (injectivityFamily A C e) :=
  SplitSheaf.pair (injectivityFamily A C e) (SplitSheaf.p (embeddingFamily A C e)) (comparisonSection A C e)

theorem comparisonMap_over (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    comparisonMap A C e ≫ SplitSheaf.p (injectivityFamily A C e) = SplitSheaf.p (embeddingFamily A C e) :=
  SplitSheaf.pair_p _ _ _

private theorem extension_eq_projection {A B : SplitSheaf.Ty Γ} (h : A = B) :
    eqToHom (congrArg SplitSheaf.extension h) ≫ SplitSheaf.p B = SplitSheaf.p A := by cases h; rfl

def embeddingMap (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :=
  eqToHom (congrArg SplitSheaf.extension (embeddingFamily_sub A C e σ).symm) ≫ SplitSheaf.lift (embeddingFamily A C e) σ

def injectivityMap (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :=
  eqToHom (congrArg SplitSheaf.extension (injectivityFamily_sub A C e σ).symm) ≫ SplitSheaf.lift (injectivityFamily A C e) σ

theorem embeddingMap_over (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    embeddingMap A C e σ ≫ SplitSheaf.p (embeddingFamily A C e) =
      SplitSheaf.p (embeddingFamily (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ))) ≫ σ := by
  unfold embeddingMap
  rw [Category.assoc, SplitSheaf.lift_p, ← Category.assoc, extension_eq_projection (embeddingFamily_sub A C e σ).symm]

theorem injectivityMap_over (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    injectivityMap A C e σ ≫ SplitSheaf.p (injectivityFamily A C e) =
      SplitSheaf.p (injectivityFamily (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ))) ≫ σ := by
  unfold injectivityMap
  rw [Category.assoc, SplitSheaf.lift_p, ← Category.assoc, extension_eq_projection (injectivityFamily_sub A C e σ).symm]

theorem comparisonMap_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    comparisonMap (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) ≫ injectivityMap A C e σ =
      embeddingMap A C e σ ≫ comparisonMap A C e := by
  ext U x
  apply SplitSheaf.proposition_projection _ (injectivityFamily_proposition A C e) U
  have h : (comparisonMap (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) ≫ injectivityMap A C e σ) ≫ SplitSheaf.p (injectivityFamily A C e) =
      (embeddingMap A C e σ ≫ comparisonMap A C e) ≫ SplitSheaf.p (injectivityFamily A C e) := by
    rw [Category.assoc, injectivityMap_over, ← Category.assoc, comparisonMap_over,
      Category.assoc, comparisonMap_over, embeddingMap_over]
  exact congrArg (fun k => k.hom.app U x) h

end Examples.SheafFiniteEmbedding.Comparison

noncomputable section
namespace Examples.SheafFiniteEmbedding.FiniteEvaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
open Examples.SheafFiniteEmbedding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev model := Examples.SheafFiniteFiber.sourceModel
private abbrev liftExpr {V : Type} (q : Proposition.Expression V) : Finite.Expression V :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature

private theorem lift_eval {V : Type} (q : Proposition.Expression V)
    (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel) :
    (liftExpr q).eval model.toAlgebra ρ = q.eval Evaluation.sourceModel.toAlgebra ρ := by
  simp only [liftExpr, Term.eval_inl]
  rfl

private theorem template_eval {V W : Type} (q : Proposition.Expression W) (s : W → Finite.Expression V)
    (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel) :
    ((liftExpr q).subst s).eval model.toAlgebra ρ =
      q.eval Evaluation.sourceModel.toAlgebra (fun i => (s i).eval model.toAlgebra ρ) := by
  rw [Term.eval_subst, lift_eval]

variable {V : Type} (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel)
variable {g a c e t : Finite.Expression V} {Γ : Context}

theorem embedding_eval (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (hg : g.eval model.toAlgebra ρ = .context Γ)
    (ha : a.eval model.toAlgebra ρ = .family Γ A)
    (hc : c.eval model.toAlgebra ρ = .family Γ C)
    (he : e.eval model.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩) :
    (Finite.Embedding.isEmbedding g a c e).eval model.toAlgebra ρ = .family Γ (embeddingFamily A C f) := by
  change ((liftExpr (Proposition.Embedding.isEmbedding (.var 0) (.var 1) (.var 2) (.var 3))).subst ![g,a,c,e]).eval _ _ = _
  rw [template_eval]
  exact Evaluation.embedding_eval _ A C f hg ha hc he

theorem injection_eval (A C : SplitSheaf.Ty Γ)
    (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (z : SplitSheaf.Tm (embeddingFamily A C f))
    (hg : g.eval model.toAlgebra ρ = .context Γ)
    (ha : a.eval model.toAlgebra ρ = .family Γ A)
    (hc : c.eval model.toAlgebra ρ = .family Γ C)
    (he : e.eval model.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩)
    (ht : t.eval model.toAlgebra ρ = .term Γ (embeddingFamily A C f) ⟨z⟩) :
    (Finite.Embedding.injection g a c e t).eval model.toAlgebra ρ =
      .term (Examples.SheafFiniteFiber.injectivityContext A C f) (Examples.SheafFiniteFiber.injectivityBody A C f) ⟨injection A C f z⟩ := by
  change ((liftExpr (Proposition.Embedding.injection (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))).subst ![g,a,c,e,t]).eval _ _ = _
  rw [template_eval]
  exact Evaluation.injection_eval _ A C f z hg ha hc he ht


namespace Normalization
open Examples
variable (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
  (f : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
  (z : SplitSheaf.Tm (embeddingFamily A (SmoothOpenSite.finiteType n) f))
def environment : Fin 5 → Value SmoothOpenSite.finiteModel.toStructuralModel :=
  ![.context Γ, .family Γ A, .term Γ (SmoothOpenSite.naturalType Γ) ⟨n⟩,
    .term (SplitSheaf.extension A) (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)) ⟨f⟩,
    .term Γ (embeddingFamily A (SmoothOpenSite.finiteType n) f) ⟨z⟩]

abbrev injected : Finite.Expression (Fin 5) :=
  Finite.Embedding.injection (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3) (.var 4)
abbrev normalizeInputs : Fin 5 → Finite.Expression (Fin 5) :=
  ![.var 0, .var 1, .var 2, .var 3, injected]

theorem finite_eval : (Finite.Syntax.fiber (.var 2)).eval model.toAlgebra (environment A n f z) =
    .family Γ (SmoothOpenSite.finiteType n) := by
  simp [Term.eval, FinitaryTerm.fold,
    model, SheafFiniteFiber.sourceModel, Finite.Reindexing.model,
    Finite.algebra, LocalLogic.algebra, IndexedBase.algebra,
    IndexedBase.operation,
    environment, SmoothOpenSite.finiteModel, SplitSheaf.model, SplitSheaf.structuralModel]

theorem injected_eval : injected.eval model.toAlgebra (environment A n f z) =
    .term (SheafFiniteFiber.injectivityContext A (SmoothOpenSite.finiteType n) f)
      (SheafFiniteFiber.injectivityBody A (SmoothOpenSite.finiteType n) f)
      ⟨injection A (SmoothOpenSite.finiteType n) f z⟩ :=
  injection_eval _ A _ f z rfl rfl (finite_eval A n f z) rfl rfl

theorem environment_eval :
    (fun i => (normalizeInputs i).eval model.toAlgebra (environment A n f z)) =
      SheafFiniteNormalization.environment A n f (injection A (SmoothOpenSite.finiteType n) f z) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact injected_eval A n f z

theorem forward_eval :
    (SheafFiniteNormalization.sourceForward.subst normalizeInputs).eval model.toAlgebra (environment A n f z) =
    .substitution (SplitSheaf.extension A) (SplitSheaf.extension (SheafFiniteNormalization.domain A n f))
      ⟨SheafFiniteNormalization.forward A n f (injection A (SmoothOpenSite.finiteType n) f z)⟩ := by
  rw [Term.eval_subst, environment_eval]
  exact SheafFiniteNormalization.forward_eval A n f _

theorem reverse_eval :
    (SheafFiniteNormalization.sourceReverse.subst normalizeInputs).eval model.toAlgebra (environment A n f z) =
    .substitution (SplitSheaf.extension (SheafFiniteNormalization.domain A n f)) (SplitSheaf.extension A)
      ⟨SheafFiniteNormalization.reverse A n f (injection A (SmoothOpenSite.finiteType n) f z)⟩ := by
  rw [Term.eval_subst, environment_eval]
  exact SheafFiniteNormalization.reverse_eval A n f _

lemma forward_recipe : SheafFiniteNormalization.sourceForward.subst normalizeInputs =
    SheafFiniteNormalization.sourceForward := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
lemma reverse_recipe : SheafFiniteNormalization.sourceReverse.subst normalizeInputs =
    SheafFiniteNormalization.sourceReverse := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

theorem original_forward_eval :
    SheafFiniteNormalization.sourceForward.eval model.toAlgebra (environment A n f z) =
    .substitution (SplitSheaf.extension A) (SplitSheaf.extension (SheafFiniteNormalization.domain A n f))
      ⟨SheafFiniteNormalization.forward A n f (injection A (SmoothOpenSite.finiteType n) f z)⟩ := by
  rw [← forward_recipe]
  exact forward_eval A n f z

theorem original_reverse_eval :
    SheafFiniteNormalization.sourceReverse.eval model.toAlgebra (environment A n f z) =
    .substitution (SplitSheaf.extension (SheafFiniteNormalization.domain A n f)) (SplitSheaf.extension A)
      ⟨SheafFiniteNormalization.reverse A n f (injection A (SmoothOpenSite.finiteType n) f z)⟩ := by
  rw [← reverse_recipe]
  exact reverse_eval A n f z
end Normalization
end Examples.SheafFiniteEmbedding.FiniteEvaluation

noncomputable section
namespace Examples.SheafFiniteEmbedding.Comparison
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ Δ : Context}
private theorem maps_ext {X : Context} (B : SplitSheaf.Ty Γ) (hB : SplitSheaf.IsProposition B)
    (f g : X ⟶ SplitSheaf.extension B) (h : f ≫ SplitSheaf.p B = g ≫ SplitSheaf.p B) : f = g := by
  ext U x
  apply SplitSheaf.proposition_projection B hB U
  exact congrArg (fun k => k.hom.app U x) h

theorem embeddingMap_id (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    embeddingMap A C e (𝟙 Γ) = 𝟙 (SplitSheaf.extension (embeddingFamily A C e)) := by
  apply maps_ext _ (embeddingFamily_proposition A C e)
  rw [embeddingMap_over]
  rfl

theorem injectivityMap_id (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    injectivityMap A C e (𝟙 Γ) = 𝟙 (SplitSheaf.extension (injectivityFamily A C e)) := by
  apply maps_ext _ (injectivityFamily_proposition A C e)
  rw [injectivityMap_over]
  rfl

theorem embeddingMap_comp {Θ : Context} (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    embeddingMap (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) τ ≫ embeddingMap A C e σ =
      embeddingMap A C e (τ ≫ σ) := by
  apply maps_ext _ (embeddingFamily_proposition A C e)
  rw [Category.assoc, embeddingMap_over, ← Category.assoc, embeddingMap_over, embeddingMap_over, Category.assoc]
  rfl

theorem injectivityMap_comp {Θ : Context} (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    injectivityMap (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) τ ≫ injectivityMap A C e σ =
      injectivityMap A C e (τ ≫ σ) := by
  apply maps_ext _ (injectivityFamily_proposition A C e)
  rw [Category.assoc, injectivityMap_over, ← Category.assoc, injectivityMap_over, injectivityMap_over, Category.assoc]
  rfl

end Examples.SheafFiniteEmbedding.Comparison

noncomputable section
namespace Examples.SheafFiniteEmbedding.Evaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel)
variable {g a b c e t : Proposition.Expression V} {Γ : Context}
theorem lam_eval (A : SplitSheaf.Ty Γ) (B : SplitSheaf.Ty (SplitSheaf.extension A)) (z : SplitSheaf.Tm B)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hb : b.eval sourceModel.toAlgebra ρ = .family (SplitSheaf.extension A) B)
    (ht : t.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) B ⟨z⟩) :
    (Proposition.Syntax.lam a b t).eval sourceModel.toAlgebra ρ = .term Γ (SplitSheafPi.pi A B) ⟨SplitSheafPi.lam A z⟩ := by
  change SquareKit.Internal.DependentJudgments.Pi.operation SmoothOpenSite.finiteModel.toStructuralModel
    (SplitSheaf.piCapability SmoothOpenSite.naturalObject SmoothOpenSite.ordinalType) .lam
    ![a.eval sourceModel.toAlgebra ρ,b.eval sourceModel.toAlgebra ρ,t.eval sourceModel.toAlgebra ρ] = _
  rw [ha,hb,ht]
  simp [SquareKit.Internal.DependentJudgments.Pi.operation,Sigma.inputs,SplitSheaf.piCapability,
    SmoothOpenSite.finiteModel,SplitSheaf.model,SplitSheaf.structuralModel,Value.termAt]

variable (A C : SplitSheaf.Ty Γ) (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
variable (hg : g.eval sourceModel.toAlgebra ρ = .context Γ)
    (ha : a.eval sourceModel.toAlgebra ρ = .family Γ A)
    (hc : c.eval sourceModel.toAlgebra ρ = .family Γ C)
    (he : e.eval sourceModel.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩)

include hg ha hc he

theorem injectivityFamily_eval :
    (Proposition.Embedding.Closed.injectivityType g a c e).eval sourceModel.toAlgebra ρ =
      .family Γ (Comparison.injectivityFamily A C f) := by
  have hpair := extend_eval ρ _ (extend_eval ρ A hg ha) (duplicate_eval ρ A hg ha)
  have hrel := image_eval ρ A C f hg ha hc he
  have hbody := subTy_eval ρ _ _ (body_eval ρ A hg ha) (weaken_eval ρ _ hpair hrel)
  exact pi_eval ρ _ _ ha (pi_eval ρ _ _ (duplicate_eval ρ A hg ha) (pi_eval ρ _ _ hrel hbody))

theorem closeInjection_eval (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C f))
    (ht : t.eval sourceModel.toAlgebra ρ = .term (SheafFiniteFiber.injectivityContext A C f) (SheafFiniteFiber.injectivityBody A C f) ⟨d⟩) :
    (Proposition.Embedding.Closed.closeInjection g a c e t).eval sourceModel.toAlgebra ρ =
      .term Γ (Comparison.injectivityFamily A C f) ⟨Comparison.closeInjection A C f d⟩ := by
  have hdup := duplicate_eval ρ A hg ha
  have hpair := extend_eval ρ _ (extend_eval ρ A hg ha) hdup
  have hrel := image_eval ρ A C f hg ha hc he
  have hbody := subTy_eval ρ _ _ (body_eval ρ A hg ha) (weaken_eval ρ _ hpair hrel)
  have hinner := pi_eval ρ _ _ hrel hbody
  exact lam_eval ρ _ _ _ ha (pi_eval ρ _ _ hdup hinner)
    (lam_eval ρ _ _ _ hdup hinner (lam_eval ρ _ _ _ hrel hbody ht))

theorem closedComparison_eval (z : SplitSheaf.Tm (embeddingFamily A C f))
    (ht : t.eval sourceModel.toAlgebra ρ = .term Γ (embeddingFamily A C f) ⟨z⟩) :
    (Proposition.Embedding.Closed.closeInjection g a c e (Proposition.Embedding.injection g a c e t)).eval sourceModel.toAlgebra ρ =
      .term Γ (Comparison.injectivityFamily A C f) ⟨Comparison.closeInjection A C f (injection A C f z)⟩ :=
  closeInjection_eval ρ A C f hg ha hc he _ (injection_eval ρ A C f z hg ha hc he ht)
end Examples.SheafFiniteEmbedding.Evaluation

noncomputable section
namespace Examples.SheafFiniteEmbedding.Normalization
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ Δ : Context}
variable (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A (SmoothOpenSite.finiteType n) e))
def pulledWitness (σ : Δ ⟶ Γ) :
    SplitSheaf.Tm (embeddingFamily (SplitSheaf.tySub A σ) (SmoothOpenSite.finiteType (SplitSheaf.tmSub n σ))
      (SplitSheaf.tmSub e (SplitSheaf.lift A σ))) :=
  SplitSheaf.transport (Comparison.embeddingFamily_sub A (SmoothOpenSite.finiteType n) e σ) (SplitSheaf.tmSub b σ)

theorem forward_index : (normalizationIso A n e b).hom ≫ SheafFiniteNormalization.indexMap A n e =
    SplitSheaf.pair (SmoothOpenSite.finiteType n) (SplitSheaf.p A) e :=
  SheafFiniteNormalization.forward_index A n e (injection A (SmoothOpenSite.finiteType n) e b)
theorem forward_over : (normalizationIso A n e b).hom ≫ SplitSheaf.p (SheafFiniteNormalization.domain A n e) = SplitSheaf.p A :=
  SheafFiniteNormalization.forward_projection A n e (injection A (SmoothOpenSite.finiteType n) e b)
theorem reverse_over : (normalizationIso A n e b).inv ≫ SplitSheaf.p A = SplitSheaf.p (SheafFiniteNormalization.domain A n e) :=
  SheafFiniteNormalization.reverse_projection A n e (injection A (SmoothOpenSite.finiteType n) e b)

theorem forward_sub (σ : Δ ⟶ Γ) :
    (normalizationIso (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) (pulledWitness A n e b σ)).hom ≫
      SheafFiniteNormalization.domainMap A n e σ = SplitSheaf.lift A σ ≫ (normalizationIso A n e b).hom :=
  SheafFiniteNormalization.forward_sub A n e (injection A (SmoothOpenSite.finiteType n) e b) σ
    (injection _ _ _ (pulledWitness A n e b σ))

theorem reverse_sub (σ : Δ ⟶ Γ) :
    (normalizationIso (SplitSheaf.tySub A σ) (SplitSheaf.tmSub n σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) (pulledWitness A n e b σ)).inv ≫
      SplitSheaf.lift A σ = SheafFiniteNormalization.domainMap A n e σ ≫ (normalizationIso A n e b).inv :=
  SheafFiniteNormalization.reverse_sub A n e (injection A (SmoothOpenSite.finiteType n) e b) σ
    (injection _ _ _ (pulledWitness A n e b σ))

theorem cover_localImage {X : Context} (q : SplitSheaf.extension A ⟶ X) :
    SheafImage.localImage ⊤ ((normalizationIso A n e b).inv ≫ q) = SheafImage.localImage ⊤ q :=
  SheafFiniteNormalization.normalizedCover_localImage A n e (injection A (SmoothOpenSite.finiteType n) e b) q

theorem cover_recovery {X : Context} (q : SplitSheaf.extension A ⟶ X) :
    (normalizationIso A n e b).hom ≫ (normalizationIso A n e b).inv ≫ q = q := by simp
end Examples.SheafFiniteEmbedding.Normalization

/-! The inverse comparison in the set-valued sheaf model. -/
noncomputable section
namespace Examples.SheafFiniteEmbedding.Comparison
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ : Context}

def contractibleOfProposition (A : SplitSheaf.Ty Γ) (hA : SplitSheaf.IsProposition A)
    (c : SplitSheaf.Tm A) : SplitSheaf.Tm (contractibility A) where
  val z := ⟨c.val z, (SplitSheafPi.unlam A (SplitSheaf.propositionWitness A hA)).val
    ((SplitSheaf.extension A).obj.elementsMk z.obj ⟨z.val,c.val z⟩)⟩
  natural {_x} {y} _f := (contractibility_proposition A hA y).elim _ _

def pathFiberCenter (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e)) :
    SplitSheaf.Tm (mapFiber (SplitSheaf.duplicateBody A) (SheafFiniteFiber.imageRelation A C e) (pathAction A C e)) where
  val z := ⟨d.val z, ⟨⟨by apply ULift.ext; apply PLift.ext; apply Subsingleton.elim⟩⟩⟩
  natural {_x} {y} _f := (mapFiber_proposition _ _ _ (SplitSheaf.identityType_proposition _ _ _) y).elim _ _

def embeddingOfInjection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e)) :
    SplitSheaf.Tm (embeddingFamily A C e) :=
  SplitSheafPi.lam A (SplitSheafPi.lam (SplitSheaf.duplicate A)
    (SplitSheafPi.lam (SheafFiniteFiber.imageRelation A C e)
      (contractibleOfProposition _ (mapFiber_proposition _ _ _ (SplitSheaf.identityType_proposition _ _ _))
        (pathFiberCenter A C e d))))

theorem injection_embedding (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A C e)) :
    injection A C e (embeddingOfInjection A C e d) = d := by
  ext z
  apply ULift.ext
  apply PLift.ext
  apply Subsingleton.elim

theorem embedding_injection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A C e)) :
    embeddingOfInjection A C e (injection A C e b) = b :=
  (SplitSheaf.proposition_terms _ (embeddingFamily_proposition A C e)).elim _ _
end Examples.SheafFiniteEmbedding.Comparison

namespace Examples.SheafFiniteEmbedding.Comparison
open CategoryTheory SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ Δ : Context}

def reverseSection (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.Tm (SplitSheaf.tySub (embeddingFamily A C e) (SplitSheaf.p (injectivityFamily A C e))) :=
  SplitSheaf.transport (embeddingFamily_sub A C e (SplitSheaf.p (injectivityFamily A C e))).symm
    (embeddingOfInjection _ _ _ (openInjection _ _ _
      (SplitSheaf.transport (injectivityFamily_sub A C e (SplitSheaf.p (injectivityFamily A C e)))
        (SplitSheaf.q (injectivityFamily A C e)))))

def reverseMap (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.extension (injectivityFamily A C e) ⟶ SplitSheaf.extension (embeddingFamily A C e) :=
  SplitSheaf.pair (embeddingFamily A C e) (SplitSheaf.p (injectivityFamily A C e)) (reverseSection A C e)

theorem reverseMap_over (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    reverseMap A C e ≫ SplitSheaf.p (embeddingFamily A C e) = SplitSheaf.p (injectivityFamily A C e) :=
  SplitSheaf.pair_p _ _ _

theorem comparison_reverse (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    comparisonMap A C e ≫ reverseMap A C e = 𝟙 _ :=
  maps_ext _ (embeddingFamily_proposition A C e) _ _ (by
    rw [Category.assoc, reverseMap_over, comparisonMap_over, Category.id_comp])

theorem reverse_comparison (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    reverseMap A C e ≫ comparisonMap A C e = 𝟙 _ :=
  maps_ext _ (injectivityFamily_proposition A C e) _ _ (by
    rw [Category.assoc, comparisonMap_over, reverseMap_over, Category.id_comp])

def comparisonIso (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) :
    SplitSheaf.extension (embeddingFamily A C e) ≅ SplitSheaf.extension (injectivityFamily A C e) where
  hom := comparisonMap A C e
  inv := reverseMap A C e
  hom_inv_id := comparison_reverse A C e
  inv_hom_id := reverse_comparison A C e

theorem reverseMap_sub (A C : SplitSheaf.Ty Γ)
    (e : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A))) (σ : Δ ⟶ Γ) :
    reverseMap (SplitSheaf.tySub A σ) (SplitSheaf.tySub C σ) (SplitSheaf.tmSub e (SplitSheaf.lift A σ)) ≫ embeddingMap A C e σ =
      injectivityMap A C e σ ≫ reverseMap A C e := by
  apply maps_ext _ (embeddingFamily_proposition A C e)
  rw [Category.assoc, embeddingMap_over, ← Category.assoc, reverseMap_over,
    Category.assoc, reverseMap_over, injectivityMap_over]
end Examples.SheafFiniteEmbedding.Comparison

noncomputable section
namespace Examples.SheafFiniteEmbedding.FiniteEvaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)}
variable (ρ : V → Value SmoothOpenSite.finiteModel.toStructuralModel)
variable {g a c e t : Finite.Expression V} {Γ : Context}
theorem embeddingTerm_eval
    (A C : SplitSheaf.Ty Γ) (f : SplitSheaf.Tm (SplitSheaf.tySub C (SplitSheaf.p A)))
    (b : SplitSheaf.Tm (embeddingFamily A C f))
    (hg : g.eval model.toAlgebra ρ = .context Γ)
    (ha : a.eval model.toAlgebra ρ = .family Γ A)
    (hc : c.eval model.toAlgebra ρ = .family Γ C)
    (he : e.eval model.toAlgebra ρ = .term (SplitSheaf.extension A) (SplitSheaf.tySub C (SplitSheaf.p A)) ⟨f⟩)
    (ht : Finite.Fiber.Tm (Ω := Ω) g (Finite.Embedding.isEmbedding g a c e) t)
    (hΩ : ∀ q ∈ Ω, q.Eval model.toAlgebra ρ) :
    t.eval model.toAlgebra ρ = .term Γ (embeddingFamily A C f) ⟨b⟩ := by
  have hs := ht.sound model ρ hΩ
  change ∃ G B v, g.eval model.toAlgebra ρ = .context G ∧
    (Finite.Embedding.isEmbedding g a c e).eval model.toAlgebra ρ = .family G B ∧
    t.eval model.toAlgebra ρ = .term G B v at hs
  rcases hs with ⟨G,B,v,hG,hB,hv⟩
  have eG := Value.context.inj (hG.symm.trans hg)
  subst G
  have eB := eq_of_heq (Value.family.inj (hB.symm.trans (embedding_eval ρ A C f hg ha hc he))).2
  subst B
  rw [hv]
  apply congrArg (Value.term _ _)
  apply ULift.ext
  exact (SplitSheaf.proposition_terms _ (embeddingFamily_proposition A C f)).elim _ _
end Examples.SheafFiniteEmbedding.FiniteEvaluation

noncomputable section
namespace Examples.SheafFiniteEmbedding.ConverseEvaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ : Context} (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A (SmoothOpenSite.finiteType n) e))

theorem finite_eval :
    (Finite.Syntax.fiber (.var 2 : Finite.Expression (Fin 5))).eval FiniteEvaluation.model.toAlgebra
      (SheafFiniteNormalization.environment A n e d) = .family Γ (SmoothOpenSite.finiteType n) :=
  FiniteEvaluation.Normalization.finite_eval A n e (Comparison.embeddingOfInjection A _ e d)

/-- Identify a derived source embedding term in the original four-input environment. -/
theorem of_derivation {t : Finite.Expression (Fin 5)}
    (ht : Derivation Finite.Reindexing.theory (List.ofFn SheafFiniteNormalization.premises)
      (Finite.Syntax.term (.var 0)
        (Finite.Embedding.isEmbedding (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3)) t)) :
    t.eval FiniteEvaluation.model.toAlgebra (SheafFiniteNormalization.environment A n e d) =
      .term Γ (embeddingFamily A (SmoothOpenSite.finiteType n) e)
        ⟨Comparison.embeddingOfInjection A _ e d⟩ :=
  FiniteEvaluation.embeddingTerm_eval _ A _ e (Comparison.embeddingOfInjection A _ e d)
    rfl rfl (finite_eval A n e d) rfl ht (SheafFiniteNormalization.environment_valid A n e d)
end Examples.SheafFiniteEmbedding.ConverseEvaluation

namespace Examples.SheafFiniteEmbedding.ConverseEvaluation
open CategoryTheory SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
private def sourceHypothesis (i : Fin 4) : Derivation Finite.Reindexing.theory
    (List.ofFn SheafFiniteNormalization.premises) (SheafFiniteNormalization.premises i) :=
  .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- The chosen source embedding constructed uniformly from the four original inputs. -/
def sourceConverse : Σ t : Finite.Expression (Fin 5),
    Derivation Finite.Reindexing.theory (List.ofFn SheafFiniteNormalization.premises)
      (Finite.Syntax.term (.var 0)
        (Finite.Embedding.isEmbedding (.var 0) (.var 1) (Finite.Syntax.fiber (.var 2)) (.var 3)) t) :=
  Finite.Embedding.Converse.fromInjectivity (sourceHypothesis 0) (sourceHypothesis 1) (sourceHypothesis 2) (sourceHypothesis 3)

variable {Γ : Context} (A : SplitSheaf.Ty Γ) (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A (SmoothOpenSite.finiteType n) e))

/-- Evaluate the actual source converse, retaining the chosen semantic inverse. -/
theorem sourceConverse_eval :
    sourceConverse.1.eval FiniteEvaluation.model.toAlgebra (SheafFiniteNormalization.environment A n e d) =
      .term Γ (embeddingFamily A (SmoothOpenSite.finiteType n) e)
        ⟨Comparison.embeddingOfInjection A _ e d⟩ :=
  of_derivation A n e d sourceConverse.2

end Examples.SheafFiniteEmbedding.ConverseEvaluation
