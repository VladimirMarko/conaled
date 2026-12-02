import Applications.AlgebraicGeometry.ProjectiveLineFunctions
import Applications.AlgebraicGeometry.SchemeSite
import SquareKit.SheafCompiler

/-! The projective-line swap as a sheaf amalgamation and a supported source interpretation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace OrdinaryProjectiveLine
open CategoryTheory Limits AlgebraicGeometry Opposite
open OrdinarySchemeSite SquareKit
universe u
variable (R : Type u) [CommRing R]

abbrev chartObject : Over (base R) := Over.mk (affineToBase R)
def chartOver (i : Bool) : chartObject R ⟶ overBase R :=
  Over.homMk (chart R i) (by cases i <;> simp [chart])
abbrev ChartIndex := ULift.{u+1} Bool
abbrev chartLift (_i : ChartIndex.{u}) : OrdinarySchemeSite.Site (base R) :=
  (ULiftHom.up : Over (base R) ⥤ OrdinarySchemeSite.Site (base R)).obj (chartObject R)
abbrev projectiveLift : OrdinarySchemeSite.Site (base R) :=
  (ULiftHom.up : Over (base R) ⥤ OrdinarySchemeSite.Site (base R)).obj (overBase R)
abbrev chartLiftMap (i : ChartIndex.{u}) : chartLift R i ⟶ projectiveLift R :=
  (ULiftHom.up : Over (base R) ⥤ OrdinarySchemeSite.Site (base R)).map (chartOver R i.down)

theorem chart_cover_over :
    Sieve.ofArrows (fun _ : ChartIndex.{u} => chartObject R) (fun i => chartOver R i.down) ∈
      (Scheme.zariskiTopology.over (base R)) (overBase R) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Scheme.zariskiTopology.superset_covering _ (chartCover R).mem_grothendieckTopology
  rintro V f ⟨W, a, b, ⟨i⟩, hab⟩
  exact ⟨_, a, _, ⟨ULift.up i⟩, hab⟩

theorem chart_cover_lift : Sieve.ofArrows (chartLift R) (chartLiftMap R) ∈
    topology (base R) (projectiveLift R) :=
  lift_cover (base R) _ (chart_cover_over R)

abbrev represented : Ambient (base R) := representable (base R) (overBase R)
abbrev representedChart : Ambient (base R) := representable (base R) (chartObject R)
def representedSwap : represented R ⟶ represented R := (embedding (base R)).map (swapOver R)
def representedChartMap (i : ChartIndex.{u}) : representedChart R ⟶ represented R :=
  (embedding (base R)).map (chartOver R i.down)

theorem represented_chart_cover : SheafFamilyCover.JointlyLocallySurjective (representedChartMap R) :=
  represented_cover (base R) _ (chart_cover_over R)
theorem sheafified_chart_cover : SheafFamilyCover.JointlyLocallySurjective
    (fun i : ChartIndex.{u} => (sheafifiedEmbedding (base R)).map (chartOver R i.down)) :=
  sheafified_cover (base R) _ (chart_cover_over R)

@[simp] theorem chart_swap_over (i : Bool) : chartOver R i ≫ swapOver R = chartOver R (!i) := by
  apply Over.OverMorphism.ext
  cases i <;> simp [chartOver, chart, swapOver]

/-- The local family is defined directly by the opposite chart inclusion. -/
def swapLocal (i : ChartIndex.{u}) : (represented R).obj.obj (op (chartLift R i)) :=
  (ULiftHom.up : Over (base R) ⥤ OrdinarySchemeSite.Site (base R)).map (chartOver R (!i.down))

theorem swapLocal_compatible : Presieve.Arrows.Compatible (represented R).obj
    (chartLiftMap R) (swapLocal R) := by
  intro i j V gi gj h
  change gi ≫ ULift.up (chartOver R (!i.down)) = gj ≫ ULift.up (chartOver R (!j.down))
  apply ULift.ext
  change gi.down ≫ chartOver R (!i.down) = gj.down ≫ chartOver R (!j.down)
  rw [← chart_swap_over, ← chart_swap_over, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun k => k ≫ swapOver R) (congrArg ULift.down h)

/-- Existence and uniqueness are obtained from the sheaf condition itself. -/
theorem swap_amalgamation : ∃! t : (represented R).obj.obj (op (projectiveLift R)),
    ∀ i, (represented R).obj.map (chartLiftMap R i).op t = swapLocal R i := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp (represented R).property
  have hcov := hs.isSheafFor _ (chart_cover_lift R)
  exact ((Presieve.isSheafFor_arrows_iff _ _).mp hcov) (swapLocal R) (swapLocal_compatible R)

def gluedSwap : (represented R).obj.obj (op (projectiveLift R)) := (swap_amalgamation R).choose
theorem gluedSwap_restrict (i : ChartIndex.{u}) :
    (represented R).obj.map (chartLiftMap R i).op (gluedSwap R) = swapLocal R i :=
  (swap_amalgamation R).choose_spec.1 i

/-- Comparison with the separately constructed scheme-pushout involution. -/
theorem gluedSwap_eq : gluedSwap R = ULift.up (swapOver R) := by
  symm
  apply (swap_amalgamation R).choose_spec.2
  intro i
  change ULift.up (chartOver R i.down ≫ swapOver R) = ULift.up (chartOver R (!i.down))
  rw [chart_swap_over]

theorem gluedSwap_unique (f : overBase R ⟶ overBase R)
    (hf : ∀ i, chartOver R i ≫ f = chartOver R (!i)) : f = swapOver R := by
  have h : (ULift.up f : (represented R).obj.obj (op (projectiveLift R))) = gluedSwap R := by
    apply (swap_amalgamation R).choose_spec.2
    intro i
    change ULift.up (chartOver R i.down ≫ f) = ULift.up (chartOver R (!i.down))
    rw [hf]
  exact ULift.up_injective (h.trans (gluedSwap_eq R))

@[simp, reassoc] theorem representedSwap_square : representedSwap R ≫ representedSwap R = 𝟙 _ := by
  change (embedding (base R)).map (swapOver R) ≫ (embedding (base R)).map (swapOver R) = _
  rw [← Functor.map_comp]
  have h : swapOver R ≫ swapOver R = 𝟙 _ := by apply Over.OverMorphism.ext; exact swap_square R
  rw [h, CategoryTheory.Functor.map_id]

theorem representedSwap_ne_id [Nontrivial R] : representedSwap R ≠ 𝟙 _ := by
  intro h
  have hh : swapOver R = 𝟙 _ := (embedding (base R)).map_injective
    (h.trans ((embedding (base R)).map_id _).symm)
  exact swap_ne_id R (congrArg CommaMorphism.left hh)

/-- The actual over-base geometric graph; its target is the relative scheme product. -/
def geometricGraph : overBase R ⟶ overBase R ⨯ overBase R :=
  Limits.prod.lift (swapOver R) (𝟙 _)

def graphProductComparison : representable (base R) (overBase R ⨯ overBase R) ≅
    SheafRelation.product (represented R) (represented R) :=
  OrdinarySchemeSite.productComparison _ _ _ ≪≫ (SheafRelation.productIso _ _).symm

/-- Interpretation of the generic open iteration term at the global swap. -/
def sourceGraph : represented R ⟶ SheafRelation.product (represented R) (represented R) :=
  SheafCompiler.iteration (SheafCompiler.name (representedSwap R) (represented R)) (𝟙 _)

theorem sourceGraph_eq : sourceGraph R = SheafRelation.lift (representedSwap R) (𝟙 _) := by
  simp only [sourceGraph, SheafCompiler.iteration_name, Category.id_comp, representedSwap_square]

theorem geometricGraph_interpretation :
    (embedding (base R)).map (geometricGraph R) ≫ (graphProductComparison R).hom = sourceGraph R := by
  rw [sourceGraph_eq]
  apply (cancel_mono (SheafRelation.productIso (represented R) (represented R)).hom).mp
  simp only [graphProductComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, SheafRelation.productIso_fst, OrdinarySchemeSite.productComparison,
      asIso_hom, prodComparison_fst, ← CategoryTheory.Functor.map_comp, geometricGraph, Limits.prod.lift_fst]
    rfl
  · simp only [Category.assoc, SheafRelation.productIso_snd, OrdinarySchemeSite.productComparison,
      asIso_hom, prodComparison_snd, ← CategoryTheory.Functor.map_comp, geometricGraph, Limits.prod.lift_snd,
      CategoryTheory.Functor.map_id]
    rfl

theorem recover_sourceGraph : recover (base R)
    (sourceGraph R ≫ (graphProductComparison R).inv) = geometricGraph R := by
  rw [← geometricGraph_interpretation, Category.assoc, Iso.hom_inv_id, Category.comp_id, recover_map]

theorem sourceGraph_stage (U : OrdinarySchemeSite.Site (base R)) (x : (represented R).obj.obj (op U)) :
    (sourceGraph R).hom.app (op U) x =
      ((representedSwap R).hom.app (op U) x, x) := by
  rw [sourceGraph_eq]
  rfl

/-- Arbitrary generalized input, proved through the supported source's generic equation. -/
theorem sourceGraph_parameter {X : Ambient (base R)} (x : X ⟶ represented R) :
    SheafCompiler.iteration (SheafCompiler.name (representedSwap R) X) x = x ≫ sourceGraph R := by
  rw [SheafCompiler.iteration_name, representedSwap_square, Category.comp_id, sourceGraph_eq]
  ext U t
  rfl

/-- Restriction holds at every site arrow, not only at the two charts. -/
theorem sourceGraph_restriction {U V : OrdinarySchemeSite.Site (base R)} (f : V ⟶ U)
    (x : (represented R).obj.obj (op U)) :
    (sourceGraph R).hom.app (op V) ((represented R).obj.map f.op x) =
      (SheafRelation.product (represented R) (represented R)).obj.map f.op
        ((sourceGraph R).hom.app (op U) x) :=
  SheafCompiler.restriction_apply (sourceGraph R) f x

theorem sourceGraph_chart (i : ChartIndex.{u}) :
    representedChartMap R i ≫ sourceGraph R =
      SheafRelation.lift ((embedding (base R)).map (chartOver R (!i.down)))
        (representedChartMap R i) := by
  rw [sourceGraph_eq]
  have h : representedChartMap R i ≫ representedSwap R =
      (embedding (base R)).map (chartOver R (!i.down)) := by
    change (embedding (base R)).map _ ≫ (embedding (base R)).map _ = _
    rw [← CategoryTheory.Functor.map_comp, chart_swap_over]
  rw [← h]
  ext U x
  rfl

abbrev torusObject : Over (base R) := Over.mk (overlap₀ R ≫ affineToBase R)
def overlapZeroOver : torusObject R ⟶ chartObject R := Over.homMk (overlap₀ R)
def overlapInfOver : torusObject R ⟶ chartObject R := Over.homMk (overlapInf R) (overlap_base R).symm
theorem overlap_over : overlapZeroOver R ≫ chartOver R false = overlapInfOver R ≫ chartOver R true := by
  apply Over.OverMorphism.ext
  exact overlap_condition R

theorem sourceGraph_overlap :
    (embedding (base R)).map (overlapZeroOver R) ≫ representedChartMap R ⟨false⟩ ≫ sourceGraph R =
      (embedding (base R)).map (overlapInfOver R) ≫ representedChartMap R ⟨true⟩ ≫ sourceGraph R := by
  change (embedding (base R)).map _ ≫ (embedding (base R)).map _ ≫ _ =
    (embedding (base R)).map _ ≫ (embedding (base R)).map _ ≫ _
  rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, overlap_over]

open CategoricalCompiler AmbientCompiler in
/-- Open source substitutions into the projective client retain the independently computed graph. -/
theorem sourceGraph_substitution {Δ : Ctx} (hΔ : SupportedCtx Δ)
    (s : Term.Sub SheafCompiler.NoPrim [.base, .arr .base .base] Δ)
    (hs : ∀ {b} (v : Var [.base, .arr .base .base] b), Admitted (s v))
    (τ : Environment SheafCompiler.terminal SheafCompiler.products SheafCompiler.closed
      (represented R) hΔ (represented R))
    (he : ∀ {b} (v : Var [.base, .arr .base .base] b),
      interpret (SheafCompiler.noMeaning (represented R)) hΔ
        (supported_var v SheafCompiler.iteration_context) (hs v) τ =
      SheafCompiler.iterationEnvironment (SheafCompiler.name (representedSwap R) (represented R)) (𝟙 _) v) :
    interpret (SheafCompiler.noMeaning (represented R)) hΔ (.prod .base .base)
      (SheafCompiler.iterationAdmitted.subst s hs) τ = sourceGraph R :=
  SheafCompiler.iteration_subst hΔ s hs _ _ τ he

def sourceLambda : represented R ⟶
    SheafCompiler.closed.exp (represented R) (SheafRelation.product (represented R) (represented R)) :=
  SheafCompiler.lambdaInterpretation (SheafCompiler.name (representedSwap R) (represented R))

/-- The interpreted source lambda evaluates to the same geometric graph. -/
theorem sourceLambda_evaluation : SheafCompiler.closed.uncurry (sourceLambda R) =
    SheafRelation.snd (represented R) (represented R) ≫ sourceGraph R := by
  rw [sourceLambda, SheafCompiler.lambdaInterpretation_uncurry, ← SheafCompiler.name_parameter]
  exact sourceGraph_parameter R _
end OrdinaryProjectiveLine
