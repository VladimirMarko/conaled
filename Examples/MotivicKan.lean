import Applications.Geometry.MotivicKan
import Examples.MotivicInterval

/-! Public clients of ordinary geometric Kan extension, at a free coefficient universe. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Motivic
namespace Examples.MotivicKan
universe u v
variable {S T U V : Scheme.{u}}

/-- Existence is supplied by the construction, for every costructured-arrow fiber. -/
example (f : T ⟶ S) (F : Interval.Presheaf.{u,v} S) (Y : (SmoothSite T)ᵒᵖ) :
    HasColimit (SquareKit.SimplicialPresheaf.Kan.fiberDiagram (SmoothSite.baseChange f) F Y) :=
  SquareKit.SimplicialPresheaf.Kan.fiber_colimit_exists (SmoothSite.baseChange f) F Y

/-- The evaluated left adjoint is that actual pointwise colimit. -/
example (f : T ⟶ S) (F : Interval.Presheaf.{u,v} S) (Y : (SmoothSite T)ᵒᵖ) :
    ((Kan.left f).obj F).obj Y ≅
      colimit (SquareKit.SimplicialPresheaf.Kan.fiberDiagram (SmoothSite.baseChange f) F Y) :=
  SquareKit.SimplicialPresheaf.Kan.pointwiseIso (SmoothSite.baseChange f) F Y

/-- Fiber generators agree with the public unit, including their costructured-arrow map. -/
example (f : T ⟶ S) (F : Interval.Presheaf.{u,v} S) (Y : (SmoothSite T)ᵒᵖ)
    (j : CostructuredArrow (SmoothSite.baseChange f).op Y) :
    colimit.ι (SquareKit.SimplicialPresheaf.Kan.fiberDiagram (SmoothSite.baseChange f) F Y) j ≫
      (SquareKit.SimplicialPresheaf.Kan.pointwiseIso (SmoothSite.baseChange f) F Y).inv =
    (SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f) F).app j.left ≫
      ((Kan.left f).obj F).map j.hom :=
  SquareKit.SimplicialPresheaf.Kan.pointwiseIso_ι (SmoothSite.baseChange f) F Y j

/-- Neither the represented object nor its base needs an affine presentation. -/
theorem generic_contraction (f : T ⟶ S) (X : SmoothSite S) :
    Kan.contraction.{u,v} f X =
      (Kan.parameterIso f X).hom ≫ Interval.geometricContraction ((SmoothSite.baseChange f).obj X) :=
  Kan.contraction_recovery f X

/-- Every test scheme observes the multiplication of its pulled-back global sections. -/
theorem generic_sections (f : T ⟶ S) (X Y : SmoothSite S) (a : Y ⟶ X)
    (b t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    (((Kan.contraction.{u,v} f X).app (op ((SmoothSite.baseChange f).obj Y))).app n)
      ((((SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f)
        (SquareKit.SimplicialPresheaf.repr (RelativeAffineLine.productObject X) ⊗
          Interval.I.{u,v} S)).app (op Y)).app n)
        (ULift.up (Interval.productLift a ((Interval.pointEquiv Y).symm b)),
          ULift.up ((Interval.pointEquiv Y).symm t))) =
    ULift.up (Interval.productLift ((SmoothSite.baseChange f).map a)
      ((Interval.pointEquiv _).symm ((pullback.fst Y.hom f).appTop b *
        (pullback.fst Y.hom f).appTop t))) :=
  Kan.contraction_sections f X Y a b t n

/-- The field inclusion induces the actual left adjoint from real to complex presheaves. -/
def complexInterval :
    (Kan.left.{0,v} MotivicInterval.complexBase).obj (Interval.I (Spec (CommRingCat.of ℝ))) ≅
      Interval.I (Spec (CommRingCat.of ℂ)) :=
  Kan.intervalIso MotivicInterval.complexBase

/-- Whole-transformation recovery survives specialization to a general smooth real X. -/
theorem complex_contraction (X : SmoothSite (Spec (CommRingCat.of ℝ))) :
    Kan.contraction.{0,v} MotivicInterval.complexBase X =
      (Kan.parameterIso MotivicInterval.complexBase X).hom ≫
        Interval.geometricContraction ((SmoothSite.baseChange MotivicInterval.complexBase).obj X) :=
  Kan.contraction_recovery MotivicInterval.complexBase X

/-- Coherence uses M0's chosen pullbacks, including the reassociation comparison. -/
example (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (F : Interval.Presheaf.{u,v} S) :
    (Kan.compIso (g ≫ f) h).hom.app F ≫ (Kan.left h).map ((Kan.compIso f g).hom.app F) =
      (Kan.congrIso (Category.assoc h g f).symm).hom.app F ≫
        (Kan.compIso f (h ≫ g)).hom.app F ≫ (Kan.compIso g h).hom.app ((Kan.left f).obj F) :=
  Kan.triple f g h F

/-- Empty-base presheaves have the same identity comparison; no distinct-endpoint premise appears. -/
example (F : Interval.Presheaf.{u,v} (⊥_ Scheme.{u})) :
    (Kan.left (𝟙 (⊥_ Scheme.{u}))).obj F ≅ F :=
  (Kan.idIso (⊥_ Scheme.{u})).app F

/-- Geometric callers can extend arbitrary maps out of a transported coproduct. -/
example (f : T ⟶ S) (F G : Interval.Presheaf.{u,v} S) (H : Interval.Presheaf.{u,v} T)
    (a : (Kan.left f).obj F ⟶ H) (b : (Kan.left f).obj G ⟶ H) :
    (Kan.left f).map coprod.inl ≫
      SquareKit.SimplicialPresheaf.Kan.coprodDesc (SmoothSite.baseChange f) a b = a :=
  SquareKit.SimplicialPresheaf.Kan.coprodDesc_inl (SmoothSite.baseChange f) a b
end Examples.MotivicKan
