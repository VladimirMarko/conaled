import Applications.Geometry.MotivicInterval
import Mathlib.Basic.Complex.Basic

/-! Generic, real-to-complex, rejection and empty-base clients of the actual interval.
The parameter is the represented algebraic line, not a simplicial homotopy interval. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Motivic
open scoped AlgebraicGeometry
namespace Examples.MotivicInterval
universe u v

/-- There is no affine hypothesis on either the represented object or the test object. -/
theorem genericProductObservation {S : Scheme.{u}} (X Y : SmoothSite S) (x : Y ⟶ X)
    (a t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    (((Interval.geometricContraction.{u,v} X).app (op Y)).app n
      (ULift.up (Interval.productLift x ((Interval.pointEquiv Y).symm a)),
        ULift.up ((Interval.pointEquiv Y).symm t))).down =
      Interval.productLift x ((Interval.pointEquiv Y).symm (a*t)) :=
  Interval.geometricContraction_sections.{u,v} X Y x a t n

/-- The native field inclusion determines the geometric direction Spec C → Spec R. -/
def complexBase : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℝ) :=
  Spec.map (CommRingCat.ofHom Complex.ofRealHom)

/-- This is the generic geometric comparison, specialized to real-to-complex base change. -/
abbrev complexInterval := RelativeAffineLine.baseChangeIso complexBase

/-- The same multiplication transports, with no exceptional-operation assumptions. -/
theorem complexMultiplication :
    RelativeAffineLine.multiply (Spec (CommRingCat.of ℂ)) ≫ RelativeAffineLine.map complexBase =
    RelativeAffineLine.pairMap complexBase ≫ RelativeAffineLine.multiply (Spec (CommRingCat.of ℝ)) :=
  RelativeAffineLine.multiply_naturality complexBase

/-- This consumer also retains a generic real smooth finitely presented X. -/
theorem complexProductContraction (X : SmoothSite (Spec (CommRingCat.of ℝ))) :
    RelativeAffineLine.multiply (pullback X.hom complexBase) ≫
        RelativeAffineLine.map (pullback.fst X.hom complexBase) =
      RelativeAffineLine.pairMap (pullback.fst X.hom complexBase) ≫
        RelativeAffineLine.multiply X.left :=
  RelativeAffineLine.productContraction_baseChange complexBase X

/-- Real global functions distinguish the two native endpoints. -/
theorem realEndpoints :
    RelativeAffineLine.zero (Spec (CommRingCat.of ℝ)) ≠
      RelativeAffineLine.one (Spec (CommRingCat.of ℝ)) :=
  RelativeAffineLine.spec_zero_ne_one _

theorem realProjection : ¬ IsIso (RelativeAffineLine.projection (Spec (CommRingCat.of ℝ))) :=
  RelativeAffineLine.spec_projection_not_isIso _

/-- Fully faithful Yoneda preserves this rejection before localization. -/
theorem realRepresentedProjection :
    ¬ IsIso (SquareKit.SimplicialPresheaf.reprFunctor.{1,0,v}.map
      (Interval.projectionMap (Spec (CommRingCat.of ℝ)))) := by
  apply Interval.represented_projection_not_isIso
  intro e
  have h := congrArg (fun a ↦ (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom a) e
  simpa using h

/-- The empty base still has the constructed interval, and its projection is an iso. -/
example : IsIso (RelativeAffineLine.projection (⊥_ Scheme.{u})) :=
  RelativeAffineLine.empty_projection_isIso _

/-- The same contraction remains valid over the empty base. -/
example (F : Interval.Presheaf.{u,v} (⊥_ Scheme.{u})) :
    Interval.insert (F ⊗ Interval.I.{u,v} _) (Interval.one _) ≫ Interval.contraction F = 𝟙 _ :=
  Interval.contraction_one F
end Examples.MotivicInterval
