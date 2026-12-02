import SquareKit.SheafGroupoidBundlePoints
import SquareKit.SmoothTorsorAtlas
/-! Ordinary principal neighborhoods regularize every sheaf groupoid bundle.
The local comparison is an isomorphism of bundles at all presentation stages. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace SquareKit.SmoothGroupoidBundleAtlas
open EuclideanOpen SmoothOpenSite SheafGroupoid
variable {H : SheafGroupoid.Operations topology} [H.Laws]
variable {X : Sheaf topology Type} (P : Bundle.Principal H X)
variable (U : Domain) (k : embedding.obj U ⟶ X)

def defining (x : Points U) : SmoothAlgebra.freeAlgebra U.dimension :=
  (principalLift (Bundle.projection P) U k x).defining

theorem covers : Covers U (defining P U k) :=
  principalLift_covers (Bundle.projection P) U k

def localLift (x : Points U) : embedding.obj (subdomain U (defining P U k x)) ⟶ Bundle.total P :=
  (principalLift (Bundle.projection P) U k x).lift

theorem localLift_projection (x : Points U) :
    localLift P U k x ≫ Bundle.projection P =
      embedding.map (subInclusion U (defining P U k x)) ≫ k :=
  (principalLift (Bundle.projection P) U k x).equation

def localObject (x : Points U) : H.Object (embedding.obj (subdomain U (defining P U k x))) :=
  (Bundle.localObject P).restrict H (localLift P U k x)

def regularization (x : Points U) : Bundle.regular H (localObject P U k x) ≅
    Bundle.reindex P (embedding.map (subInclusion U (defining P U k x)) ≫ k) :=
  (Bundle.restriction (localLift P U k x)).mapIso (Bundle.localIso P) ≪≫
    eqToIso (congrArg (Bundle.reindex P) (localLift_projection P U k x))
end SquareKit.SmoothGroupoidBundleAtlas

namespace SquareKit.SheafGroupoid.Bundle
open SmoothOpenSite
variable {H : SheafGroupoid.Operations topology} [H.Laws]
  {X Y : Sheaf topology Type} (P : Principal H X)

/-- A section over any base map gives its regular presentation. -/
def regularizationOfLift (r : Y ⟶ X) (l : Y ⟶ total P)
    (he : l ≫ projection P = r) :
    regular H ((localObject P).restrict H l) ≅ reindex P r :=
  (restriction l).mapIso (localIso P) ≪≫ eqToIso (congrArg (reindex P) he)
end SquareKit.SheafGroupoid.Bundle

namespace SquareKit.ManifoldRealization.ChartFamily.GroupoidBundleAtlas
open CategoryTheory EuclideanOpen SmoothOpenSite SheafGroupoid
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Space n) M]
variable (A : ChartFamily n M) {H : SheafGroupoid.Operations topology} [H.Laws]
  (P : Bundle.Principal H A.realization)

/-- Principal neighborhoods refine the base atlas using sections of this bundle. -/
def defining (i : A.Index) (x : Points (A.charts.domain i)) : SmoothAlgebra.freeAlgebra n :=
  (principalLift (Bundle.projection P) (A.charts.domain i) (A.charts.chart i) x).defining

theorem covers (i : A.Index) : Covers (A.charts.domain i) (defining A P i) :=
  principalLift_covers (Bundle.projection P) (A.charts.domain i) (A.charts.chart i)

def charts : ChartFamily n M := A.subdivision (fun i => Points (A.charts.domain i))
  (defining A P) (covers A P)

def atlas : SmoothRepresentedCover.Atlas A.realization (charts A P).Index :=
  (charts A P).representedAtlas.transport ((charts A P).comparison A)

def localLift (p : (charts A P).Index) :
    embedding.obj ((atlas A P).domain p) ⟶ Bundle.total P :=
  embedding.map (restrictChartDomainIso (A.chart p.1) (defining A P p.1 p.2)).hom ≫
    (principalLift (Bundle.projection P) (A.charts.domain p.1) (A.charts.chart p.1) p.2).lift

theorem localLift_projection (p : (charts A P).Index) :
    localLift A P p ≫ Bundle.projection P = (atlas A P).chart p := by
  rcases p with ⟨i,x⟩
  change (embedding.map (restrictChartDomainIso (A.chart i) (defining A P i x)).hom ≫
    (principalLift (Bundle.projection P) (A.charts.domain i) (A.charts.chart i) x).lift) ≫
      Bundle.projection P = _
  dsimp only [defining]
  rw [Category.assoc, PrincipalLift.equation]
  have h := A.subdivision_chart (fun i => Points (A.charts.domain i))
    (defining A P) (covers A P) ⟨i,x⟩
  simpa only [atlas, charts, defining, SmoothRepresentedCover.Atlas.transport,
    ChartFamily.representedAtlas, ChartFamily.subdivisionMap, Functor.map_comp, Category.assoc] using h.symm

def localObject (p : (charts A P).Index) : H.Object (embedding.obj ((atlas A P).domain p)) :=
  (Bundle.localObject P).restrict H (localLift A P p)

/-- Local regularization is an actual bundle isomorphism, including its action. -/
def regularization (p : (charts A P).Index) :
    @Iso (Bundle.Principal H (embedding.obj ((atlas A P).domain p))) inferInstance
      (Bundle.regular H (localObject (H := H) A P p))
      (Bundle.reindex P ((atlas A P).chart p)) :=
  Bundle.regularizationOfLift P ((atlas A P).chart p) (localLift A P p)
    (localLift_projection A P p)

end SquareKit.ManifoldRealization.ChartFamily.GroupoidBundleAtlas
