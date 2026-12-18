import Applications.Orbifolds.AtlasProbe
import SquareKit.SheafGroupoidAtlasInvarianceRecovery
import SquareKit.SheafGroupoidBibundleEquivalence

/-! Compare the bibundle of a prolonged refinement with the action quotient. -/
noncomputable section
namespace Orbifolds.AtlasProbe
open CategoryTheory Opposite Bicategory SquareKit SmoothOpenSite SmoothQuotientProbe
open SheafGroupoid SheafGroupoid.Bibundle SheafGroupoid.Bundle.Recovery
open scoped CategoryTheory.Pseudofunctor.StrongTrans
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {H : Type} [Group H] {M U V : Sh}
variable (a : SheafActionQuotient.Action (locallyConstantGroup H) M)
  (p : U ⟶ M) (r : V ⟶ U)

abbrev geometry := SheafGroupoidCompletion.operations (prolong (prolong a)) (Iso.refl _)

abbrev atlas := Chart.canonical (geometry a) (prolongMap (prolongMap p))
  (prolongMap (prolongMap p))

abbrev bridge := atlasBibundle (atlas a (r ≫ p)) (atlas a p) (prolongMap (prolongMap r)) rfl

theorem principal [Presheaf.IsLocallySurjective topology (r ≫ p).hom] :
    LeftPrincipal (bridge a p r) :=
  atlas_leftPrincipal_of_sourceCover _ _ _ _

abbrev recover := atlasToAction (prolong (prolong a)) (Iso.refl _) (atlas a p)

def commute :
    tensorTransformation (bridge a p r) ≫ recover a p ≅ recover a (r ≫ p) :=
  whiskerRightIso (atlasStackComparison (atlas a (r ≫ p)) (atlas a p)
    (prolongMap (prolongMap r)) rfl) (recover a p) ≪≫
    atlasToAction_refinement (prolong (prolong a)) (Iso.refl _)
      (atlas a (r ≫ p)) (atlas a p) (prolongMap (prolongMap r)) rfl

local notation "D" => PresentationGeometry.infinitesimal topology

/-- The cover premise is used precisely in recovery. -/
def families (X : Sh) [Presheaf.IsLocallySurjective topology p.hom] :
    SheafGroupoid.Bundle.Principal (atlas a p).atlasOperations X ≌
      SheafActionQuotient.Object a (SheafRelation.product D (SheafRelation.product D X)) :=
  (atlasActionEquivalence (prolong (prolong a)) (Iso.refl _) (atlas a p) X).trans
    ((equivalence (prolong a) X).trans (equivalence a _))

def transport (X : Sh) [Presheaf.IsLocallySurjective topology p.hom]
    [Presheaf.IsLocallySurjective topology (r ≫ p).hom] :
    StackDescentTransformation.component (tensorTransformation (bridge a p r)) X ⋙
      (families a p X).functor ≅ (families a (r ≫ p) X).functor :=
  Functor.isoWhiskerRight (Cat.Hom.toNatIso
    ((PseudofunctorCoherence.evaluation
      (SheafGroupoid.Bundle.pseudofunctor (atlas a (r ≫ p)).atlasOperations)
      (SheafGroupoidCompletion.completion (prolong (prolong a))) (.mk (op X))).mapIso
        (commute a p r))) (comparison (prolong a) X ⋙ comparison a _)

def identity :
    bridge a p (𝟙 U) ≅ SheafGroupoid.Bibundle.identity (atlas a p).atlasOperations :=
  atlasBibundleUnit _

def chain {W : Sh} (s : W ⟶ V) :
    (bridge a (r ≫ p) s).tensor (bridge a p r) ≅ bridge a p (s ≫ r) :=
  atlasBibundleComp (atlas a (s ≫ r ≫ p)) (atlas a (r ≫ p)) (atlas a p)
    (prolongMap (prolongMap s)) rfl (prolongMap (prolongMap r)) rfl

open SheafActionQuotient.Descent

/-- Glue either presentation on any cover of the thick parameter.
The transition from one gluing to the other is induced by the
comparison on the quotient objects. -/
def onOverlap (X : Sh) [Presheaf.IsLocallySurjective topology p.hom]
    [Presheaf.IsLocallySurjective topology (r ≫ p).hom]
    (A : SplitSheaf.Ty (SheafRelation.product D (SheafRelation.product D X)))
    [Presheaf.IsLocallySurjective topology (SplitSheaf.p A).hom]
    (P : SheafGroupoid.Bundle.Principal (atlas a (r ≫ p)).atlasOperations X) :
    (canonicalDatum A ((families a p X).functor.obj
      ((StackDescentTransformation.component (tensorTransformation (bridge a p r)) X).obj P))).object ≅
    (canonicalDatum A ((families a (r ≫ p) X).functor.obj P)).object :=
  (SheafActionQuotient.Arrow.toIso (canonicalRecovery A _)) ≪≫
    (transport a p r X).app P ≪≫
    (SheafActionQuotient.Arrow.toIso (canonicalRecovery A _)).symm

end Orbifolds.AtlasProbe
