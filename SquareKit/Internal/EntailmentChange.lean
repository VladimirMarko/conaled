import SquareKit.Internal.EntailmentClassifier
import SquareKit.Internal.SierpinskiSourceCoherence

/-! Forgetting either proposition and changing the source of an entailment.
The two forgetful lifts retain the original base comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.Entailment
open CategoryTheory Limits Functor GeometricMorphism TwoPropositions
universe u v
variable {B F G H : Type*} [Category B] [Category F] [Category G] [Category H]
  [HasInitial B] [HasFiniteLimits B] [HasStrictInitialObjects B]
  [HasFiniteLimits F] [HasFiniteLimits G] [HasFiniteLimits H]
  (h : GeometricMorphism F B) (f : GeometricMorphism G F) (g : GeometricMorphism H G)

def forgetConclusion : Lift h (projection B) ⥤ Lift h (ArrowGeometry.projection B) where
  obj k := ⟨(extend k).morphism.comp (ArrowTransport.geometric (ArrowGeometry.projection B)),
    k.comparison⟩
  map a := ⟨whiskerLeft (ArrowGeometry.diagonal B).mapArrow (extendMap a).transformation, a.over⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetPremise : Lift h (projection B) ⥤ Lift h (ArrowGeometry.projection B) where
  obj k := lower (extend k)
  map a := lowerMap (extendMap a)
  map_id _ := rfl
  map_comp _ _ := rfl

def premiseComparison :
    forgetConclusion h ⋙ Sierpinski.liftInterpretation h ≅ interpretation h ⋙ premise F :=
  NatIso.ofComponents (fun k => MonoOver.isoMk
    ((extend k).morphism.inverseImage.mapIso
      (Sierpinski.genericImageIso (ArrowGeometry.projection B))) (terminal.hom_ext _ _))
    (by intros; apply Subsingleton.elim)

def conclusionComparison :
    forgetPremise h ⋙ Sierpinski.liftInterpretation h ≅ interpretation h ⋙ conclusion F :=
  Iso.refl _

abbrev pull : Model F ⥤ Model G := (SubterminalChange.pull f).mapArrow

/-- Model evaluation is pullback of the displayed generic pair on the chain. -/
def genericComparison (k : Lift h (projection B)) :
    (interpretation h).obj k ≅ (pull k.morphism).obj (generic (B := B)) :=
  Arrow.isoMk (MonoOver.isoMk (Iso.refl _) (terminal.hom_ext _ _))
    (MonoOver.isoMk (Iso.refl _) (terminal.hom_ext _ _)) (Subsingleton.elim _ _)

def sourceComparison :
    Lift.precompFunctor f ⋙ interpretation (f.comp h) ≅ interpretation h ⋙ pull f :=
  NatIso.ofComponents (fun _ => Arrow.isoMk
    (MonoOver.isoMk (Iso.refl _) (terminal.hom_ext _ _))
    (MonoOver.isoMk (Iso.refl _) (terminal.hom_ext _ _)) (Subsingleton.elim _ _))
    (by intros; apply Subsingleton.elim)

def rebaseComparison {h h' : GeometricMorphism F B} (e : h.inverseImage ≅ h'.inverseImage) :
    Lift.rebaseFunctor (π := projection B) e ⋙ interpretation h' ≅ interpretation h :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; apply Subsingleton.elim)

def pullId : pull (GeometricMorphism.identity F) ≅ 𝟭 _ :=
  (Functor.mapArrowFunctor (MonoOver (⊤_ F)) (MonoOver (⊤_ F))).mapIso SubterminalChange.identity

def pullComp : pull f ⋙ pull g ≅ pull (g.comp f) :=
  (Functor.mapArrowFunctor (MonoOver (⊤_ F)) (MonoOver (⊤_ H))).mapIso
    (SubterminalChange.comp f g)

theorem source_identity (k : Lift h (projection B)) :
    (interpretation h).map (Lift.sourceIdentityIso.hom.app k) =
      (rebaseComparison (h := (GeometricMorphism.identity F).comp h) (h' := h)
        (Functor.rightUnitor h.inverseImage)).hom.app
        (k.precomp (GeometricMorphism.identity F)) ≫
      (sourceComparison h (GeometricMorphism.identity F)).hom.app k ≫
        pullId.hom.app ((interpretation h).obj k) :=
  Subsingleton.elim _ _

theorem source_comp (k : Lift h (projection B)) :
    (interpretation ((g.comp f).comp h)).map ((Lift.sourceCompIso f g).hom.app k) ≫
      (sourceComparison h (g.comp f)).hom.app k =
    (rebaseComparison (h := g.comp (f.comp h)) (h' := (g.comp f).comp h)
      (Functor.associator h.inverseImage f.inverseImage g.inverseImage)).hom.app
        ((k.precomp f).precomp g) ≫
      (sourceComparison (f.comp h) g).hom.app (k.precomp f) ≫
      (pull g).map ((sourceComparison h f).hom.app k) ≫
      (pullComp f g).hom.app ((interpretation h).obj k) :=
  Subsingleton.elim _ _

/- Recover either extension of an old model by the actual one-proposition lift. -/
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (b : GeometricMorphism (Sheaf J (Type (max u v))) B)
    (P : MonoOver (⊤_ (Sheaf J (Type (max u v)))))

private def recover (k : Lift b (ArrowGeometry.projection B))
    (e : (Sierpinski.liftInterpretation b).obj k ≅ P) :
    k ≅ Sierpinski.classified J b P :=
  Sierpinski.reconstructionIso J b k ≪≫ (Sierpinski.classify J b).mapIso e

def recoverDiagonal :
    (forgetPremise b).obj (classified J b ((diagonal _).obj P)) ≅
      Sierpinski.classified J b P := by
  let M := (diagonal _).obj P
  let e := (conclusionComparison b).app (classified J b M)
  let i := (conclusion _).mapIso (modelIso J b M)
  exact recover J b P _ (e ≪≫ i)

def recoverWithTruth :
    (forgetConclusion b).obj (classified J b ((withTruth _).obj P)) ≅
      Sierpinski.classified J b P := by
  let M := (withTruth _).obj P
  let e := (premiseComparison b).app (classified J b M)
  let i := (premise _).mapIso (modelIso J b M)
  exact recover J b P _ (e ≪≫ i)

end SquareKit.Internal.Entailment
