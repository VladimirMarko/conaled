import SquareKit.SmoothNativeAnafunctorMapping
import SquareKit.SmoothNativeBibundleTensorInvertibility

/-! Smooth cover spans yield native bibundles through the actual invertible cover and tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor.Comparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (S : Span (m := m) (n := n) G SG H)

abbrev coverOperations := Pullback.operations G SG S.cover S.cover_etale
abbrev coverGeometry := Pullback.geometry G SG S.cover S.cover_etale
abbrev coverBibundle := SheafGroupoid.Bibundle.functorBibundle
  (Pullback.coverTransformation G SG S.cover S.cover_etale)

theorem cover_leftPrincipal : SheafGroupoid.Bibundle.LeftPrincipal (coverBibundle G SG H S) :=
  Pullback.coverBibundle_leftPrincipal G SG S.cover S.cover_etale S.cover_surjective

abbrev inverseCover := SheafGroupoid.Bibundle.opposite (coverBibundle G SG H S) (cover_leftPrincipal G SG H S)
abbrev forwardBibundle := SheafGroupoid.Bibundle.functorBibundle
  (Functor.realizedTransformation (coverGeometry G SG H S) SH S.functor)

/-- The actual sheaf tensor of the inverse cover and the forward functor bibundle. -/
abbrev sheafBibundle := SheafGroupoid.Bibundle.tensor (inverseCover G SG H S) (forwardBibundle G SG H SH S)
abbrev Total := SmoothNativeBibundle.Recovery.Total G SG (sheafBibundle G SG H SH S)
abbrev nativeBibundle := SmoothNativeBibundle.Recovery.bibundle G SG (sheafBibundle G SG H SH S)

/-- Native recovery preserves the complete sheaf bibundle, including both actions. -/
def realizationIso : SmoothNativeBibundle.Realization.toBibundle G SG (nativeBibundle G SG H SH S) ≅
    sheafBibundle G SG H SH S := SmoothNativeBibundle.Recovery.counitIso G SG _

/-- Pulling the span bibundle through its actual cover recovers the forward functor bibundle. -/
def coverCancellation : SheafGroupoid.Bibundle.tensor (coverBibundle G SG H S)
    (sheafBibundle G SG H SH S) ≅ forwardBibundle G SG H SH S :=
  (SheafGroupoid.Bibundle.associator (coverBibundle G SG H S) (inverseCover G SG H S)
    (forwardBibundle G SG H SH S)).symm ≪≫
  SheafGroupoid.Bibundle.tensorIso
    (SheafGroupoid.Bibundle.evaluationIso (coverBibundle G SG H S) (cover_leftPrincipal G SG H S))
    (Iso.refl (forwardBibundle G SG H SH S)) ≪≫
  SheafGroupoid.Bibundle.leftUnitor (forwardBibundle G SG H SH S)

abbrev nativeCover := SmoothNativeBibundle.Recovery.bibundle (coverOperations G SG H S)
  (coverGeometry G SG H S) (coverBibundle G SG H S)
abbrev nativeForward := SmoothNativeBibundle.Recovery.bibundle (coverOperations G SG H S)
  (coverGeometry G SG H S) (forwardBibundle G SG H SH S)

/-- The cover cancellation is realized by an actual smooth biequivariant map of native tensors. -/
def nativeCoverCancellation : SmoothNativeBibundle.Map
    (SmoothNativeBibundle.Tensor.bibundle (coverOperations G SG H S) (coverGeometry G SG H S)
      G SG H SH (nativeCover G SG H S) (nativeBibundle G SG H SH S))
    (nativeForward G SG H SH S) :=
  SmoothNativeBibundle.Map.Realization.fromSheafMap (coverOperations G SG H S) (coverGeometry G SG H S)
    ((SmoothNativeBibundle.Tensor.comparison (coverOperations G SG H S) (coverGeometry G SG H S)
      G SG H SH (nativeCover G SG H S) (nativeBibundle G SG H SH S)).hom ≫
    (SheafGroupoid.Bibundle.tensorIso
      (SmoothNativeBibundle.Recovery.counitIso (coverOperations G SG H S) (coverGeometry G SG H S) _)
      (realizationIso G SG H SH S)).hom ≫
    (coverCancellation G SG H SH S).hom ≫
    (SmoothNativeBibundle.Recovery.counitIso (coverOperations G SG H S) (coverGeometry G SG H S) _).inv)

section Refinement
variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
  [IsManifold (modelWithCorners d) ∞ Y]
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
  (r : Y → S.Carrier) (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
  (comm : ∀ y, S.cover (r y) = q y)

abbrev refinementFunctor := Pullback.refinementFunctor G SG S.cover S.cover_etale q hq r hr comm
abbrev refinementBibundle := SheafGroupoid.Bibundle.functorBibundle
  (Functor.realizedTransformation (Pullback.geometry G SG q hq) (coverGeometry G SG H S)
    (refinementFunctor G SG H S q hq r hr comm))
abbrev refinedCoverBibundle := SheafGroupoid.Bibundle.functorBibundle (Pullback.coverTransformation G SG q hq)
abbrev refinedForwardBibundle := SheafGroupoid.Bibundle.functorBibundle
  (Functor.realizedTransformation (Pullback.geometry G SG q hq) SH
    ((refinementFunctor G SG H S q hq r hr comm).comp S.functor))

/-- The represented cover equation induces the actual composite functor-bibundle comparison. -/
def refinementCoverComparison :
    SheafGroupoid.Bibundle.tensor (refinementBibundle G SG H S q hq r hr comm) (coverBibundle G SG H S) ≅
      refinedCoverBibundle G SG q hq :=
  SheafGroupoid.Bibundle.functorBibundleComp
    (Functor.realizedTransformation (Pullback.geometry G SG q hq) (coverGeometry G SG H S)
      (refinementFunctor G SG H S q hq r hr comm))
    (Pullback.coverTransformation G SG S.cover S.cover_etale) ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (Functor.realizedTransformationComp (Pullback.geometry G SG q hq) (coverGeometry G SG H S)
      (refinementFunctor G SG H S q hq r hr comm) SG (Pullback.projection G SG S.cover S.cover_etale)) ≪≫
  eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
    (Functor.realizedTransformation (Pullback.geometry G SG q hq) SG F))
    (Pullback.refinement_projection G SG S.cover S.cover_etale q hq r hr comm))

def refinementForwardComparison :
    SheafGroupoid.Bibundle.tensor (refinementBibundle G SG H S q hq r hr comm) (forwardBibundle G SG H SH S) ≅
      refinedForwardBibundle G SG H SH S q hq r hr comm :=
  SheafGroupoid.Bibundle.functorBibundleComp
    (Functor.realizedTransformation (Pullback.geometry G SG q hq) (coverGeometry G SG H S)
      (refinementFunctor G SG H S q hq r hr comm))
    (Functor.realizedTransformation (coverGeometry G SG H S) SH S.functor) ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (Functor.realizedTransformationComp (Pullback.geometry G SG q hq) (coverGeometry G SG H S)
      (refinementFunctor G SG H S q hq r hr comm) SH S.functor)

/-- Pulling through any actual refinement recovers the refined forward functor, on all arrows. -/
def refinedCoverCancellation :
    SheafGroupoid.Bibundle.tensor (refinedCoverBibundle G SG q hq) (sheafBibundle G SG H SH S) ≅
      refinedForwardBibundle G SG H SH S q hq r hr comm :=
  SheafGroupoid.Bibundle.tensorIso (refinementCoverComparison G SG H S q hq r hr comm).symm
    (Iso.refl (sheafBibundle G SG H SH S)) ≪≫
  SheafGroupoid.Bibundle.associator (refinementBibundle G SG H S q hq r hr comm)
    (coverBibundle G SG H S) (sheafBibundle G SG H SH S) ≪≫
  SheafGroupoid.Bibundle.tensorIso (Iso.refl (refinementBibundle G SG H S q hq r hr comm))
    (coverCancellation G SG H SH S) ≪≫
  refinementForwardComparison G SG H SH S q hq r hr comm

end Refinement

variable (T : Span (m := m) (n := n) G SG H)
abbrev commonCoverBibundle := refinedCoverBibundle G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)

theorem commonCover_leftPrincipal : SheafGroupoid.Bibundle.LeftPrincipal (commonCoverBibundle G SG H S T) :=
  Pullback.coverBibundle_leftPrincipal G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)
    (Pullback.commonCover_surjective S.cover S.cover_etale T.cover T.cover_etale S.cover_surjective T.cover_surjective)

def commonLeftComparison :
    SheafGroupoid.Bibundle.tensor (commonCoverBibundle G SG H S T) (sheafBibundle G SG H SH S) ≅
    SheafGroupoid.Bibundle.functorBibundle
      (Functor.realizedTransformation
        (Pullback.geometry G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) SH
        (S.commonLeftFunctor G SG H T)) :=
  refinedCoverCancellation G SG H SH S (S.commonCover G SG H T) (S.commonCover_etale G SG H T)
    (fun z => z.val.1) (SmoothEtalePullback.sheets S.cover_etale.contMDiff T.cover_etale).smooth_proj (fun _ => rfl)

def commonRightComparison :
    SheafGroupoid.Bibundle.tensor (commonCoverBibundle G SG H S T) (sheafBibundle G SG H SH T) ≅
    SheafGroupoid.Bibundle.functorBibundle
      (Functor.realizedTransformation
        (Pullback.geometry G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) SH
        (S.commonRightFunctor G SG H T)) :=
  refinedCoverCancellation G SG H SH T (S.commonCover G SG H T) (S.commonCover_etale G SG H T)
    (fun z => z.val.2) (SmoothEtalePullback.model_second_smooth S.cover_etale.contMDiff T.cover_etale)
    (fun z => z.property.symm)

/-- A supplied common-cover transformation acts on the actual pulled-back bibundles. -/
def commonMapIso (α : Transformation G SG H S T) :
    SheafGroupoid.Bibundle.tensor (commonCoverBibundle G SG H S T) (sheafBibundle G SG H SH S) ≅
      SheafGroupoid.Bibundle.tensor (commonCoverBibundle G SG H S T) (sheafBibundle G SG H SH T) :=
  commonLeftComparison G SG H SH S T ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (NaturalTransformation.realizedModificationIso SH
      (Pullback.geometry G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) α) ≪≫
  (commonRightComparison G SG H SH S T).symm

/-- Tensoring with an actual left-principal bibundle is an equivalence on full mapping categories. -/
def tensorLeftEquivalence {L M N : SheafGroupoid.Operations SmoothOpenSite.topology}
    [L.Laws] [M.Laws] [N.Laws] (E : SheafGroupoid.Bibundle L M) (hE : SheafGroupoid.Bibundle.LeftPrincipal E) :
    SheafGroupoid.Bibundle M N ≌ SheafGroupoid.Bibundle L N := by
  let L' : SquareKit.SheafGroupoid SmoothOpenSite.topology := ⟨L,inferInstance⟩
  let M' : SquareKit.SheafGroupoid SmoothOpenSite.topology := ⟨M,inferInstance⟩
  let N' : SquareKit.SheafGroupoid SmoothOpenSite.topology := ⟨N,inferInstance⟩
  let e : L' ⟶ M' := E
  let ei : M' ⟶ L' := SheafGroupoid.Bibundle.opposite E hE
  exact CategoryTheory.Equivalence.mk (Bicategory.precomp N' e) (Bicategory.precomp N' ei)
    ((Bicategory.leftUnitorNatIso M' N').symm ≪≫
      (Bicategory.precomposing M' M' N').mapIso (SheafGroupoid.Bibundle.oppositeEvaluationIso E hE).symm ≪≫
      Bicategory.associatorNatIsoRight ei e N')
    ((Bicategory.associatorNatIsoRight e ei N').symm ≪≫
      (Bicategory.precomposing L' L' N').mapIso (SheafGroupoid.Bibundle.evaluationIso E hE) ≪≫
      Bicategory.leftUnitorNatIso L' N')

private def cancelCoverIso {L M N : SheafGroupoid.Operations SmoothOpenSite.topology}
    [L.Laws] [M.Laws] [N.Laws] (E : SheafGroupoid.Bibundle L M) (hE : SheafGroupoid.Bibundle.LeftPrincipal E)
    {P Q : SheafGroupoid.Bibundle M N}
    (i : SheafGroupoid.Bibundle.tensor E P ≅ SheafGroupoid.Bibundle.tensor E Q) : P ≅ Q :=
  (tensorLeftEquivalence E hE).fullyFaithfulFunctor.preimageIso i

/-- Cancel the proved principal common cover to obtain the actual global bibundle map. -/
def mapIso (α : Transformation G SG H S T) : sheafBibundle G SG H SH S ≅ sheafBibundle G SG H SH T :=
  cancelCoverIso (commonCoverBibundle G SG H S T)
    (commonCover_leftPrincipal G SG H S T)
    (commonMapIso G SG H SH S T α)

/-- The global map recovers precisely the supplied common-cover map. -/
theorem mapIso_pullback (α : Transformation G SG H S T) :
    SheafGroupoid.Bibundle.map (𝟙 (commonCoverBibundle G SG H S T)) (mapIso G SG H SH S T α).hom =
      (commonMapIso G SG H SH S T α).hom :=
  (tensorLeftEquivalence (commonCoverBibundle G SG H S T)
    (commonCover_leftPrincipal G SG H S T)).fullyFaithfulFunctor.map_preimage _

/-- A supplied smooth span transformation yields a smooth biequivariant native bibundle map. -/
def nativeMap (α : Transformation G SG H S T) : SmoothNativeBibundle.Map
    (nativeBibundle G SG H SH S) (nativeBibundle G SG H SH T) :=
  SmoothNativeBibundle.Map.Realization.fromSheafMap G SG
    ((realizationIso G SG H SH S).hom ≫ (mapIso G SG H SH S T α).hom ≫ (realizationIso G SG H SH T).inv)

@[simp] theorem nativeMap_realization (α : Transformation G SG H S T) :
    SmoothNativeBibundle.Map.Realization.toSheafMap G SG (nativeMap G SG H SH S T α) =
      (realizationIso G SG H SH S).hom ≫ (mapIso G SG H SH S T α).hom ≫ (realizationIso G SG H SH T).inv :=
  SmoothNativeBibundle.Map.Realization.toSheafMap_fromSheafMap G SG _

namespace FunctorMapping
variable (f g : SmoothNativeGroupoid.Functor (m := m) (n := n) G H)
abbrev regularized (f : SmoothNativeGroupoid.Functor (m := m) (n := n) G H) :=
  Functor.realizedTransformation SG SH f ≫ SheafGroupoid.Bundle.unit (Realization.operations H SH)

variable (Γ : regularized G SG H SH f ⟶ regularized G SG H SH g)

def regularLiftNatTrans (Y : Sheaf SmoothOpenSite.topology Type) :
    Functor.realizedFunctor SG SH f Y ⟶ Functor.realizedFunctor SG SH g Y :=
  ((SheafGroupoid.Bundle.regularFullyFaithful (Realization.operations H SH) (X := Y)).whiskeringRight
    ((Realization.operations G SG).Object Y)).preimage (Γ.as.app (.mk (Opposite.op Y))).toNatTrans

theorem regularLiftNatTrans_map (Y : Sheaf SmoothOpenSite.topology Type) :
    CategoryTheory.Functor.whiskerRight (regularLiftNatTrans G SG H SH f g Γ Y)
      (SheafGroupoid.Bundle.regularFunctor (Realization.operations H SH)) =
      (Γ.as.app (.mk (Opposite.op Y))).toNatTrans :=
  ((SheafGroupoid.Bundle.regularFullyFaithful (Realization.operations H SH) (X := Y)).whiskeringRight
    ((Realization.operations G SG).Object Y)).map_preimage _

theorem regularLiftApp_map (Y : Sheaf SmoothOpenSite.topology Type) (x : (Realization.operations G SG).Object Y) :
    (SheafGroupoid.Bundle.regularFunctor (Realization.operations H SH)).map
      ((regularLiftNatTrans G SG H SH f g Γ Y).app x) =
      (Γ.as.app (.mk (Opposite.op Y))).toNatTrans.app x :=
  congrArg (fun η => η.app x) (regularLiftNatTrans_map G SG H SH f g Γ Y)

private theorem regularRestrictionMap (L : SheafGroupoid.Operations SmoothOpenSite.topology) [L.Laws]
    {Y Z : Sheaf SmoothOpenSite.topology Type} (r : Z ⟶ Y) {x y : L.Object Y} (a : x ⟶ y) :
    (SheafGroupoid.Bundle.regularFunctor L).map ((L.restriction r).map a) =
      (SheafGroupoid.Bundle.restriction r).map ((SheafGroupoid.Bundle.regularFunctor L).map a) := rfl

theorem regularLiftApp_restrict {Y Z : Sheaf SmoothOpenSite.topology Type} (r : Z ⟶ Y)
    (x : (Realization.operations G SG).Object Y) :
    (regularLiftNatTrans G SG H SH f g Γ Z).app (((Realization.operations G SG).restriction r).obj x) =
      ((Realization.operations H SH).restriction r).map ((regularLiftNatTrans G SG H SH f g Γ Y).app x) := by
  apply (SheafGroupoid.Bundle.regularFullyFaithful (Realization.operations H SH)).map_injective
  rw [regularRestrictionMap,regularLiftApp_map,regularLiftApp_map]
  have hh := StackDescentTransformation.modification_naturality Γ.as r x
  dsimp [StackDescentTransformation.comparison,regularized,Functor.realizedTransformation,
    SheafGroupoid.Bundle.unit,SheafGroupoid.Operations.pseudofunctor,SheafGroupoid.Operations.functor,
    SheafGroupoid.Bundle.pseudofunctor,SheafGroupoid.Bundle.functor,
    CategoryTheory.Functor.toPseudofunctor',pseudofunctorOfIsLocallyDiscrete,Quiver.Hom.toLoc] at hh
  simpa using hh

/-- Full faithfulness of the actual regular bundle unit recovers restriction-coherent modifications. -/
def regularLiftModification : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g where
  as.app Y := Cat.Hom₂.ofNatTrans (regularLiftNatTrans G SG H SH f g Γ Y.as.unop)
  as.naturality r := by
    rcases r with ⟨r⟩
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    dsimp [Functor.realizedTransformation,SheafGroupoid.Operations.pseudofunctor,SheafGroupoid.Operations.functor,
      CategoryTheory.Functor.toPseudofunctor',pseudofunctorOfIsLocallyDiscrete]
    simp only [Category.id_comp,Category.comp_id]
    exact regularLiftApp_restrict G SG H SH f g Γ r.unop x

def regularPostModification
    (Δ : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g) :
    regularized G SG H SH f ⟶ regularized G SG H SH g :=
  (Bicategory.postcomp (Realization.operations G SG).pseudofunctor
    (SheafGroupoid.Bundle.unit (Realization.operations H SH))).map Δ

@[simp] theorem regularPost_regularLift :
    regularPostModification G SG H SH f g (regularLiftModification G SG H SH f g Γ) = Γ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  exact regularLiftNatTrans_map G SG H SH f g Γ Y.as.unop

@[simp] theorem regularLift_regularPost
    (Δ : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g) :
    regularLiftModification G SG H SH f g (regularPostModification G SG H SH f g Δ) = Δ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  exact ((SheafGroupoid.Bundle.regularFullyFaithful (Realization.operations H SH) (X := Y.as.unop)).whiskeringRight
    ((Realization.operations G SG).Object Y.as.unop)).preimage_map (Δ.as.app Y).toNatTrans

/-- Postcomposition with the actual regular-bundle unit preserves and recovers every modification. -/
def regularModificationEquiv :
    (Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g) ≃
      (regularized G SG H SH f ⟶ regularized G SG H SH g) where
  toFun := regularPostModification G SG H SH f g
  invFun := regularLiftModification G SG H SH f g
  left_inv := regularLift_regularPost G SG H SH f g
  right_inv := regularPost_regularLift G SG H SH f g

/-- Every functor-bibundle map uniquely recovers a smooth native natural transformation. -/
def functorBibundleHomEquiv : NaturalTransformation f g ≃
    (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation SG SH f) ⟶
      SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation SG SH g)) :=
  (NaturalTransformation.modificationEquiv SH SG).trans
    ((regularModificationEquiv G SG H SH f g).trans
      SheafGroupoid.Bibundle.sourceEquivalence.symm.fullyFaithfulFunctor.homEquiv)

theorem functorBibundleHomEquiv_apply (α : NaturalTransformation f g) :
    functorBibundleHomEquiv G SG H SH f g α =
      (SheafGroupoid.Bibundle.functorBibundleModification
        (NaturalTransformation.realizedModificationIso SH SG α)).hom := rfl

end FunctorMapping

/-- The full common-cover mapping set is recovered from arbitrary global sheaf bibundle maps. -/
def sheafHomEquiv : Transformation G SG H S T ≃
    (sheafBibundle G SG H SH S ⟶ sheafBibundle G SG H SH T) :=
  (FunctorMapping.functorBibundleHomEquiv
    (Pullback.operations G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T))
    (Pullback.geometry G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) H SH
    (S.commonLeftFunctor G SG H T) (S.commonRightFunctor G SG H T)).trans
    ((Iso.homCongr (commonLeftComparison G SG H SH S T).symm (commonRightComparison G SG H SH S T).symm).trans
      (tensorLeftEquivalence (commonCoverBibundle G SG H S T)
        (commonCover_leftPrincipal G SG H S T)).fullyFaithfulFunctor.homEquiv.symm)

@[simp] theorem sheafHomEquiv_apply (α : Transformation G SG H S T) :
    sheafHomEquiv G SG H SH S T α = (mapIso G SG H SH S T α).hom := rfl

/-- All smooth biequivariant maps uniquely recover smooth common-cover transformations. -/
def nativeHomEquiv : Transformation G SG H S T ≃
    SmoothNativeBibundle.Map (nativeBibundle G SG H SH S) (nativeBibundle G SG H SH T) :=
  (sheafHomEquiv G SG H SH S T).trans
    ((Iso.homCongr (realizationIso G SG H SH S).symm (realizationIso G SG H SH T).symm).trans
      (SmoothNativeBibundle.Map.Realization.homEquiv G SG).symm)

@[simp] theorem nativeHomEquiv_apply (α : Transformation G SG H S T) :
    nativeHomEquiv G SG H SH S T α = nativeMap G SG H SH S T α := rfl

theorem nativeMap_injective : Function.Injective (nativeMap G SG H SH S T) :=
  (nativeHomEquiv G SG H SH S T).injective

@[simp] theorem recover_nativeMap (α : Transformation G SG H S T) :
    (nativeHomEquiv G SG H SH S T).symm (nativeMap G SG H SH S T α) = α :=
  (nativeHomEquiv G SG H SH S T).symm_apply_apply α

@[simp] theorem nativeMap_recover (k : SmoothNativeBibundle.Map
    (nativeBibundle G SG H SH S) (nativeBibundle G SG H SH T)) :
    nativeMap G SG H SH S T ((nativeHomEquiv G SG H SH S T).symm k) = k :=
  (nativeHomEquiv G SG H SH S T).apply_symm_apply k

end SquareKit.SmoothNativeAnafunctor.Comparison
