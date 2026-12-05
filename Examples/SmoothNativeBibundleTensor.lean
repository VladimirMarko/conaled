import SquareKit.SmoothNativeBibundleProperness
import SquareKit.SmoothNativeGroupoidProperness
import SquareKit.SmoothNativeAnafunctorBicategory
import SquareKit.SmoothNativeAnafunctorComposition
import SquareKit.SmoothNativeAnafunctorObjectComparison
import SquareKit.SmoothNativeAnafunctorComparisonCoherence
import SquareKit.SheafGroupoidBibundlePseudofunctor
import SquareKit.SheafGroupoidBibundleStackTensorCoherence
import SquareKit.SheafGroupoidBibundleStackTensorMaps
import SquareKit.SheafGroupoidBibundleFunctorCoherence
import SquareKit.SmoothNativeAnafunctorComparison
import SquareKit.SmoothNativeAnafunctorMapping
import SquareKit.SmoothNativeAnafunctorDescent
import SquareKit.SmoothNativeBibundleTensorPentagon
import SquareKit.SmoothNativeBibundleTensorUnits
import SquareKit.SmoothNativeBibundleTensorDescent
import SquareKit.SmoothNativeBibundleTensorNaturality
import SquareKit.SmoothNativeBibundleTensorInvertibility
import Examples.SmoothNativeBibundle
import SquareKit.SmoothNativeFunctor
import SquareKit.SmoothNativeGroupoidPullback
import SquareKit.SmoothNativeGroupoidPullbackRealization
import SquareKit.SmoothNativeAnafunctor
import SquareKit.SmoothNativeAnafunctorRefinement
import SquareKit.SmoothNativeNaturalTransformation

/-! Canonical balanced maps for unit and noncommutative native bibundles. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothNativeBibundleTensor
open CategoryTheory
open SquareKit SquareKit.ManifoldRealization
open scoped Manifold ContDiff

abbrev unitOperations := SquareKit.SmoothNativeGroupoid.Unit.operations (Space 1)
abbrev unitGeometry := SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 1) (Space 1)
abbrev unitPair := SmoothNativeBibundle.identity
abbrev unitQuotientMap := SquareKit.SmoothNativeBibundle.Tensor.quotientMap
  unitOperations unitGeometry unitOperations unitGeometry unitOperations unitGeometry unitPair unitPair

example : Function.Surjective unitQuotientMap :=
  SquareKit.SmoothNativeBibundle.Tensor.quotientMap_surjective _ _ _ _ _ _ unitPair unitPair
example : IsLocalDiffeomorph (modelWithCorners 1) (modelWithCorners 1) ∞ unitQuotientMap :=
  SquareKit.SmoothNativeBibundle.Tensor.quotientMap_etale _ _ _ _ _ _ unitPair unitPair

/-- The unit example uses the actual quotient carrier and its smooth projection. -/
example : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
    (_root_.Quotient.mk (SquareKit.SmoothNativeBibundle.Tensor.balancingSetoid
      unitOperations unitGeometry unitOperations unitGeometry unitOperations unitGeometry unitPair unitPair)) :=
  SquareKit.SmoothNativeBibundle.Tensor.quotient_mk_smooth _ _ _ _ _ _ unitPair unitPair

/-- The identity has actual native tensor evaluation maps and their derived inverses. -/
def unitTensorInverse := SquareKit.SmoothNativeBibundle.Tensor.TensorInverse.ofLeftPrincipal
  unitOperations unitGeometry unitOperations unitGeometry unitPair SmoothNativeBibundle.identity_leftPrincipal
example := SquareKit.SmoothNativeBibundle.Tensor.TensorInverse.evaluation_inverse
  unitOperations unitGeometry unitOperations unitGeometry unitPair unitTensorInverse

/-- Cubing has unique left arrows and a surjective anchor, but no smooth tensor inverse. -/
theorem cube_no_tensorInverse : ¬ Nonempty (SquareKit.SmoothNativeBibundle.Tensor.TensorInverse
    unitOperations unitGeometry unitOperations unitGeometry SmoothNativeBibundle.cubeBibundle) :=
  fun h => SmoothNativeBibundle.cube_not_leftPrincipal
    ((SquareKit.SmoothNativeBibundle.Tensor.leftPrincipal_iff_tensorInverse
      unitOperations unitGeometry unitOperations unitGeometry SmoothNativeBibundle.cubeBibundle).mpr h)

abbrev twoOperations := SquareKit.SmoothNativeGroupoid.Unit.operations (Space 2)
abbrev twoGeometry := SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 2) (Space 2)

/-- A nonsurjective first anchor and different nonempty model dimensions remain admitted. -/
example : ContMDiff (modelWithCorners 2) (modelWithCorners 2) ∞
    (_root_.Quotient.mk (SquareKit.SmoothNativeBibundle.Tensor.balancingSetoid
      twoOperations twoGeometry unitOperations unitGeometry unitOperations unitGeometry
      SmoothNativeBibundle.constantAnchor unitPair)) :=
  SquareKit.SmoothNativeBibundle.Tensor.quotient_mk_smooth _ _ _ _ _ _
    SmoothNativeBibundle.constantAnchor unitPair

abbrev constantUnitFunctor := SquareKit.SmoothNativeGroupoid.Functor.betweenUnits (m := 2) (n := 1)
  (fun _ : Space 2 => (0 : Space 1)) contMDiff_const

/-- Composition preservation is checked across independent source and target dimensions. -/
example := SquareKit.SmoothNativeGroupoid.Functor.realization_composition
  twoGeometry unitGeometry constantUnitFunctor

/-- The functor adapter acts at arbitrary sheaf parameters, including nonreduced ones. -/
example (X : CategoryTheory.Sheaf SquareKit.SmoothOpenSite.topology Type)
    (x : (SquareKit.SmoothNativeGroupoid.Realization.operations twoOperations twoGeometry).Object X) :
    ((SquareKit.SmoothNativeGroupoid.Functor.realizedFunctor twoGeometry unitGeometry constantUnitFunctor X).obj x).map =
      CategoryTheory.CategoryStruct.comp x.map (SquareKit.ManifoldRealization.map (n := 2) (m := 1)
        (fun _ : Space 2 => (0 : Space 1)) contMDiff_const) := rfl

abbrev translationFunctor := SquareKit.SmoothNativeGroupoid.Functor.betweenUnits (m := 1) (n := 1)
  (fun x : Space 1 => x - 1) (contMDiff_id.sub contMDiff_const)
example : translationFunctor.obj 0 ≠ (0 : Space 1) := by
  change (0 : Space 1) - 1 ≠ 0
  norm_num

/-- The nonidentity translation cover has its actual smooth pullback groupoid. -/
abbrev translationCoverEtale := SmoothNativeBibundle.shiftMap.toMap.diffeomorph.isLocalDiffeomorph
example := SquareKit.SmoothNativeGroupoid.Pullback.geometry unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale
example := SquareKit.SmoothNativeGroupoid.Pullback.projection_fullyFaithful unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

/-- The cover span accepts the existing nonsurjective anchor across dimensions two and one. -/
example := SquareKit.SmoothNativeAnafunctor.ofBibundle
  twoOperations twoGeometry unitOperations unitGeometry SmoothNativeBibundle.constantAnchor

example (Y : CategoryTheory.Sheaf SquareKit.SmoothOpenSite.topology Type) :=
  SquareKit.SmoothNativeGroupoid.Pullback.realizedProjectionFullyFaithful unitOperations unitGeometry
    SmoothNativeBibundle.shiftMap.toFun translationCoverEtale Y
example := SquareKit.SmoothNativeGroupoid.Pullback.coverBibundle_leftPrincipal unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale SmoothNativeBibundle.shiftMap.toMap.surjective

abbrev identityCoverEtale := (Diffeomorph.refl (modelWithCorners 1) (Space 1) ∞).isLocalDiffeomorph
example := SquareKit.SmoothNativeGroupoid.Pullback.commonCover_surjective
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale (id : Space 1 → Space 1) identityCoverEtale
  SmoothNativeBibundle.shiftMap.toMap.surjective Function.surjective_id
example := SquareKit.SmoothNativeGroupoid.Pullback.tripleDiffeomorph
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale (id : Space 1 → Space 1) identityCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale
example := SquareKit.SmoothNativeGroupoid.Pullback.triple_second_coherence unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale (id : Space 1 → Space 1) identityCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

section Empty
local instance : TopologicalSpace PEmpty := ⊥
local instance (n : ℕ) : ChartedSpace (Space n) PEmpty := ChartedSpace.empty _ _
abbrev emptyOperations := SquareKit.SmoothNativeGroupoid.Unit.operations PEmpty
abbrev emptyGeometry (n : ℕ) := SquareKit.SmoothNativeGroupoid.Unit.geometry (n := n) PEmpty
def emptyP := SquareKit.SmoothNativeBibundle.Unit.ofSmoothMap (m := 2) (n := 1)
  (fun x : PEmpty => x) (fun x => x.elim)
def emptyQ := SquareKit.SmoothNativeBibundle.Unit.ofSmoothMap (m := 1) (n := 0)
  (fun x : PEmpty => x) (fun x => x.elim)
abbrev EmptyQuotient := SquareKit.SmoothNativeBibundle.Tensor.Quotient
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyOperations (emptyGeometry 0) emptyP emptyQ

theorem emptyQuotient_isEmpty : IsEmpty EmptyQuotient :=
  ⟨fun z => _root_.Quotient.inductionOn z (fun x => x.val.1.elim)⟩

example : ContMDiff (modelWithCorners 2) (modelWithCorners 2) ∞
    (_root_.Quotient.mk (SquareKit.SmoothNativeBibundle.Tensor.balancingSetoid
      emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyOperations (emptyGeometry 0) emptyP emptyQ)) :=
  SquareKit.SmoothNativeBibundle.Tensor.quotient_mk_smooth _ _ _ _ _ _ emptyP emptyQ
example := SquareKit.SmoothNativeAnafunctor.ofBibundle
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyP
end Empty

section Noncommutative
open Examples.SmoothNativeGroupoid
local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : MulAction S3 (Space 1) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev s3Pair := SmoothNativeBibundle.s3Identity
abbrev s3QuotientMap := SquareKit.SmoothNativeBibundle.Tensor.quotientMap
  operations geometry operations geometry operations geometry s3Pair s3Pair

example : Function.Surjective s3QuotientMap :=
  SquareKit.SmoothNativeBibundle.Tensor.quotientMap_surjective _ _ _ _ _ _ s3Pair s3Pair
example : IsLocalDiffeomorph (modelWithCorners 1) (modelWithCorners 1) ∞ s3QuotientMap :=
  SquareKit.SmoothNativeBibundle.Tensor.quotientMap_etale _ _ _ _ _ _ s3Pair s3Pair
/-- This equality balances the composite with label h*g, on actual S3 tensor classes. -/
example (e f : SquareKit.SmoothNativeBibundle.Recovery.Total operations geometry
    (SquareKit.SheafGroupoid.Bibundle.identity realized))
    (he : s3Pair.right.anchor e = 0) (hf : s3Pair.right.projection f = 0) :=
  SquareKit.SmoothNativeBibundle.Tensor.quotient_balance operations geometry operations geometry
    operations geometry s3Pair s3Pair e f (operations.comp gArrow hArrow rfl) he hf

example : operations.comp gArrow hArrow rfl ≠ operations.comp hArrow gArrow rfl := composition_order
abbrev S3Total := SquareKit.SmoothNativeBibundle.Recovery.Total operations geometry
  (SquareKit.SheafGroupoid.Bibundle.identity realized)

abbrev s3RightPair := SquareKit.SmoothNativeBibundle.Tensor.rightActionPair
  operations geometry operations geometry operations geometry s3Pair s3Pair

/-- The actual balanced quotient distinguishes the two noncommuting right composites. -/
theorem s3_quotient_orders_distinct (e f : S3Total)
    (he : s3Pair.right.anchor e = s3Pair.right.projection f) (hf : s3Pair.right.anchor f = 0) :
    _root_.Quotient.mk (SquareKit.SmoothNativeBibundle.Tensor.balancingSetoid
      operations geometry operations geometry operations geometry s3Pair s3Pair)
        (s3RightPair e f (operations.comp gArrow hArrow rfl) he hf) ≠
      _root_.Quotient.mk _ (s3RightPair e f (operations.comp hArrow gArrow rfl) he hf) := by
  intro h
  exact composition_order (SquareKit.SmoothNativeBibundle.Tensor.quotient_rightAction_injective
    operations geometry operations geometry operations geometry s3Pair s3Pair e f
    (operations.comp gArrow hArrow rfl) (operations.comp hArrow gArrow rfl) he hf hf h)

open CategoryTheory
abbrev s3TotalIso := SquareKit.SmoothNativeBibundle.Recovery.totalIso operations geometry
  (SquareKit.SheafGroupoid.Bibundle.identity realized)

def s3OriginSection : (SquareKit.SheafGroupoid.Bundle.total
    (SquareKit.SheafGroupoid.Bibundle.identity realized).right).obj.obj realStage :=
  ⟨(pointSection 1 (Space 1) 0,pointSection 1 (Space 1) 0),
    SquareKit.SheafGroupoid.Bundle.regularIdentity realized
      (SquareKit.SheafGroupoid.Bibundle.identityObject realized)
      (SquareKit.SheafGroupoid.Bundle.atSection (H := realized) ⟨pointSection 1 (Space 1) 0⟩)⟩

def s3Origin : S3Total := realSectionEquiv 1 S3Total (s3TotalIso.inv.hom.app realStage s3OriginSection)

theorem s3Origin_total : s3TotalIso.hom.hom.app realStage (pointSection 1 S3Total s3Origin) = s3OriginSection := by
  change (SmoothOpenSite.realSections.mapIso s3TotalIso).toEquiv
    ((realSectionEquiv 1 S3Total).symm ((realSectionEquiv 1 S3Total)
      ((SmoothOpenSite.realSections.mapIso s3TotalIso).toEquiv.symm s3OriginSection))) = _
  erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem s3Origin_projection : s3Pair.right.projection s3Origin = 0 := by
  apply (pointSection 1 (Space 1)).injective
  have h := congrArg (fun f => f.hom.app realStage (pointSection 1 S3Total s3Origin))
    (SquareKit.SmoothNativeBibundle.Recovery.totalIso_projection operations geometry
      (SquareKit.SheafGroupoid.Bibundle.identity realized))
  change (SquareKit.SheafGroupoid.Bundle.projection (SquareKit.SheafGroupoid.Bibundle.identity realized).right).hom.app realStage
    (s3TotalIso.hom.hom.app realStage (pointSection 1 S3Total s3Origin)) = _ at h
  rw [s3Origin_total] at h
  exact (map_pointSection s3Pair.right.projection s3Pair.right.projection_smooth s3Origin).symm.trans h.symm

theorem s3Origin_anchor : s3Pair.right.anchor s3Origin = 0 := by
  apply (pointSection 1 (Space 1)).injective
  have h := congrArg (fun f => f.hom.app realStage (pointSection 1 S3Total s3Origin))
    (SquareKit.SmoothNativeBibundle.Recovery.totalIso_anchor operations geometry
      (SquareKit.SheafGroupoid.Bibundle.identity realized))
  change (SquareKit.SheafGroupoid.Bundle.anchor (SquareKit.SheafGroupoid.Bibundle.identity realized).right).hom.app realStage
    (s3TotalIso.hom.hom.app realStage (pointSection 1 S3Total s3Origin)) = _ at h
  rw [s3Origin_total] at h
  exact (map_pointSection s3Pair.right.anchor s3Pair.right.anchor_smooth s3Origin).symm.trans h.symm

/-- The noncommuting quotient distinction has an explicitly constructed usable input. -/
example := s3_quotient_orders_distinct s3Origin s3Origin
  (s3Origin_anchor.trans s3Origin_projection.symm) s3Origin_anchor
/-- Smooth maps of the noncommutative tensor act on the actual quotient representatives. -/
example (f g : SquareKit.SmoothNativeBibundle.Map s3Pair s3Pair) :
    ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
      (SquareKit.SmoothNativeBibundle.Tensor.quotientMapOf
        operations geometry operations geometry operations geometry s3Pair s3Pair f g) :=
  SquareKit.SmoothNativeBibundle.Tensor.quotientMapOf_smooth _ _ _ _ _ _ s3Pair s3Pair f g

example (f g : SquareKit.SmoothNativeBibundle.Map s3Pair s3Pair) :
    SquareKit.SmoothNativeBibundle.Tensor.quotientMapOf
      operations geometry operations geometry operations geometry s3Pair s3Pair f g
        (_root_.Quotient.mk _ ⟨(s3Origin,s3Origin),s3Origin_anchor.trans s3Origin_projection.symm⟩) =
      _root_.Quotient.mk _ ⟨(f.toFun s3Origin,g.toFun s3Origin),
        (f.anchor s3Origin).trans (s3Origin_anchor.trans
          (s3Origin_projection.symm.trans (g.projection s3Origin).symm))⟩ := rfl

/-- The recovered tensor action computes on the same concrete S3 quotient representatives. -/
example := SquareKit.SmoothNativeBibundle.Tensor.quotient_rightAction
  operations geometry operations geometry operations geometry s3Pair s3Pair
  s3Origin s3Origin gArrow (s3Origin_anchor.trans s3Origin_projection.symm) s3Origin_anchor

example := SquareKit.SmoothNativeBibundle.Tensor.quotient_leftAction
  operations geometry operations geometry operations geometry s3Pair s3Pair
  s3Origin s3Origin hArrow (s3Origin_anchor.trans s3Origin_projection.symm) s3Origin_projection

/-- Reassociation changes the actual nested quotient representatives at an inhabited S3 triple. -/
example := SquareKit.SmoothNativeBibundle.Tensor.associator_quotientMap
  operations geometry operations geometry operations geometry s3Pair s3Pair operations geometry s3Pair
  s3Origin s3Origin s3Origin (s3Origin_anchor.trans s3Origin_projection.symm)
    (s3Origin_anchor.trans s3Origin_projection.symm)

/-- Both native unitors remove actual identity representatives at the S3 origin. -/
example := SquareKit.SmoothNativeBibundle.Tensor.rightUnitor_point
  operations geometry operations geometry s3Pair s3Origin
example := SquareKit.SmoothNativeBibundle.Tensor.leftUnitor_point
  operations geometry operations geometry s3Pair s3Origin

example := SquareKit.SmoothNativeBibundle.Tensor.pentagon
  operations geometry operations geometry operations geometry s3Pair s3Pair
  operations geometry s3Pair operations geometry s3Pair
example := SquareKit.SmoothNativeBibundle.Tensor.triangle
  operations geometry operations geometry operations geometry s3Pair s3Pair

def s3ActG := s3Pair.right.act ⟨(s3Origin,gArrow),s3Origin_anchor⟩
def s3ActH := s3Pair.right.act ⟨(s3Origin,hArrow),s3Origin_anchor⟩
theorem s3ActG_projection : s3Pair.right.projection s3ActG = 0 :=
  (s3Pair.right.invariant ⟨(s3Origin,gArrow),s3Origin_anchor⟩).trans s3Origin_projection
theorem s3ActH_projection : s3Pair.right.projection s3ActH = 0 :=
  (s3Pair.right.invariant ⟨(s3Origin,hArrow),s3Origin_anchor⟩).trans s3Origin_projection
theorem s3ActG_anchor : s3Pair.right.anchor s3ActG = 0 :=
  s3Pair.right.act_anchor ⟨(s3Origin,gArrow),s3Origin_anchor⟩
theorem s3ActH_anchor : s3Pair.right.anchor s3ActH = 0 :=
  s3Pair.right.act_anchor ⟨(s3Origin,hArrow),s3Origin_anchor⟩

/-- The pointwise pentagon includes the two noncommuting S3 labels in its fourfold representatives. -/
example := SquareKit.SmoothNativeBibundle.Tensor.pentagon_point
  operations geometry operations geometry operations geometry s3Pair s3Pair
  operations geometry s3Pair operations geometry s3Pair s3Origin s3ActG s3ActH s3Origin
  (s3Origin_anchor.trans s3ActG_projection.symm) (s3ActG_anchor.trans s3ActH_projection.symm)
  (s3ActH_anchor.trans s3Origin_projection.symm)

example := SquareKit.SmoothNativeBibundle.Tensor.triangle_onInput
  operations geometry operations geometry operations geometry s3Pair s3Pair
  ⟨(s3ActG,s3ActH),s3ActG_anchor.trans s3ActH_projection.symm⟩

/-- Smooth descent of the actual pair projection recovers the S3 tensor projection. -/
example := SquareKit.SmoothNativeBibundle.Tensor.smoothDesc_projection
  operations geometry operations geometry operations geometry s3Pair s3Pair

example (f : SquareKit.SmoothNativeBibundle.Map s3Pair s3Pair) :=
  SquareKit.SmoothNativeBibundle.Tensor.rightUnitor_natural operations geometry operations geometry s3Pair f

example (f : SquareKit.SmoothNativeBibundle.Map s3Pair s3Pair) :=
  SquareKit.SmoothNativeBibundle.Tensor.leftUnitor_natural operations geometry operations geometry s3Pair f

example (f g h : SquareKit.SmoothNativeBibundle.Map s3Pair s3Pair) :=
  SquareKit.SmoothNativeBibundle.Tensor.associator_natural
    operations geometry operations geometry operations geometry s3Pair s3Pair
    operations geometry s3Pair f g h

def s3CoverG := SquareKit.SmoothNativeGroupoid.Pullback.arrow operations geometry
  s3Pair.right.projection s3Pair.right.projection_etale s3Origin gArrow s3Origin
  s3Origin_projection s3Origin_projection.symm
def s3CoverH := SquareKit.SmoothNativeGroupoid.Pullback.arrow operations geometry
  s3Pair.right.projection s3Pair.right.projection_etale s3Origin hArrow s3Origin
  s3Origin_projection s3Origin_projection.symm

/-- Both noncommuting labels occur in the actual division-induced functor composition law. -/
example := SquareKit.SmoothNativeAnafunctor.arrowMap_composition
  operations geometry operations geometry s3Pair s3CoverG s3CoverH rfl
example := SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation
  (SquareKit.SmoothNativeAnafunctor.coverGeometry operations geometry operations geometry s3Pair)
  geometry (SquareKit.SmoothNativeAnafunctor.inducedFunctor operations geometry operations geometry s3Pair)

def s3TransformationG := SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
  (G := unitOperations) (H := operations) (m := 1) (n := 1) 0 0 gArrow rfl rfl
def s3TransformationH := SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
  (G := unitOperations) (H := operations) (m := 1) (n := 1) 0 0 hArrow rfl rfl

/-- Vertical composition of actual smooth transformations detects the noncommuting S3 order. -/
example : (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3TransformationG s3TransformationH).app 0 ≠
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3TransformationH s3TransformationG).app 0 := by
  change operations.comp gArrow hArrow rfl ≠ operations.comp hArrow gArrow rfl
  exact composition_order
example := SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp_inverse geometry s3TransformationG

/-- Recovery retains the actual smooth S3-labelled transformation. -/
example : SquareKit.SmoothNativeGroupoid.NaturalTransformation.fromModification geometry unitGeometry
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification geometry unitGeometry s3TransformationG) =
      s3TransformationG :=
  SquareKit.SmoothNativeGroupoid.NaturalTransformation.fromModification_realizedModification
    geometry unitGeometry s3TransformationG

/-- All-stage modifications distinguish the two noncommuting composite transformations. -/
example : SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification geometry unitGeometry
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3TransformationG s3TransformationH) ≠
    SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification geometry unitGeometry
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3TransformationH s3TransformationG) := by
  intro h
  have he := SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification_injective
    geometry unitGeometry h
  have hv := congrArg (fun α => α.app 0) he
  exact composition_order hv

/-- The comparison preserves actual composition and inverse laws as modifications. -/
example := SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification_comp
  geometry unitGeometry s3TransformationG s3TransformationH
example := SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification_comp_inverse
  geometry unitGeometry s3TransformationG

abbrev translationPullback := SquareKit.SmoothNativeGroupoid.Pullback.operations unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

abbrev TranslationArrow := SquareKit.SmoothNativeGroupoid.Pullback.Arrow unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

local instance translationArrowTopology : TopologicalSpace TranslationArrow := SquareKit.SmoothNativeGroupoid.Pullback.arrowTopology unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale
local instance translationArrowCharts : ChartedSpace (Space 1) TranslationArrow := SquareKit.SmoothNativeGroupoid.Pullback.arrowCharts unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale
local instance translationArrowManifold : IsManifold (modelWithCorners 1) ∞ TranslationArrow := SquareKit.SmoothNativeGroupoid.Pullback.arrowManifold unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

local instance translationPullbackLaws : translationPullback.Laws := SquareKit.SmoothNativeGroupoid.Pullback.laws unitOperations unitGeometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale

def s3CoverTransformationG := SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
  (G := translationPullback) (H := operations) (m := 1) (n := 1) 0 0 gArrow rfl rfl

def s3CoverTransformationH := SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
  (G := translationPullback) (H := operations) (m := 1) (n := 1) 0 0 hArrow rfl rfl

abbrev s3CommonDescent := SquareKit.SmoothNativeGroupoid.Pullback.commonFirstDescentEquiv
  unitOperations unitGeometry SmoothNativeBibundle.shiftMap.toFun translationCoverEtale
  (id : Space 1 → Space 1) identityCoverEtale Function.surjective_id
  (SquareKit.SmoothNativeGroupoid.Functor.constant (m := 1) (n := 1) translationPullback operations 0)
  (SquareKit.SmoothNativeGroupoid.Functor.constant (m := 1) (n := 1) translationPullback operations 0)

/-- A nonidentity cover and its common refinement recover the actual S3-labelled component. -/
example : s3CommonDescent.symm (s3CommonDescent s3CoverTransformationG) = s3CoverTransformationG :=
  s3CommonDescent.symm_apply_apply _

/-- Smooth descent recovers every transformation on the full common-cover groupoid. -/
example (α : _) : s3CommonDescent (s3CommonDescent.symm α) = α :=
  s3CommonDescent.apply_symm_apply α

example : s3CommonDescent
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3CoverTransformationG s3CoverTransformationH) ≠
    s3CommonDescent
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.comp geometry s3CoverTransformationH s3CoverTransformationG) := by
  intro h
  have hv := congrArg (fun α => α.app 0) (s3CommonDescent.injective h)
  exact composition_order hv

abbrev s3Span : SquareKit.SmoothNativeAnafunctor.Span (m := 1) (n := 1)
    unitOperations unitGeometry operations where
  dimension := 1
  Carrier := Space 1
  cover := SmoothNativeBibundle.shiftMap.toFun
  cover_etale := translationCoverEtale
  cover_surjective := SmoothNativeBibundle.shiftMap.toMap.surjective
  functor := SquareKit.SmoothNativeGroupoid.Functor.constant (m := 1) (n := 1) translationPullback operations 0

def s3SpanTransformationG : SquareKit.SmoothNativeAnafunctor.Transformation
    unitOperations unitGeometry operations s3Span s3Span :=
  SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
    (m := 1) (n := 1) _ _ gArrow rfl rfl

def s3SpanTransformationH : SquareKit.SmoothNativeAnafunctor.Transformation
    unitOperations unitGeometry operations s3Span s3Span :=
  SquareKit.SmoothNativeGroupoid.NaturalTransformation.constantArrow
    (m := 1) (n := 1) _ _ hArrow rfl rfl

example := SquareKit.SmoothNativeAnafunctor.Transformation.comp_assoc unitOperations unitGeometry operations geometry
  s3Span s3Span s3Span s3Span s3SpanTransformationG s3SpanTransformationH s3SpanTransformationG

/-- Descended anafunctor composition retains the actual noncommuting order. -/
theorem s3Span_composition_order : SquareKit.SmoothNativeAnafunctor.Transformation.comp unitOperations unitGeometry operations geometry
    s3Span s3Span s3Span s3SpanTransformationG s3SpanTransformationH ≠
    SquareKit.SmoothNativeAnafunctor.Transformation.comp unitOperations unitGeometry operations geometry
    s3Span s3Span s3Span s3SpanTransformationH s3SpanTransformationG := by
  intro h
  let z : SquareKit.SmoothNativeAnafunctor.Transformation.CompositionCover
      unitOperations unitGeometry operations s3Span s3Span s3Span := ⟨(⟨(0,0),rfl⟩,0),rfl⟩
  have hv := congrArg (fun α => α.app z.val.1) h
  rw [SquareKit.SmoothNativeAnafunctor.Transformation.comp_app unitOperations unitGeometry operations geometry
      s3Span s3Span s3Span s3SpanTransformationG s3SpanTransformationH z,
    SquareKit.SmoothNativeAnafunctor.Transformation.comp_app unitOperations unitGeometry operations geometry
      s3Span s3Span s3Span s3SpanTransformationH s3SpanTransformationG z] at hv
  exact composition_order hv

example := SquareKit.SmoothNativeAnafunctor.Transformation.ident_comp unitOperations unitGeometry operations geometry
  s3Span s3Span s3SpanTransformationG
example := SquareKit.SmoothNativeAnafunctor.Transformation.comp_ident unitOperations unitGeometry operations geometry
  s3Span s3Span s3SpanTransformationH

/-- The same operations form an actual category, with the chosen smooth target geometry. -/
example : letI := SquareKit.SmoothNativeAnafunctor.mappingCategory unitOperations unitGeometry operations geometry
    (𝟙 s3Span : s3Span ⟶ s3Span) ≫ s3SpanTransformationG = s3SpanTransformationG := by
  letI := SquareKit.SmoothNativeAnafunctor.mappingCategory unitOperations unitGeometry operations geometry
  exact CategoryTheory.Category.id_comp _

abbrev doubleShiftCoverEtale :=
  (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans SmoothNativeBibundle.shiftMap.toMap.diffeomorph).isLocalDiffeomorph

def s3RefinementIso := SquareKit.SmoothNativeAnafunctor.Span.refinementIso unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  (SmoothNativeBibundle.shiftMap.toMap.surjective.comp SmoothNativeBibundle.shiftMap.toMap.surjective)
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

def s3RefinementHomEquiv := SquareKit.SmoothNativeAnafunctor.Span.refinementHomEquiv
  unitOperations unitGeometry operations geometry s3Span s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  (SmoothNativeBibundle.shiftMap.toMap.surjective.comp SmoothNativeBibundle.shiftMap.toMap.surjective)
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- An actual nonidentity refinement recovers every smooth common-cover transformation. -/
example (α : _) : s3RefinementHomEquiv.symm (s3RefinementHomEquiv α) = α :=
  s3RefinementHomEquiv.symm_apply_apply α
example : s3RefinementHomEquiv (s3RefinementHomEquiv.symm s3SpanTransformationG) = s3SpanTransformationG :=
  s3RefinementHomEquiv.apply_symm_apply _

/-- The actual nonidentity-cover S3 span yields a smooth native bibundle. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeBibundle
  unitOperations unitGeometry operations geometry s3Span
example := SquareKit.SmoothNativeAnafunctor.Comparison.realizationIso
  unitOperations unitGeometry operations geometry s3Span
example := SquareKit.SmoothNativeBibundle.Map.comp_inverse
  (SquareKit.SmoothNativeAnafunctor.Comparison.nativeCoverCancellation
    unitOperations unitGeometry operations geometry s3Span)
example := SquareKit.SmoothNativeBibundle.Map.inverse_comp
  (SquareKit.SmoothNativeAnafunctor.Comparison.nativeCoverCancellation
    unitOperations unitGeometry operations geometry s3Span)

/-- Recovery also accepts the original independent-dimensional, nonsurjective-anchor span. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeBibundle
  twoOperations twoGeometry unitOperations unitGeometry
  (SquareKit.SmoothNativeAnafunctor.ofBibundle twoOperations twoGeometry unitOperations unitGeometry
    SmoothNativeBibundle.constantAnchor)

/-- The supplied S3-valued common-cover transformation yields the global native map and recovers on the cover. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
  unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG
example := SquareKit.SmoothNativeAnafunctor.Comparison.mapIso_pullback
  unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_realization
  unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG

/-- Full native recovery returns the supplied common-cover transformation. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.recover_nativeMap
  unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG

/-- Every smooth biequivariant map between these actual carriers is recovered. -/
example (k : SquareKit.SmoothNativeBibundle.Map
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeBibundle unitOperations unitGeometry operations geometry s3Span)
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeBibundle unitOperations unitGeometry operations geometry s3Span)) :
    SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap unitOperations unitGeometry operations geometry s3Span s3Span
      ((SquareKit.SmoothNativeAnafunctor.Comparison.nativeHomEquiv
        unitOperations unitGeometry operations geometry s3Span s3Span).symm k) = k :=
  SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_recover
    unitOperations unitGeometry operations geometry s3Span s3Span k

/-- The native map comparison preserves the distinction between opposite S3 composite orders. -/
example : SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
    unitOperations unitGeometry operations geometry s3Span s3Span
    (SquareKit.SmoothNativeAnafunctor.Transformation.comp unitOperations unitGeometry operations geometry
      s3Span s3Span s3Span s3SpanTransformationG s3SpanTransformationH) ≠
    SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
    unitOperations unitGeometry operations geometry s3Span s3Span
    (SquareKit.SmoothNativeAnafunctor.Transformation.comp unitOperations unitGeometry operations geometry
      s3Span s3Span s3Span s3SpanTransformationH s3SpanTransformationG) := by
  intro h
  exact s3Span_composition_order
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_injective
      unitOperations unitGeometry operations geometry s3Span s3Span h)

open scoped CategoryTheory.Pseudofunctor.StrongTrans
/-- Completion coherence applies to the actual smooth S3-valued functor and its isotropy maps. -/
example := SquareKit.SheafGroupoid.Bundle.completeMap_comp_left_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationG) (𝟙 _)
example := SquareKit.SheafGroupoid.Bundle.completeMap_comp_left_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationH) (𝟙 _)
example := SquareKit.SheafGroupoid.Bundle.completeMap_left_unit
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0))
example := SquareKit.SheafGroupoid.Bundle.completeMap_right_unit
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0))
example := SquareKit.SheafGroupoid.Bundle.completeMap_assoc
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0)) (𝟙 _) (𝟙 _)

/-- The same noncommuting isotropy maps pass through the chosen functor-stack and tensor comparisons. -/
example := SquareKit.SheafGroupoid.Bibundle.functorStackComparison_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationG)
example := SquareKit.SheafGroupoid.Bibundle.functorStackComparison_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationH)
example := SquareKit.SheafGroupoid.Bibundle.tensorStackComp_left_naturality
  (SquareKit.SheafGroupoid.Bibundle.functorBibundleFunctor.map
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
      geometry unitGeometry s3TransformationG)) (SquareKit.SheafGroupoid.Bibundle.identity _)
example := SquareKit.SheafGroupoid.Bibundle.tensorStackComp_left_naturality
  (SquareKit.SheafGroupoid.Bibundle.functorBibundleFunctor.map
    (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
      geometry unitGeometry s3TransformationH)) (SquareKit.SheafGroupoid.Bibundle.identity _)

abbrev s3InducedMapG := SquareKit.SheafGroupoid.Bibundle.functorBibundleFunctor.map
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationG)
abbrev s3InducedMapH := SquareKit.SheafGroupoid.Bibundle.functorBibundleFunctor.map
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationH)

/-- Existing stack maps have the explicit balanced-quotient formula for both S3 labels. -/
example := SquareKit.SheafGroupoid.Bibundle.TensorMaps.tensorModification_eq_concrete s3InducedMapG
example := SquareKit.SheafGroupoid.Bibundle.TensorMaps.tensorModification_eq_concrete s3InducedMapH
example := SquareKit.SheafGroupoid.Bibundle.TensorMaps.tensorStackComp_right_naturality
  s3InducedMapG (SquareKit.SheafGroupoid.Bibundle.identity _)
example := SquareKit.SheafGroupoid.Bibundle.TensorMaps.tensorStackComp_right_naturality
  s3InducedMapH (SquareKit.SheafGroupoid.Bibundle.identity _)

/-- Base-change compatibility applies to every principal input over arbitrary sheaf parameters. -/
example {X Y : Sheaf SmoothOpenSite.topology Type}
    (P : SquareKit.SheafGroupoid.Bundle.Principal
      (SquareKit.SmoothNativeGroupoid.Realization.operations unitOperations unitGeometry) X) (r : Y ⟶ X) :=
  SquareKit.SheafGroupoid.Bibundle.TensorMaps.map_baseChange
    (SquareKit.SheafGroupoid.Bundle.Map.ident P) s3InducedMapG r

abbrev s3SheafOperations := SquareKit.SmoothNativeGroupoid.Realization.operations operations geometry
abbrev s3FunctorBundle := SquareKit.SheafGroupoid.Bibundle.functorBibundle
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0))

/-- Discrete-source recovery keeps all S3 bundle maps over every sheaf parameter. -/
example (X : Sheaf SmoothOpenSite.topology Type)
    {P Q : SquareKit.SheafGroupoid.Bibundle (SquareKit.SheafGroupoid.Discrete.operations X) s3SheafOperations}
    (f : P ⟶ Q) :
    (SquareKit.SheafGroupoid.Discrete.principalEquivalence X).fullyFaithfulFunctor.homEquiv.symm
      ((SquareKit.SheafGroupoid.Discrete.principalEquivalence X).fullyFaithfulFunctor.homEquiv f) = f :=
  Equiv.symm_apply_apply _ f

example {X Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :=
  SquareKit.SheafGroupoid.Discrete.reindex_forget (H := s3SheafOperations) r

/-- The reused associator is compatible with arbitrary parameter pullback in the S3 consumer. -/
example {X Y : Sheaf SmoothOpenSite.topology Type}
    (T : SquareKit.SheafGroupoid.Bundle.Principal
      (SquareKit.SmoothNativeGroupoid.Realization.operations unitOperations unitGeometry) X) (r : Y ⟶ X) :=
  SquareKit.SheafGroupoid.Bibundle.TensorCoherence.associator_baseChange
    T s3FunctorBundle (SquareKit.SheafGroupoid.Bibundle.identity _) r
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.actualCompIso
  s3FunctorBundle (SquareKit.SheafGroupoid.Bibundle.identity _)
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.actualUnitIso (G := s3SheafOperations)

/-- The chosen stack comparisons retain the actual balanced associator and unit on S3. -/
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.actualCompIso_eq_tensorStackComp
  s3FunctorBundle (SquareKit.SheafGroupoid.Bibundle.identity _)
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.actualUnitIso_eq_tensorStackUnit
  (G := s3SheafOperations)

/-- S3 stack interpretation uses the chosen associative and unital comparisons. -/
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.tensorStackComp_assoc
  s3FunctorBundle (SquareKit.SheafGroupoid.Bibundle.identity _) (SquareKit.SheafGroupoid.Bibundle.identity _)
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.tensorStackComp_left_unit s3FunctorBundle
example := SquareKit.SheafGroupoid.Bibundle.TensorCoherence.tensorStackComp_right_unit s3FunctorBundle

/-- The packaged tensor pseudofunctor keeps arbitrary S3 bibundle morphisms. -/
example (G H : SquareKit.SheafGroupoid SmoothOpenSite.topology)
    {P Q : G ⟶ H} (f : P ⟶ Q) :
    (SquareKit.SheafGroupoid.Bibundle.tensorHomEquivalence G H).fullyFaithfulFunctor.homEquiv.symm
      ((SquareKit.SheafGroupoid.Bibundle.tensorHomEquivalence G H).fullyFaithfulFunctor.homEquiv f) = f :=
  Equiv.symm_apply_apply _ f
example := SquareKit.SheafGroupoid.Bibundle.tensorPseudofunctor.map₂_associator
  (show (⟨SquareKit.SmoothNativeGroupoid.Realization.operations unitOperations unitGeometry,
      inferInstance⟩ : SquareKit.SheafGroupoid SmoothOpenSite.topology) ⟶
      ⟨s3SheafOperations, inferInstance⟩ from s3FunctorBundle)
  (show (⟨s3SheafOperations, inferInstance⟩ : SquareKit.SheafGroupoid SmoothOpenSite.topology) ⟶
      ⟨s3SheafOperations, inferInstance⟩ from SquareKit.SheafGroupoid.Bibundle.identity s3SheafOperations)
  (show (⟨s3SheafOperations, inferInstance⟩ : SquareKit.SheafGroupoid SmoothOpenSite.topology) ⟶
      ⟨s3SheafOperations, inferInstance⟩ from SquareKit.SheafGroupoid.Bibundle.identity s3SheafOperations)

/-- Both noncommuting S3 labels enter the chosen functor-bibundle compositor naturally. -/
example := SquareKit.SheafGroupoid.Bibundle.functorBibundleComp_left_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationG) (𝟙 _)
example := SquareKit.SheafGroupoid.Bibundle.functorBibundleComp_left_naturality
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationH) (𝟙 _)
example := SquareKit.SheafGroupoid.Bibundle.functorBibundleComp_right_naturality (𝟙 _)
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationG)
example := SquareKit.SheafGroupoid.Bibundle.functorBibundleComp_right_naturality (𝟙 _)
  (SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedModification
    geometry unitGeometry s3TransformationH)

/-- The chosen functor-bibundle unit comparisons retain both unit laws for the S3 target. -/
example := SquareKit.SheafGroupoid.Bibundle.functorBibundle_left_unit
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0))
example := SquareKit.SheafGroupoid.Bibundle.functorBibundle_right_unit
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0))

/-- Associativity uses the same chosen functor-bibundle compositors on the S3 target. -/
example := SquareKit.SheafGroupoid.Bibundle.functorBibundle_assoc
  (SquareKit.SmoothNativeGroupoid.Functor.realizedTransformation unitGeometry geometry
    (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0)) (𝟙 _) (𝟙 _)

/-- The nonidentity double-translation refinement uses the original cancellation comparison. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinedCoverCancellation_factor
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- Pulling either S3 label through that refinement commutes with the actual chosen comparison. -/
example := (SquareKit.SmoothNativeAnafunctor.Comparison.nativeRefinementPullbackNatIso
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)).hom.naturality
    (SquareKit.SmoothNativeAnafunctor.Comparison.mapIso
      unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG).hom
example := (SquareKit.SmoothNativeAnafunctor.Comparison.nativeRefinementPullbackNatIso
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)).hom.naturality
    (SquareKit.SmoothNativeAnafunctor.Comparison.mapIso
      unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationH).hom

/-- Nonidentity translation precomposition retains both S3 labels through the chosen comparators. -/
example := SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedBibundle_whiskerLeft
  unitGeometry geometry unitGeometry translationFunctor s3TransformationG
example := SquareKit.SmoothNativeGroupoid.NaturalTransformation.realizedBibundle_whiskerLeft
  unitGeometry geometry unitGeometry translationFunctor s3TransformationH

/-- Actual native composition retains associativity across translation and the S3 target. -/
example := SquareKit.SmoothNativeGroupoid.Functor.realizedTransformationComp_assoc
  unitGeometry unitGeometry geometry geometry translationFunctor
  (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0)
  (SquareKit.SmoothNativeGroupoid.Functor.ident operations)
example := SquareKit.SmoothNativeGroupoid.Functor.realizedBibundleComp_assoc
  unitGeometry unitGeometry geometry geometry translationFunctor
  (SquareKit.SmoothNativeGroupoid.Functor.constant unitOperations operations 0)
  (SquareKit.SmoothNativeGroupoid.Functor.ident operations)

/-- The nonidentity refinement uses these native compositors, including its cover equation. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinementForwardComparison_eq_realizedBibundleComp
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

example := SquareKit.SmoothNativeAnafunctor.Comparison.refinementCoverComparison_eq_realizedBibundleComp
  unitOperations unitGeometry operations s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- Three translated lifts exercise the actual successive-refinement composition law. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinementForwardComparison_comp
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)
  ((SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) ∘ SmoothNativeBibundle.shiftMap.toFun)
  (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
    (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
      SmoothNativeBibundle.shiftMap.toMap.diffeomorph)).isLocalDiffeomorph
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- The same three lifts retain the actual cover-projection comparison. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinementCoverComparison_comp
  unitOperations unitGeometry operations s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)
  ((SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) ∘ SmoothNativeBibundle.shiftMap.toFun)
  (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
    (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
      SmoothNativeBibundle.shiftMap.toMap.diffeomorph)).isLocalDiffeomorph
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- Successive cancellation on three translated lifts agrees with direct cancellation. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinedCoverCancellation_comp
  unitOperations unitGeometry operations geometry s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)
  ((SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) ∘ SmoothNativeBibundle.shiftMap.toFun)
  (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
    (SmoothNativeBibundle.shiftMap.toMap.diffeomorph.trans
      SmoothNativeBibundle.shiftMap.toMap.diffeomorph)).isLocalDiffeomorph
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale.contMDiff (fun _ => rfl)

/-- A translated diagonal is an actual refinement of the S3 span's common cover. -/
def s3TranslatedDiagonal (x : Space 1) : s3Span.Common unitOperations unitGeometry operations s3Span :=
  ⟨(SmoothNativeBibundle.shiftMap.toFun x, SmoothNativeBibundle.shiftMap.toFun x), rfl⟩

theorem s3TranslatedDiagonal_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
    s3TranslatedDiagonal :=
  SmoothEtalePullback.modelLift_smooth s3Span.cover_etale.contMDiff s3Span.cover_etale
    SmoothNativeBibundle.shiftMap.toFun SmoothNativeBibundle.shiftMap.toFun (fun _ => rfl)
    translationCoverEtale.contMDiff translationCoverEtale.contMDiff.continuous

/-- Both supplied S3 labels agree with the actual global map after nonidentity common-cover refinement. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.mapIso_refinedCommon
  unitOperations unitGeometry operations geometry s3Span s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  s3TranslatedDiagonal s3TranslatedDiagonal_smooth (fun _ => rfl) s3SpanTransformationG
example := SquareKit.SmoothNativeAnafunctor.Comparison.mapIso_refinedCommon
  unitOperations unitGeometry operations geometry s3Span s3Span
  (SmoothNativeBibundle.shiftMap.toFun ∘ SmoothNativeBibundle.shiftMap.toFun) doubleShiftCoverEtale
  s3TranslatedDiagonal s3TranslatedDiagonal_smooth (fun _ => rfl) s3SpanTransformationH


/-- Actual native-map composition retains the noncommuting S3 order. -/
theorem s3_native_map_composition_order :
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
      unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG).comp
      (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
        unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationH) ≠
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
      unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationH).comp
      (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap
        unitOperations unitGeometry operations geometry s3Span s3Span s3SpanTransformationG) := by
  rw [← SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_comp
    unitOperations unitGeometry operations geometry s3Span s3Span s3Span
    s3SpanTransformationG s3SpanTransformationH]
  rw [← SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_comp
    unitOperations unitGeometry operations geometry s3Span s3Span s3Span
    s3SpanTransformationH s3SpanTransformationG]
  intro h
  exact s3Span_composition_order
    (SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_injective
      unitOperations unitGeometry operations geometry s3Span s3Span h)

example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_ident
  unitOperations unitGeometry operations geometry s3Span
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_ident
  twoOperations twoGeometry unitOperations unitGeometry
  (SquareKit.SmoothNativeAnafunctor.ofBibundle twoOperations twoGeometry unitOperations unitGeometry
    SmoothNativeBibundle.constantAnchor)

/-- The packaged full mapping functor recovers every supplied bibundle map. -/
example (S T : SquareKit.SmoothNativeAnafunctor.Span unitOperations unitGeometry operations)
    (f : SquareKit.SmoothNativeAnafunctor.Comparison.sheafBibundle unitOperations unitGeometry operations geometry S ⟶
      SquareKit.SmoothNativeAnafunctor.Comparison.sheafBibundle unitOperations unitGeometry operations geometry T) :
    letI := SquareKit.SmoothNativeAnafunctor.mappingCategory unitOperations unitGeometry operations geometry
    (SquareKit.SmoothNativeAnafunctor.Comparison.sheafMappingFunctor unitOperations unitGeometry operations geometry).map
      ((SquareKit.SmoothNativeAnafunctor.Comparison.sheafMappingFullyFaithful
        unitOperations unitGeometry operations geometry).preimage f) = f := by
  letI := SquareKit.SmoothNativeAnafunctor.mappingCategory unitOperations unitGeometry operations geometry
  exact (SquareKit.SmoothNativeAnafunctor.Comparison.sheafMappingFullyFaithful
    unitOperations unitGeometry operations geometry).map_preimage f


/-- The actual S3 total-space lift trivializes its bundle at every sheaf parameter. -/
example {X : Sheaf SmoothOpenSite.topology Type} (u : X ⟶ object 1 S3Total) (z : X.obj.Elements) :=
  SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivialization_identity
    operations geometry operations geometry s3Pair u z
example {X Y : Sheaf SmoothOpenSite.topology Type} (u : X ⟶ object 1 S3Total) (r : Y ⟶ X) :=
  SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationIso_reindex
    operations geometry operations geometry s3Pair u r

/-- The tautological-cover construction does not require a surjective target anchor. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationIso
  twoOperations twoGeometry unitOperations unitGeometry SmoothNativeBibundle.constantAnchor (𝟙 _)

/-- Division trivializes the actual S3 bundle on its total-space cover, with all stack naturalities. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationModificationIso
  operations geometry operations geometry s3Pair

/-- The same comparison keeps independent dimensions and a nonsurjective target anchor. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationModificationIso
  twoOperations twoGeometry unitOperations unitGeometry SmoothNativeBibundle.constantAnchor

/-- Both actual smooth inverse equations hold after the S3 span/object roundtrip. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.nativeObjectComparison_inverse
  operations geometry operations geometry s3Pair
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.inverse_nativeObjectComparison
  operations geometry operations geometry s3Pair

/-- Object recovery retains the independent-dimensional nonsurjective anchor. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.inverse_nativeObjectComparison
  twoOperations twoGeometry unitOperations unitGeometry SmoothNativeBibundle.constantAnchor

/-- The mapping equivalence includes all S3 bibundles, not only the regular object. -/
example (Q : SheafGroupoid.Bibundle realized realized) :=
  SquareKit.SmoothNativeAnafunctor.ObjectComparison.essentialSurjectivityIso
    operations geometry operations geometry Q

/-- The completed comparison retains every stack modification. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.stackMappingEquivalence
  operations geometry operations geometry

/-- Composing the nonidentity-cover S3 span with the actual identity span is represented by tensor. -/
example := SquareKit.SmoothNativeAnafunctor.Composition.tensorComparison
  unitOperations unitGeometry operations geometry operations s3Span
  (SquareKit.SmoothNativeAnafunctor.Composition.identity operations geometry) geometry

/-- The native identity span realizes the identity bibundle. -/
example := SquareKit.SmoothNativeAnafunctor.Composition.identityComparison operations geometry

def unitPresentation : SquareKit.SmoothNativeAnafunctor.Presentation where
  dimension := 1
  Objects := Space 1
  Arrows := Space 1
  operations := unitOperations
  geometry := unitGeometry

def s3Presentation : SquareKit.SmoothNativeAnafunctor.Presentation where
  dimension := 1
  Objects := Space 1
  Arrows := Examples.SmoothNativeGroupoid.Arrow
  operations := operations
  geometry := geometry

abbrev s3CoverSpan : unitPresentation ⟶ s3Presentation := s3Span
abbrev s3CoverMapG : s3CoverSpan ⟶ s3CoverSpan := s3SpanTransformationG
abbrev s3CoverMapH : s3CoverSpan ⟶ s3CoverSpan := s3SpanTransformationH

open CategoryTheory.Bicategory

/-- Pentagon coherence uses the actual nonidentity-cover span and actual pullback composites. -/
example := CategoryTheory.Bicategory.pentagon s3CoverSpan (𝟙 s3Presentation)
  (𝟙 s3Presentation) (𝟙 s3Presentation)

example := CategoryTheory.Bicategory.triangle s3CoverSpan (𝟙 s3Presentation)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Whiskering keeps the noncommuting S3 transformations distinct. -/
theorem s3_whiskered_composition_order :
    (s3CoverMapG ▷ 𝟙 s3Presentation) ≫ (s3CoverMapH ▷ 𝟙 s3Presentation) ≠
      (s3CoverMapH ▷ 𝟙 s3Presentation) ≫ (s3CoverMapG ▷ 𝟙 s3Presentation) := by
  have injective_right {B : Type 1} [CategoryTheory.Bicategory.{0,1} B] {a b : B} {f g : a ⟶ b} :
      Function.Injective (fun η : f ⟶ g => η ▷ 𝟙 b) := by
    intro η θ h
    change η ▷ 𝟙 b = θ ▷ 𝟙 b at h
    erw [CategoryTheory.Bicategory.whiskerRight_id, CategoryTheory.Bicategory.whiskerRight_id] at h
    exact (cancel_mono (ρ_ g).inv).mp ((cancel_epi (ρ_ f).hom).mp h)
  intro h
  apply s3Span_composition_order
  apply injective_right (B := SquareKit.SmoothNativeAnafunctor.Presentation)
    (a := unitPresentation) (b := s3Presentation) (f := s3CoverSpan) (g := s3CoverSpan)
  exact (CategoryTheory.Bicategory.comp_whiskerRight s3CoverMapG s3CoverMapH (𝟙 s3Presentation)).trans
    (h.trans (CategoryTheory.Bicategory.comp_whiskerRight s3CoverMapH s3CoverMapG (𝟙 s3Presentation)).symm)

/-- The chosen stack pseudofunctor keeps the actual mapping functor. -/
example := SquareKit.SmoothNativeAnafunctor.Presentation.homEquivalence_functor
  unitPresentation s3Presentation

/-- The finite S3 action is proper under the existing Hausdorff manifold hypothesis. -/
theorem s3_proper : SquareKit.SmoothNativeGroupoid.Properness.Proper operations :=
  (SquareKit.SmoothActionGroupoid.proper_etale (d := 1) (G := S3) (M := Space 1)
    (fun _ => contMDiff_id)).1

/-- The actual tensor unitor supplies the two-sided inverse of the recovered S3 identity. -/
theorem s3Pair_leftPrincipal : s3Pair.LeftPrincipal :=
  SquareKit.SmoothNativeBibundle.Tensor.TensorInverse.leftPrincipal operations geometry operations geometry s3Pair
    { Carrier := S3Total
      inverse := s3Pair
      evaluation := SquareKit.SmoothNativeBibundle.Tensor.leftUnitor operations geometry operations geometry s3Pair
      coevaluation := SquareKit.SmoothNativeBibundle.Tensor.leftUnitor operations geometry operations geometry s3Pair }

/-- Properness transport uses the smooth division diffeomorphism, including the nonabelian arrows. -/
example := SquareKit.SmoothNativeBibundle.Properness.arrowDiffeomorph operations geometry operations geometry
  s3Pair s3Pair_leftPrincipal

example := SquareKit.SmoothNativeBibundle.Properness.proper_iff operations geometry operations geometry
  s3Pair s3Pair_leftPrincipal

/-- The nonidentity translation cover preserves the full proper source-target map. -/
example := SquareKit.SmoothNativeGroupoid.Properness.pullback operations geometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale s3_proper

example := SquareKit.SmoothNativeGroupoid.Properness.pullback_iff operations geometry
  SmoothNativeBibundle.shiftMap.toFun translationCoverEtale SmoothNativeBibundle.shiftMap.toMap.surjective

section NonHausdorffProperness
local instance : TopologicalSpace Bool := ⊤

/-- Proper base change is valid on the indiscrete two-point space, even for a nonsurjective map. -/
example := SquareKit.TopologicalProperBaseChange.second_isProperMap (id : Bool → Bool)
  (fun _ : Bool => false) isProperMap_id continuous_const

/-- Reflection uses the actual open quotient projection and does not require separation. -/
example := SquareKit.TopologicalProperBaseChange.isProperMap_iff_second (id : Bool → Bool)
  (Prod.fst : Bool × Bool → Bool) continuous_id isOpenQuotientMap_fst.isQuotientMap

end NonHausdorffProperness

section EmptyRefinement
local instance : TopologicalSpace PEmpty := ⊥
local instance (n : ℕ) : ChartedSpace (Space n) PEmpty := ChartedSpace.empty _ _

/-- Cover-comparison coherence also applies to empty nonsurjective refinements in different dimensions. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinementCoverComparison_comp (d := 2) (e := 0)
  unitOperations unitGeometry operations s3Span
  (fun x : PEmpty => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => x.elim)

/-- Successive cancellation retains empty nonsurjective refinements in different dimensions. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.refinedCoverCancellation_comp (d := 2) (e := 0)
  unitOperations unitGeometry operations geometry s3Span
  (fun x : PEmpty => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => x.elim)

/-- Equality after an empty refinement is retained without claiming global faithfulness there. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.mapIso_refinedCommon (d := 2)
  unitOperations unitGeometry operations geometry s3Span s3Span
  (fun x : PEmpty => x.elim) (fun x => x.elim)
  (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => x.elim) s3SpanTransformationG

/-- The actual native identity law includes an empty span between different dimensions. -/
example := SquareKit.SmoothNativeAnafunctor.Comparison.nativeMap_ident
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1)
  (SquareKit.SmoothNativeAnafunctor.ofBibundle emptyOperations (emptyGeometry 2)
    emptyOperations (emptyGeometry 1) emptyP)

example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationIso
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyP (𝟙 _)

/-- Empty total spaces also carry the derived stack-map comparison. -/
example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.trivializationModificationIso
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyP

example := SquareKit.SmoothNativeAnafunctor.ObjectComparison.inverse_nativeObjectComparison
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyP

/-- Actual pullback composition permits empty covers across independent dimensions. -/
example := SquareKit.SmoothNativeAnafunctor.Composition.tensorComparison
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1) emptyOperations
  (SquareKit.SmoothNativeAnafunctor.ofBibundle emptyOperations (emptyGeometry 2)
    emptyOperations (emptyGeometry 1) emptyP)
  (SquareKit.SmoothNativeAnafunctor.Composition.identity emptyOperations (emptyGeometry 1))
  (emptyGeometry 1)

def emptyPresentation (n : ℕ) : SquareKit.SmoothNativeAnafunctor.Presentation where
  dimension := n
  Objects := PEmpty
  Arrows := PEmpty
  operations := emptyOperations
  geometry := emptyGeometry n

abbrev emptyCoverSpan : emptyPresentation 2 ⟶ emptyPresentation 1 :=
  SquareKit.SmoothNativeAnafunctor.ofBibundle emptyOperations (emptyGeometry 2)
    emptyOperations (emptyGeometry 1) emptyP

/-- Triangle coherence includes an actual empty cover between independently chosen dimensions. -/
example := CategoryTheory.Bicategory.triangle emptyCoverSpan (𝟙 (emptyPresentation 1))

/-- Properness reflection also retains empty covers with independent model dimensions. -/
example := SquareKit.SmoothNativeGroupoid.Properness.pullback_iff (m := 2) (n := 0)
  emptyOperations (emptyGeometry 2) (id : PEmpty → PEmpty) (fun x => x.elim) (fun x => x.elim)

/-- Biprincipal properness transport retains independent dimensions even on empty carriers. -/
example := SquareKit.SmoothNativeBibundle.Properness.proper_iff (m := 2) (n := 1)
  emptyOperations (emptyGeometry 2) emptyOperations (emptyGeometry 1)
  SmoothNativeBibundle.emptyBoth SmoothNativeBibundle.emptyBoth_leftPrincipal

end EmptyRefinement

end Noncommutative
end Examples.SmoothNativeBibundleTensor
