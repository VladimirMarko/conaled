import SquareKit.SmoothNativeActionComparison
import SquareKit.SmoothClutchingRealization
import SquareKit.SmoothTorsorReconstructionRecovery
import Examples.SmoothNativeBibundleTensor
import Examples.PrincipalBibundle
import Examples.PrincipalBibundleNoninvertible
import Examples.SmoothDoubleOriginManifold
import Examples.SmoothTransverseRealization

/-! Global clutching and ineffective isotropy through native bibundle comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.SmoothNativeBibundleGlobal
open CategoryTheory CategoryTheory.Limits Opposite SquareKit ManifoldRealization
open scoped Manifold ContDiff CategoryTheory.Pseudofunctor.StrongTrans
open Orbifolds.QuarterTurn

local instance (T : Type) [Group T] (n : ℕ) : MulAction T (Space n) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
local instance : TopologicalSpace C4 := ⊥
local instance : DiscreteTopology C4 := ⟨rfl⟩

abbrev smooth (T : Type) [Group T] (n : ℕ := 1) : ∀ g : T, ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (fun x : Space n => g • x) := fun _ => contMDiff_id
abbrev native (T : Type) [Group T] [TopologicalSpace T] [DiscreteTopology T] (n : ℕ := 1) :=
  SmoothNativeGroupoid.Action.operations (n := n) (G := T) (M := Space n)
abbrev geometry (T : Type) [Group T] [TopologicalSpace T] [DiscreteTopology T] (n : ℕ := 1) :=
  SmoothNativeGroupoid.Action.geometry (smooth T n)
abbrev realized (T : Type) [Group T] [TopologicalSpace T] [DiscreteTopology T] (n : ℕ := 1) :=
  SmoothNativeGroupoid.Realization.operations (native T n) (geometry T n)
abbrev action (T : Type) [Group T] (n : ℕ := 1) := SmoothActionGroupoid.action (smooth T n)
abbrev base := SmoothClutching.base

def baseValue : base ⟶ object 1 (Space 1) :=
  pushout.desc
    (SmoothManifoldAction.hat (U := SmoothClutching.line) (fun _ => (0 : Space 1)) contMDiff_const)
    (SmoothManifoldAction.hat (U := SmoothClutching.line) (fun _ => (0 : Space 1)) contMDiff_const) rfl

/-- The original global clutching torsor, with a trivial target value; no section is chosen. -/
def torsorObject : SheafActionQuotient.Object (action C4) base where
  torsor := Examples.SheafTorsorCocycle.Clutching.datum.glue.obj
  value x _ := baseValue.hom.app x.obj x.val
  natural f _ := by
    rw [← NatTrans.naturality_apply baseValue.hom f.hom]
    exact congrArg (baseValue.hom.app _) f.map_val
  equivariant x g p := (SmoothNativeGroupoid.Action.Comparison.act_of_trivial (smooth C4)
    (fun _ _ => rfl) x.obj g _).symm

def decoding : SheafGroupoid.Bundle.Principal (realized C4) base ≌
    SheafActionQuotient.Object (action C4) base :=
  (SmoothNativeGroupoid.Action.Comparison.bundleEquivalence (smooth C4) base).trans
    (PrincipalBibundle.actionRecovery (action C4) base)

def bundle := decoding.inverse.obj torsorObject
def decodedComparison : decoding.functor.obj bundle ≅ torsorObject := decoding.counitIso.app torsorObject

theorem decoded_no_section :
    ¬ Nonempty (SplitSheaf.Tm (decoding.functor.obj bundle).torsor.family) := by
  rintro ⟨s⟩
  exact Examples.SheafTorsorCocycle.Clutching.no_section
    ⟨SheafTorsor.sectionOfArrow ((SheafTorsor.ofSection _ s).comp decodedComparison.hom.torsorArrow)⟩

/-- A group homomorphism gives the actual smooth arrow map on the trivial action groupoids. -/
def groupMap {T U : Type} [Group T] [Group U] [TopologicalSpace T] [DiscreteTopology T]
    [TopologicalSpace U] [DiscreteTopology U] (φ : T →* U) (n : ℕ := 1) :
    SmoothNativeGroupoid.Functor (m := n) (n := n) (native T n) (native U n) where
  obj := id
  map a := (φ a.1,a.2)
  obj_smooth := contMDiff_id
  map_smooth := SmoothActionGroupoid.pair_smooth (fun a : SmoothActionGroupoid.ArrowModel (d := n) (G := T) (M := Space n) => φ a.1) (fun a => a.2)
    ((continuous_of_discreteTopology : Continuous φ).comp continuous_fst)
    SmoothActionGroupoid.source_smooth
  source _ := rfl
  target _ := rfl
  unit _ := Prod.ext φ.map_one rfl
  composition a b _ := Prod.ext (φ.map_mul b.1 a.1) rfl

abbrev diagonal := groupMap ((MonoidHom.id C4).prod (MonoidHom.id C4))
abbrev projection := groupMap (MonoidHom.fst C4 C4)

theorem diagonal_projection : diagonal.comp projection = SmoothNativeGroupoid.Functor.ident (native C4) := by
  apply SmoothNativeGroupoid.Functor.ext <;> rfl

abbrev inclusionSheaf := SheafGroupoid.Bibundle.functorBibundle
  (SmoothNativeGroupoid.Functor.realizedTransformation (geometry C4) (geometry (C4 × C4)) diagonal)
abbrev projectionSheaf := SheafGroupoid.Bibundle.functorBibundle
  (SmoothNativeGroupoid.Functor.realizedTransformation (geometry (C4 × C4)) (geometry C4) projection)
abbrev inclusion := SmoothNativeBibundle.Recovery.bibundle (native C4) (geometry C4) inclusionSheaf
abbrev retraction := SmoothNativeBibundle.Recovery.bibundle (native (C4 × C4)) (geometry (C4 × C4)) projectionSheaf
abbrev composite := SmoothNativeBibundle.Tensor.bibundle (native C4) (geometry C4)
  (native (C4 × C4)) (geometry (C4 × C4)) (native C4) (geometry C4) inclusion retraction

/-- The actual geometric tensor recovers the identity via the native diagonal/projection equation. -/
def compositeComparison : SmoothNativeBibundle.Realization.toBibundle (native C4) (geometry C4) composite ≅
    SheafGroupoid.Bibundle.identity (realized C4) :=
  SmoothNativeBibundle.Tensor.comparison (native C4) (geometry C4)
    (native (C4 × C4)) (geometry (C4 × C4)) (native C4) (geometry C4) inclusion retraction ≪≫
  asIso (SheafGroupoid.Bibundle.map
    (SmoothNativeBibundle.Recovery.counitIso (native C4) (geometry C4) inclusionSheaf).hom
    (SmoothNativeBibundle.Recovery.counitIso (native (C4 × C4)) (geometry (C4 × C4)) projectionSheaf).hom) ≪≫
  SmoothNativeGroupoid.Functor.realizedBibundleComp (geometry C4) (geometry (C4 × C4)) (geometry C4)
    diagonal projection ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (eqToIso (congrArg (SmoothNativeGroupoid.Functor.realizedTransformation (geometry C4) (geometry C4))
      diagonal_projection)) ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (SmoothNativeGroupoid.Action.Comparison.identityTransformation (smooth C4)) ≪≫
  SheafGroupoid.Bibundle.functorBibundleUnit

abbrev compositeBundle := (SheafGroupoid.Bibundle.tensorComponent
  (SmoothNativeBibundle.Realization.toBibundle (native C4) (geometry C4) composite)).obj bundle

def compositeBundleComparison : compositeBundle ≅ bundle :=
  (Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (SheafGroupoid.Bundle.pseudofunctor (realized C4))
    (SheafGroupoid.Bundle.pseudofunctor (realized C4)) (.mk (op base))).mapIso
      (SheafGroupoid.Bibundle.concreteStackAssignment.mapIso compositeComparison ≪≫
        SheafGroupoid.Bibundle.tensorStackUnit))).app bundle

def compositeDecodedComparison : decoding.functor.obj compositeBundle ≅ torsorObject :=
  decoding.functor.mapIso compositeBundleComparison ≪≫ decodedComparison

/-- The global torsor still has no section after the actual native balanced tensor. -/
theorem composite_no_section :
    ¬ Nonempty (SplitSheaf.Tm (decoding.functor.obj compositeBundle).torsor.family) := by
  rintro ⟨s⟩
  exact Examples.SheafTorsorCocycle.Clutching.no_section
    ⟨SheafTorsor.sectionOfArrow ((SheafTorsor.ofSection _ s).comp compositeDecodedComparison.hom.torsorArrow)⟩

/-- The chosen native associator acts on the same globally glued input bundle. -/
def tripleAssociativity :=
  (Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation
    (SheafGroupoid.Bundle.pseudofunctor (realized C4))
    (SheafGroupoid.Bundle.pseudofunctor (realized (C4 × C4))) (.mk (op base))).mapIso
      (SheafGroupoid.Bibundle.concreteStackAssignment.mapIso (asIso
        (SmoothNativeBibundle.Map.Realization.toSheafMap (native C4) (geometry C4)
          (SmoothNativeBibundle.Tensor.associator (native C4) (geometry C4)
            (native (C4 × C4)) (geometry (C4 × C4)) (native C4) (geometry C4)
            inclusion retraction (native (C4 × C4)) (geometry (C4 × C4)) inclusion)))))).app bundle

/-- The recovered native diagonal bibundle also returns through its actual total-space anafunctor. -/
example := SmoothNativeAnafunctor.ObjectComparison.nativeObjectComparison
  (native C4) (geometry C4) (native (C4 × C4)) (geometry (C4 × C4)) inclusion

/-- Its actual cover-span composite compares to the same balanced tensor. -/
example := SmoothNativeAnafunctor.Composition.tensorComparison
  (native C4) (geometry C4) (native (C4 × C4)) (geometry (C4 × C4)) (native C4)
  (SmoothNativeAnafunctor.ofBibundle (native C4) (geometry C4)
    (native (C4 × C4)) (geometry (C4 × C4)) inclusion)
  (SmoothNativeAnafunctor.ofBibundle (native (C4 × C4)) (geometry (C4 × C4))
    (native C4) (geometry C4) retraction) (geometry C4)

namespace Ineffective
abbrev source := native C4 0
abbrev target := native PUnit 0
abbrev sourceGeometry := geometry C4 0
abbrev targetGeometry := geometry PUnit 0
abbrev sourceSheaf := realized C4 0
abbrev targetSheaf := realized PUnit 0
abbrev collapse := groupMap (1 : C4 →* PUnit) 0
abbrev includeGroup := groupMap (1 : PUnit →* C4) 0
abbrev collapseTransformation := SmoothNativeGroupoid.Functor.realizedTransformation
  sourceGeometry targetGeometry collapse
abbrev point := object 0 (Space 0)
def basePoint : sourceSheaf.Object point := ⟨𝟙 point⟩

/-- Distinct isotropy loops are actual represented native arrow maps. -/
def loop (g : C4) : basePoint ⟶ basePoint where
  map := ManifoldRealization.map (SmoothActionGroupoid.sheet (d := 0) (M := Space 0) g)
    (SmoothActionGroupoid.sheet_smooth g)
  source := by
    change ManifoldRealization.map _ _ ≫ ManifoldRealization.map _ _ = 𝟙 point
    rw [← ManifoldRealization.map_comp]
    exact ManifoldRealization.map_id
  target := by
    change ManifoldRealization.map _ _ ≫ ManifoldRealization.map _ _ = 𝟙 point
    rw [← ManifoldRealization.map_comp]
    exact ManifoldRealization.map_id

theorem loop_injective : Function.Injective loop := by
  intro g h he
  have hh := ManifoldRealization.map_injective _ _
    (congrArg SheafGroupoid.Operations.Arrow.map he)
  exact congrArg (fun f => (f (0 : Space 0)).1) hh

theorem quarterTurn_loop_ne : loop quarterTurn ≠ loop 1 :=
  fun he => Examples.SmoothTorsors.quarterTurn_ne_one (loop_injective he)

theorem collapse_loop (g h : C4) :
    (StackDescentTransformation.component collapseTransformation point).map (loop g) =
      (StackDescentTransformation.component collapseTransformation point).map (loop h) := by
  apply SheafGroupoid.Operations.Arrow.ext
  change ManifoldRealization.map _ _ ≫ ManifoldRealization.map _ _ =
    ManifoldRealization.map _ _ ≫ ManifoldRealization.map _ _
  rw [← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  rfl

abbrev collapseSheaf := SheafGroupoid.Bibundle.functorBibundle collapseTransformation
abbrev collapseNative := SmoothNativeBibundle.Recovery.bibundle source sourceGeometry collapseSheaf

/-- A native tensor inverse would force faithfulness on the distinct isotropy loops. -/
theorem no_tensorInverse : ¬ Nonempty (SmoothNativeBibundle.Tensor.TensorInverse
    source sourceGeometry target targetGeometry collapseNative) := by
  rintro ⟨i⟩
  have ff := ((i.realized source sourceGeometry target targetGeometry collapseNative).sourceFullyFaithful
    _ point).ofIso (SheafGroupoid.Bibundle.componentIso
      (SheafGroupoid.Bibundle.sourceIso
        (SmoothNativeBibundle.Recovery.counitIso source sourceGeometry collapseSheaf)) point)
  have ff' := ff.ofIso (SheafGroupoid.Bibundle.componentIso
    (SheafGroupoid.Bibundle.reconstructionIso
      (collapseTransformation ≫ SheafGroupoid.Bundle.unit targetSheaf)).symm point)
  apply quarterTurn_loop_ne
  apply ff'.map_injective
  exact congrArg (SheafGroupoid.Bundle.regularFunctor targetSheaf).map (collapse_loop quarterTurn 1)

theorem not_leftPrincipal : ¬ collapseNative.LeftPrincipal :=
  fun h => no_tensorInverse ((SmoothNativeBibundle.Tensor.leftPrincipal_iff_tensorInverse
    source sourceGeometry target targetGeometry collapseNative).mp h)

theorem no_stackEquivalence : ¬ ∃ e : CategoryTheory.Bicategory.Equivalence
    (SheafGroupoid.Bundle.pseudofunctor sourceSheaf) (SheafGroupoid.Bundle.pseudofunctor targetSheaf),
    e.hom = SheafGroupoid.Bibundle.tensorTransformation
      (SmoothNativeBibundle.Realization.toBibundle source sourceGeometry collapseNative) :=
  fun h => not_leftPrincipal ((SmoothNativeBibundle.Tensor.leftPrincipal_iff_stackEquivalence
    source sourceGeometry target targetGeometry collapseNative).mpr h)

/-- The same collapse is an equivalence on chart orbit classes at every sheaf parameter.
This statement does not identify global torsor classes. -/
def orbitEquiv (X : Sheaf SmoothOpenSite.topology Type) :
    Quotient (isIsomorphicSetoid (sourceSheaf.Object X)) ≃
      Quotient (isIsomorphicSetoid (targetSheaf.Object X)) where
  toFun := Quotient.map (SmoothNativeGroupoid.Functor.realizedFunctor sourceGeometry targetGeometry collapse X).obj
    (fun _ _ ⟨i⟩ => ⟨(SmoothNativeGroupoid.Functor.realizedFunctor sourceGeometry targetGeometry collapse X).mapIso i⟩)
  invFun := Quotient.map (SmoothNativeGroupoid.Functor.realizedFunctor targetGeometry sourceGeometry includeGroup X).obj
    (fun _ _ ⟨i⟩ => ⟨(SmoothNativeGroupoid.Functor.realizedFunctor targetGeometry sourceGeometry includeGroup X).mapIso i⟩)
  left_inv q := Quotient.inductionOn q (fun x => by
    apply Quotient.sound
    apply Nonempty.intro
    apply eqToIso
    cases x
    simp only [SmoothNativeGroupoid.Functor.realizedFunctor, groupMap, ManifoldRealization.map_id]
    congr 1)
  right_inv q := Quotient.inductionOn q (fun x => by
    apply Quotient.sound
    apply Nonempty.intro
    apply eqToIso
    cases x
    simp only [SmoothNativeGroupoid.Functor.realizedFunctor, groupMap, ManifoldRealization.map_id]
    congr 1)

end Ineffective

namespace NativeClutching
abbrev BaseManifold := SmoothClutchingRealization.Manifold
abbrev baseIso := SmoothClutchingRealization.baseIso
abbrev torsor := SheafTorsor.reindex torsorObject.torsor baseIso.hom
abbrev Total := SmoothTorsorReconstruction.Total torsor
local instance : ChartedSpace (Space 1) Total := SmoothTorsorReconstruction.chartedSpace torsor
local instance : IsManifold (modelWithCorners 1) ∞ Total := SmoothTorsorReconstruction.isManifold torsor
abbrev ordinary := SmoothTorsorReconstruction.bundle torsor

theorem torsor_no_section : ¬ Nonempty (SplitSheaf.Tm torsor.family) := by
  rintro ⟨s⟩
  have ht : SplitSheaf.tySub torsor.family baseIso.inv = torsorObject.torsor.family := by
    change SplitSheaf.tySub (SplitSheaf.tySub torsorObject.torsor.family baseIso.hom) baseIso.inv = _
    rw [SplitSheaf.tySub_comp, Iso.inv_hom_id, SplitSheaf.tySub_id]
  exact Examples.SheafTorsorCocycle.Clutching.no_section
    ⟨SplitSheaf.transport ht (SplitSheaf.tmSub s baseIso.inv)⟩

/-- The actual globally reconstructed total admits no continuous section over the non-Hausdorff base. -/
theorem no_continuous_section : ¬ ∃ s : BaseManifold → Total,
    Continuous s ∧ ∀ b, ordinary.projection (s b) = b := by
  rintro ⟨s,hs,hp⟩
  have he : ordinary.projection ∘ s = id := funext hp
  have hsm : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ s :=
    SmoothEtalePullback.smooth_of_etale_comp
      (SmoothTorsorReconstruction.projectionSheets torsor).localDiffeomorph s hs (he ▸ contMDiff_id)
  let k := ManifoldRealization.map s hsm ≫ (SmoothTorsorReconstruction.reconstructedTotalIso torsor).hom
  have hk : k ≫ SplitSheaf.p torsor.family = 𝟙 (object 1 BaseManifold) := by
    rw [Category.assoc, SmoothTorsorReconstruction.reconstructedTotalIso_projection, ← ManifoldRealization.map_comp]
    simpa only [he] using (ManifoldRealization.map_id (M := BaseManifold) (n := 1))
  exact torsor_no_section ⟨(SplitSheaf.terms torsor.family).symm ⟨k,hk⟩⟩

example : ¬ T2Space BaseManifold := SmoothClutchingRealization.not_hausdorff

/-- The global clutching total carries the native right action with inverse labels. -/
def rightAction : SmoothNativePrincipalBundle.RightAction (m := 1) (B := BaseManifold) (E := Total)
    (native C4) (geometry C4) where
  projection := ordinary.projection
  projection_smooth := ordinary.smooth_projection
  anchor _ := 0
  anchor_smooth := contMDiff_const
  act q := q.val.2.1⁻¹ • q.val.1
  act_smooth := by
    let ha : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ (fun _ : Total => (0 : Space 1)) := contMDiff_const
    let ht := (geometry C4).target_etale
    have hp := (SmoothEtalePullback.sheets ha ht).smooth_proj (n := 1)
    have hq := (SmoothEtalePullback.model_second_smooth ha ht).continuous
    exact (SmoothActionGroupoid.target_smooth ordinary.smooth_action).comp
      (SmoothActionGroupoid.pair_smooth
        (fun q : SmoothEtalePullback.Model ha ht => q.val.2.1⁻¹) (fun q => q.val.1)
        ((continuous_of_discreteTopology : Continuous (fun g : C4 => g⁻¹)).comp
          (continuous_fst.comp hq)) hp)
  invariant q := ordinary.invariant _ _
  act_anchor q := q.property
  act_unit e := by change (1 : C4)⁻¹ • e = e; simp
  act_comp e g h _ _ := by
    change (h.1 * g.1)⁻¹ • e = g.1⁻¹ • (h.1⁻¹ • e)
    rw [mul_inv_rev, mul_smul]

/-- The native principal input is proved from the actual reconstructed local sheets. -/
def principal : SmoothNativePrincipalBundle.Principal (m := 1) (B := BaseManifold) (E := Total)
    (native C4) (geometry C4) where
  toRightAction := rightAction
  projection_etale := (SmoothTorsorReconstruction.projectionSheets torsor).localDiffeomorph
  projection_surjective := ordinary.projection_surjective
  unique_arrows x y hxy := by
    obtain ⟨g,hg⟩ := ordinary.exists_smul_eq y x hxy.symm
    refine ⟨⟨(g⁻¹,0),rfl⟩, ?_, ?_⟩
    · change (g⁻¹)⁻¹ • y = x
      simpa only [inv_inv] using hg
    · intro a ha
      apply Subtype.ext
      apply Prod.ext
      · have hi : a.val.1⁻¹ = g := ordinary.action_free _ _ y (ha.trans hg.symm)
        simpa only [inv_inv] using congrArg (fun k : C4 => k⁻¹) hi
      · exact a.property.symm

abbrev source := SmoothNativeGroupoid.Unit.operations BaseManifold
abbrev sourceGeometry := SmoothNativeGroupoid.Unit.geometry (n := 1) BaseManifold
abbrev bibundle := SmoothNativeBibundle.Unit.bibundle principal

/-- Global object recovery uses the actual total-space cover, with no global section. -/
example := SmoothNativeAnafunctor.ObjectComparison.nativeObjectComparison
  source sourceGeometry (native C4) (geometry C4) bibundle

abbrev firstLeg := SmoothNativeBibundle.Tensor.bibundle source sourceGeometry
  (native C4) (geometry C4) (native (C4 × C4)) (geometry (C4 × C4)) bibundle inclusion
abbrev TwiceTotal := SmoothNativeBibundle.Tensor.Total source sourceGeometry
  (native (C4 × C4)) (geometry (C4 × C4)) (native C4) (geometry C4) firstLeg retraction
abbrev twice := SmoothNativeBibundle.Tensor.bibundle source sourceGeometry
  (native (C4 × C4)) (geometry (C4 × C4)) (native C4) (geometry C4) firstLeg retraction

def compositeToIdentity : SmoothNativeBibundle.Map composite
    (SmoothNativeBibundle.Tensor.identity (native C4) (geometry C4)) :=
  SmoothNativeBibundle.Map.Realization.fromSheafMap (native C4) (geometry C4)
    (compositeComparison.hom ≫ (SmoothNativeBibundle.Tensor.identityComparison (native C4) (geometry C4)).inv)

/-- Associativity, the actual diagonal/projection map and the native unitor recover the global carrier. -/
def twiceMap : SmoothNativeBibundle.Map twice bibundle :=
  (SmoothNativeBibundle.Tensor.associator source sourceGeometry (native C4) (geometry C4)
    (native (C4 × C4)) (geometry (C4 × C4)) bibundle inclusion (native C4) (geometry C4) retraction).comp
  ((SmoothNativeBibundle.Tensor.map source sourceGeometry (native C4) (geometry C4)
    (native C4) (geometry C4) bibundle composite (SmoothNativeBibundle.Map.ident bibundle)
      compositeToIdentity).comp
    (SmoothNativeBibundle.Tensor.rightUnitor source sourceGeometry (native C4) (geometry C4) bibundle))

def recoveredTotalDiffeomorph : Diffeomorph (modelWithCorners 1) (modelWithCorners 1) TwiceTotal Total ∞ :=
  twiceMap.toMap.diffeomorph

/-- Recovery is over the original global base, not merely a diffeomorphism of bare total spaces. -/
theorem recovered_projection (x : TwiceTotal) :
    ordinary.projection (recoveredTotalDiffeomorph x) = twice.right.projection x := twiceMap.projection x

/-- Both actual balanced tensors retain the global obstruction to a continuous section. -/
theorem twice_no_continuous_section : ¬ ∃ s : BaseManifold → TwiceTotal,
    Continuous s ∧ ∀ b, twice.right.projection (s b) = b := by
  rintro ⟨s,hs,hp⟩
  apply no_continuous_section
  exact ⟨twiceMap.toFun ∘ s,twiceMap.smooth.continuous.comp hs,
    fun b => (twiceMap.projection (s b)).trans (hp b)⟩

end NativeClutching

namespace Nonreduced
open SquareKit.SmoothPresentationSite SquareKit.SmoothGeometricKL
abbrev G := SmoothNativeBibundleTensor.unitOperations
abbrev SG := SmoothNativeBibundleTensor.unitGeometry
abbrev P := SmoothNativeBibundleTensor.unitPair
abbrev Raw := SmoothNativeBibundle.Tensor.Raw G SG G SG G SG P P
abbrev Total := SmoothNativeBibundle.Tensor.Total G SG G SG G SG P P
abbrev tensor := SmoothNativeBibundle.Tensor.bibundle G SG G SG G SG P P
abbrev stage := SmoothCoordinatePullbacks.stage
abbrev d := SmoothCoordinatePullbacks.d

def diagonal (x : Space 1) : Raw := ⟨(x,x),rfl⟩
theorem diagonal_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ diagonal :=
  SmoothEtalePullback.modelLift_smooth P.right.anchor_smooth P.right.projection_etale
    id id (fun _ => rfl) contMDiff_id continuous_id

def family : object 1 (Space 1) ⟶ object 1 Total :=
  ManifoldRealization.map
    (SmoothNativeBibundle.Tensor.quotientMap G SG G SG G SG P P ∘ diagonal)
    ((SmoothNativeBibundle.Tensor.quotientMap_smooth G SG G SG G SG P P).comp diagonal_smooth)

def readBase : object 1 Total ⟶ SmoothOpenSite.scalarPower 1 :=
  ManifoldRealization.map tensor.right.projection tensor.right.projection_smooth ≫
    (SmoothTransverseRealization.fullSpaceIso 1).hom

theorem family_readBase : family ≫ readBase = (SmoothTransverseRealization.fullSpaceIso 1).hom := by
  dsimp only [family,readBase]
  rw [← Category.assoc, ← ManifoldRealization.map_comp]
  have he : tensor.right.projection ∘
      (SmoothNativeBibundle.Tensor.quotientMap G SG G SG G SG P P ∘ diagonal) = id := by
    funext x
    exact congrFun (SmoothNativeBibundle.Tensor.quotientMap_projection G SG G SG G SG P P) (diagonal x)
  simp only [he, ManifoldRealization.map_id, Category.id_comp]

/-- A nonzero infinitesimal enters through the actual balanced quotient map. -/
def nilpotent : (object 1 Total).obj.obj (atStage stage) :=
  family.hom.app (atStage stage)
    ((SmoothTransverseRealization.fullSpaceIso 1).inv.hom.app (atStage stage) (fun _ => 1+d))

theorem nilpotent_base : readBase.hom.app (atStage stage) nilpotent = (fun _ => 1+d) := by
  have h := congrArg (fun k : object 1 (Space 1) ⟶ SmoothOpenSite.scalarPower 1 =>
    k.hom.app (atStage stage)
      ((SmoothTransverseRealization.fullSpaceIso 1).inv.hom.app (atStage stage) (fun _ => 1+d))) family_readBase
  exact h.trans (congrArg (fun k : SmoothOpenSite.scalarPower 1 ⟶ SmoothOpenSite.scalarPower 1 =>
    k.hom.app (atStage stage) (fun _ => 1+d)) (SmoothTransverseRealization.fullSpaceIso 1).inv_hom_id)

theorem nilpotent_not_real_base : readBase.hom.app (atStage stage) nilpotent 0 ≠ 1 := by
  rw [nilpotent_base]
  exact fun h => SmoothCoordinatePullbacks.d_nonzero (add_left_cancel (h.trans (add_zero 1).symm))

theorem nilpotent_restrict (r : stage ⟶ stage) :
    readBase.hom.app (atStage stage) ((object 1 Total).obj.map (stageMap r) nilpotent) 0 =
      1 + smoothMap r d := by
  have h := congrFun (NatTrans.naturality_apply readBase.hom (stageMap r) nilpotent) 0
  rw [nilpotent_base] at h
  change _ = smoothMap r (1+d) at h
  rw [(smoothMap r).map_add] at h
  exact h.trans (congrArg (fun z => z + smoothMap r d) (smoothMap r).toAlgHom.map_one)

theorem nilpotent_double : readBase.hom.app (atStage stage)
    ((object 1 Total).obj.map (stageMap SmoothCoordinatePullbacks.doubleInfinitesimal) nilpotent) 0 = 1+(d+d) := by
  rw [nilpotent_restrict, SmoothCoordinatePullbacks.doubleInfinitesimal_d]

theorem nilpotent_composite : readBase.hom.app (atStage stage)
    ((object 1 Total).obj.map
      (stageMap (SmoothCoordinatePullbacks.doubleInfinitesimal ≫ SmoothCoordinatePullbacks.kill)) nilpotent) 0 = 1 := by
  rw [nilpotent_restrict]
  change 1 + smoothMap SmoothCoordinatePullbacks.kill (smoothMap SmoothCoordinatePullbacks.doubleInfinitesimal d) = 1
  rw [SmoothCoordinatePullbacks.doubleInfinitesimal_d, (smoothMap SmoothCoordinatePullbacks.kill).map_add,
    SmoothCoordinatePullbacks.kill_d, zero_add, add_zero]

end Nonreduced

namespace NonHausdorff
open Examples.SmoothDoubleOriginManifold Examples.SmoothNativeGroupoid

/-- This is the actual smooth cover from the doubled-origin line. -/
theorem coverEtale : IsLocalDiffeomorph (modelWithCorners 1) (modelWithCorners 1) ∞ coordinate := sheets.localDiffeomorph

theorem cover_surjective : Function.Surjective coordinate :=
  fun x => ⟨Examples.SmoothDoubleOriginManifold.inclusion false x, coordinate_inclusion false x⟩

abbrev groupoid := SmoothNativeGroupoid.Pullback.operations operations Examples.SmoothNativeGroupoid.geometry coordinate coverEtale

/-- Properness of the full arrow map survives this cover despite the non-Hausdorff object manifold. -/
theorem proper : SmoothNativeGroupoid.Properness.Proper groupoid :=
  SmoothNativeGroupoid.Properness.pullback operations Examples.SmoothNativeGroupoid.geometry coordinate coverEtale
    SmoothNativeBibundleTensor.s3_proper

theorem objects_not_hausdorff : ¬ T2Space D := not_t2Space

example := SmoothNativeGroupoid.Properness.pullback_iff operations Examples.SmoothNativeGroupoid.geometry coordinate coverEtale cover_surjective

end NonHausdorff
end Examples.SmoothNativeBibundleGlobal
