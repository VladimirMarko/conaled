import SquareKit.SmoothNativeAnafunctorComparisonCoherence

/-! Object recovery from the actual total-space cover and smooth division. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor.ObjectComparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff CategoryTheory.Pseudofunctor.StrongTrans
private def recoveryUnit {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (R : D ⥤ C) (hF : F.FullyFaithful) (e : R ⋙ F ≅ 𝟭 D) :
    𝟭 C ≅ F ⋙ R :=
  NatIso.ofComponents (fun S => (hF.preimageIso (e.app (F.obj S))).symm) (fun f => by
    apply hF.map_injective
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_map,
      CategoryTheory.Functor.comp_map, Iso.symm_hom, Functor.FullyFaithful.preimageIso_inv,
      Functor.FullyFaithful.map_preimage]
    exact e.inv.naturality (F.map f))

private def recoveryEquivalence {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (R : D ⥤ C) (hF : F.FullyFaithful) (e : R ⋙ F ≅ 𝟭 D) : C ≌ D where
  functor := F
  inverse := R
  unitIso := recoveryUnit F R hF e
  counitIso := e
  functor_unitIso_comp S := by
    change F.map (hF.preimage (e.app (F.obj S)).inv) ≫ (e.app (F.obj S)).hom = _
    rw [Functor.FullyFaithful.map_preimage, Iso.inv_hom_id]

variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (P : SmoothNativeBibundle.Bibundle (E := E) G SG H SH)
  {X : Sheaf SmoothOpenSite.topology Type} (u : X ⟶ object m E)

abbrev pulledPrincipal := SheafGroupoid.Bundle.reindex
  (SmoothNativeBibundle.Realization.toBibundle G SG P).right
  (u ≫ SmoothNativeBibundle.Realization.projection G SG P)
abbrev anchorObject : (Realization.operations H SH).Object X :=
  ⟨u ≫ SmoothNativeBibundle.Realization.anchor G SG P⟩

/-- The chosen total-space lift itself is a point of the pulled-back principal bundle. -/
def tautologicalPoint : SheafGroupoid.Bundle.PointTerm (pulledPrincipal G SG H SH P u)
    (anchorObject G SG H SH P u) where
  val z := ⟨u.hom.app z.obj z.val, rfl⟩
  natural {x y} f := by
    apply Subtype.ext
    change (object m E).obj.map f.hom (u.hom.app x.obj x.val) = u.hom.app y.obj y.val
    exact (NatTrans.naturality_apply u.hom f.hom x.val).symm.trans
      (congrArg (u.hom.app y.obj) f.map_val)

/-- Right principality turns the actual tautological point into a regular-bundle isomorphism. -/
def trivializationIso : SheafGroupoid.Bundle.regular (Realization.operations H SH)
    (anchorObject G SG H SH P u) ≅ pulledPrincipal G SG H SH P u :=
  asIso (SheafGroupoid.Bundle.pointMap (pulledPrincipal G SG H SH P u)
    (anchorObject G SG H SH P u) (tautologicalPoint G SG H SH P u))

/-- The regular identity is sent to the given lift, on every sheaf stage. -/
theorem trivialization_identity (z : X.obj.Elements) :
    ((trivializationIso G SG H SH P u).hom.hom.app
      (SheafGroupoid.Bundle.point (Realization.operations H SH) X z
        (SheafGroupoid.Bundle.value (Realization.operations H SH) (anchorObject G SG H SH P u) z))
      (SheafGroupoid.Bundle.regularIdentity (Realization.operations H SH) (anchorObject G SG H SH P u) z)).val =
      u.hom.app z.obj z.val := by
  have h := SheafGroupoid.Bundle.pointMap_identity (pulledPrincipal G SG H SH P u)
    (anchorObject G SG H SH P u) (tautologicalPoint G SG H SH P u) z
  exact congrArg Subtype.val h

/-- The tautological point is stable under arbitrary sheaf-parameter substitution. -/
theorem tautologicalPoint_reindex {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    tautologicalPoint G SG H SH P (r ≫ u) = SplitSheaf.tmSub (tautologicalPoint G SG H SH P u) r := by
  apply SplitPresheaf.Tm.ext
  rfl

/-- The regular-bundle trivialization commutes with arbitrary parameter substitution. -/
theorem trivializationIso_reindex {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    (SheafGroupoid.Bundle.restriction r).mapIso (trivializationIso G SG H SH P u) =
      trivializationIso G SG H SH P (r ≫ u) := by
  apply Iso.ext
  apply SheafGroupoid.Bundle.Map.ext
  rfl

/-- The source lift and the original arrow form the actual left action-domain point. -/
def coverLeftPair (a : CoverArrow G SG H SH P) : P.LeftDomain := a.val.1

theorem coverLeftPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (coverLeftPair G SG H SH P) :=
  (SmoothEtalePullback.sheets
    (Pullback.sourceArrowTarget_etale G SG P.right.projection P.right.projection_etale).contMDiff
    P.right.projection_etale).smooth_proj

/-- Smooth division supplies the actual compatible right action-domain point at the target lift. -/
def divisionActionPair (a : CoverArrow G SG H SH P) : P.right.ActionDomain :=
  ⟨(a.val.2, arrowMap G SG H SH P a), (arrowMap_target G SG H SH P a).symm⟩

theorem divisionActionPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (divisionActionPair G SG H SH P) :=
  SmoothEtalePullback.modelLift_smooth P.right.anchor_smooth SH.target_etale
    (Pullback.target G SG P.right.projection P.right.projection_etale) (arrowMap G SG H SH P)
    (fun a => (arrowMap_target G SG H SH P a).symm)
    (Pullback.target_etale G SG P.right.projection P.right.projection_etale).contMDiff
    (arrowMap_smooth G SG H SH P).continuous

/-- The smooth division equation holds as an equality of represented action maps. -/
theorem division_action_map :
    map (divisionActionPair G SG H SH P) (divisionActionPair_smooth G SG H SH P) ≫
      SmoothNativePrincipalBundle.Realization.act P.right.toRightAction =
    map (coverLeftPair G SG H SH P) (coverLeftPair_smooth G SG H SH P) ≫
      SmoothNativeBibundle.Realization.act G SG P := by
  change map _ _ ≫ map P.right.act P.right.act_smooth = map _ _ ≫ map P.left.act P.left.smooth
  rw [← map_comp, ← map_comp]
  congr 1
  exact funext (arrowMap_act G SG H SH P)

abbrev projectionFunctor (X : Sheaf SmoothOpenSite.topology Type) :=
  Functor.realizedFunctor (coverGeometry G SG H SH P) SG
    (Pullback.projection G SG P.right.projection P.right.projection_etale) X
abbrev divisionFunctor (X : Sheaf SmoothOpenSite.topology Type) :=
  Functor.realizedFunctor (coverGeometry G SG H SH P) SH (inducedFunctor G SG H SH P) X

variable {x y : (Realization.operations (coverOperations G SG H SH P) (coverGeometry G SG H SH P)).Object X}
  (g : x ⟶ y)

/-- At every generalized stage, the division arrow carries the target lift to the source left action. -/
theorem division_action :
    SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction y.map
      ((divisionFunctor G SG H SH P X).map g).map
      ((divisionFunctor G SG H SH P X).map g).target.symm =
    SmoothNativeBibundle.Realization.actionMap G SG P x.map
      ((projectionFunctor G SG H SH P X).map g).map
      ((projectionFunctor G SG H SH P X).map g).source.symm := by
  have hR : SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction y.map
      ((divisionFunctor G SG H SH P X).map g).map
      ((divisionFunctor G SG H SH P X).map g).target.symm =
      g.map ≫ map (divisionActionPair G SG H SH P) (divisionActionPair_smooth G SG H SH P) := by
    apply (SmoothNativePrincipalBundle.Realization.square P.right.toRightAction).hom_ext
    · rw [SmoothNativePrincipalBundle.Realization.actionPair_first]
      change y.map = (g.map ≫ map (divisionActionPair G SG H SH P) _) ≫
        map (fun q : P.right.ActionDomain => q.val.1) _
      rw [Category.assoc, ← map_comp]
      exact g.target.symm
    · rw [SmoothNativePrincipalBundle.Realization.actionPair_second]
      change g.map ≫ map (arrowMap G SG H SH P) _ =
        (g.map ≫ map (divisionActionPair G SG H SH P) _) ≫ map (fun q : P.right.ActionDomain => q.val.2) _
      rw [Category.assoc, ← map_comp]
      rfl
  have hL : SmoothNativeBibundle.Realization.actionPair G SG P x.map
      ((projectionFunctor G SG H SH P X).map g).map
      ((projectionFunctor G SG H SH P X).map g).source.symm =
      g.map ≫ map (coverLeftPair G SG H SH P) (coverLeftPair_smooth G SG H SH P) := by
    apply (SmoothNativeBibundle.Realization.square G SG P).hom_ext
    · rw [SmoothNativeBibundle.Realization.actionPair_first]
      change x.map = (g.map ≫ map (coverLeftPair G SG H SH P) _) ≫ map (fun q : P.LeftDomain => q.val.1) _
      rw [Category.assoc, ← map_comp]
      exact g.source.symm
    · rw [SmoothNativeBibundle.Realization.actionPair_second]
      change g.map ≫ map (Pullback.middle G SG P.right.projection P.right.projection_etale) _ =
        (g.map ≫ map (coverLeftPair G SG H SH P) _) ≫ map (fun q : P.LeftDomain => q.val.2) _
      rw [Category.assoc, ← map_comp]
      rfl
  rw [SmoothNativePrincipalBundle.Realization.actionMap, SmoothNativeBibundle.Realization.actionMap, hR, hL,
    Category.assoc, Category.assoc]
  exact congrArg (g.map ≫ ·) (division_action_map G SG H SH P)

/-- The tautological trivialization intertwines division with the original left action. -/
theorem trivialization_naturality :
    (SheafGroupoid.Bundle.regularFunctor (Realization.operations H SH)).map
        ((divisionFunctor G SG H SH P X).map g) ≫
      (trivializationIso G SG H SH P y.map).hom =
    (trivializationIso G SG H SH P x.map).hom ≫
      SheafGroupoid.Bibundle.sourceMap (SmoothNativeBibundle.Realization.toBibundle G SG P)
        ((projectionFunctor G SG H SH P X).map g) := by
  apply SheafGroupoid.Bundle.regularMap_ext
  intro z
  change (pulledPrincipal G SG H SH P y.map).act z
    (SheafGroupoid.Bundle.regularFiberEquiv (Realization.operations H SH)
      ((divisionFunctor G SG H SH P X).obj y) z _
      (SheafGroupoid.Bundle.regularMapValue (Realization.operations H SH)
        ((divisionFunctor G SG H SH P X).map g) z _
        (SheafGroupoid.Bundle.regularIdentity (Realization.operations H SH)
          ((divisionFunctor G SG H SH P X).obj x) z)))
    ((tautologicalPoint G SG H SH P y.map).val z) = _
  simp only [SheafGroupoid.Bundle.regularMapValue, Equiv.apply_symm_apply,
    SheafGroupoid.Bundle.regularFiberEquiv_identity, Category.id_comp]
  change _ = (SmoothNativeBibundle.Realization.toBibundle G SG P).left.act
    (SheafGroupoid.Bundle.arrowValue (Realization.operations G SG)
      ((projectionFunctor G SG H SH P X).map g) z) _
    ((trivializationIso G SG H SH P x.map).hom.hom.app _
      (SheafGroupoid.Bundle.regularIdentity (Realization.operations H SH)
        (anchorObject G SG H SH P x.map) z))
  rw [show (trivializationIso G SG H SH P x.map).hom =
    SheafGroupoid.Bundle.pointMap _ _ (tautologicalPoint G SG H SH P x.map) from rfl,
    SheafGroupoid.Bundle.pointMap_identity]
  apply Subtype.ext
  have hR := SheafGroupoid.Bundle.FromTotal.fiberAct_evaluate_of
    (SmoothNativePrincipalBundle.Realization.totalAction P.right.toRightAction)
    y.map ((divisionFunctor G SG H SH P X).map g) rfl
    ((Realization.operations G SG).objects.obj.elementsMk z.obj
      (((projectionFunctor G SG H SH P X).obj y).map.hom.app z.obj z.val))
    z.val ((tautologicalPoint G SG H SH P y.map).val z) rfl
  have hL := SheafGroupoid.Bundle.FromTotal.LeftAction.fiberAct_evaluate_of
    (SmoothNativeBibundle.Realization.totalLeftAction G SG P)
    x.map ((projectionFunctor G SG H SH P X).map g) rfl
    ((divisionFunctor G SG H SH P X).obj x) z.val
    ((tautologicalPoint G SG H SH P x.map).val z) rfl
  exact hR.trans ((congrArg (fun f => f.hom.app z.obj z.val)
    (division_action G SG H SH P g)).trans hL.symm)

/-- The actual total-space trivializations form a natural isomorphism at every parameter sheaf. -/
def trivializationNatIso (X : Sheaf SmoothOpenSite.topology Type) :
    divisionFunctor G SG H SH P X ⋙ SheafGroupoid.Bundle.regularFunctor (Realization.operations H SH) ≅
    projectionFunctor G SG H SH P X ⋙
      SheafGroupoid.Bibundle.sourceFunctor (SmoothNativeBibundle.Realization.toBibundle G SG P) :=
  NatIso.ofComponents (fun x => trivializationIso G SG H SH P x.map)
    (fun g => trivialization_naturality G SG H SH P g)

/-- Smooth division identifies the two stack maps on the actual total-space cover. -/
def trivializationModificationIso :
    Functor.realizedTransformation (coverGeometry G SG H SH P) SH (inducedFunctor G SG H SH P) ≫
      SheafGroupoid.Bundle.unit (Realization.operations H SH) ≅
    Functor.realizedTransformation (coverGeometry G SG H SH P) SG
      (Pullback.projection G SG P.right.projection P.right.projection_etale) ≫
      SheafGroupoid.Bibundle.sourceTransformation (SmoothNativeBibundle.Realization.toBibundle G SG P) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (trivializationNatIso G SG H SH P X.as.unop)) (by
      intro X Y r
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      dsimp [Pseudofunctor.StrongTrans.vcomp, Functor.realizedTransformation,
        SheafGroupoid.Bundle.unit, SheafGroupoid.Bibundle.sourceTransformation]
      simp
      apply SheafGroupoid.Bundle.Map.ext
      rfl)

/-- Tensoring the original bibundle with its actual total-space cover gives the division functor. -/
def coverTensorComparison :
    SheafGroupoid.Bibundle.tensor
      (Comparison.coverBibundle G SG H (ofBibundle G SG H SH P))
      (SmoothNativeBibundle.Realization.toBibundle G SG P) ≅
    Comparison.forwardBibundle G SG H SH (ofBibundle G SG H SH P) :=
  (SheafGroupoid.Bibundle.reconstructedTensorIso
    (SmoothNativeBibundle.Realization.toBibundle G SG P)
    (Pullback.coverTransformation G SG P.right.projection P.right.projection_etale ≫
      SheafGroupoid.Bundle.unit (Realization.operations G SG))).symm ≪≫
  SheafGroupoid.Bibundle.reconstruction.mapIso
    (Bicategory.associator
      (Pullback.coverTransformation G SG P.right.projection P.right.projection_etale)
      (SheafGroupoid.Bundle.unit (Realization.operations G SG))
      (SheafGroupoid.Bibundle.tensorTransformation (SmoothNativeBibundle.Realization.toBibundle G SG P)) ≪≫
    Bicategory.whiskerLeftIso
      (Pullback.coverTransformation G SG P.right.projection P.right.projection_etale)
      (SheafGroupoid.Bibundle.tensorRecovery (SmoothNativeBibundle.Realization.toBibundle G SG P)) ≪≫
    (trivializationModificationIso G SG H SH P).symm)

/-- Cancellation of the proved principal cover recovers every original bibundle. -/
def sheafObjectComparison : Comparison.sheafBibundle G SG H SH (ofBibundle G SG H SH P) ≅
    SmoothNativeBibundle.Realization.toBibundle G SG P :=
  (Comparison.tensorLeftEquivalence
    (Comparison.coverBibundle G SG H (ofBibundle G SG H SH P))
    (Comparison.cover_leftPrincipal G SG H (ofBibundle G SG H SH P))).fullyFaithfulFunctor.preimageIso
    (Comparison.coverCancellation G SG H SH (ofBibundle G SG H SH P) ≪≫
      (coverTensorComparison G SG H SH P).symm)

/-- The object roundtrip is an actual smooth biequivariant map, obtained from the derived cover comparison. -/
def nativeObjectComparison : SmoothNativeBibundle.Map
    (Comparison.nativeBibundle G SG H SH (ofBibundle G SG H SH P)) P :=
  SmoothNativeBibundle.Map.Realization.fromSheafMap G SG
    ((Comparison.realizationIso G SG H SH (ofBibundle G SG H SH P)).hom ≫
      (sheafObjectComparison G SG H SH P).hom)

/-- Its inverse is smooth and biequivariant by principality. -/
def nativeObjectComparisonInverse : SmoothNativeBibundle.Map P
    (Comparison.nativeBibundle G SG H SH (ofBibundle G SG H SH P)) :=
  (nativeObjectComparison G SG H SH P).inverse

@[simp] theorem nativeObjectComparison_inverse :
    (nativeObjectComparison G SG H SH P).comp (nativeObjectComparisonInverse G SG H SH P) =
      SmoothNativeBibundle.Map.ident (Comparison.nativeBibundle G SG H SH (ofBibundle G SG H SH P)) :=
  SmoothNativeBibundle.Map.comp_inverse _

@[simp] theorem inverse_nativeObjectComparison :
    (nativeObjectComparisonInverse G SG H SH P).comp (nativeObjectComparison G SG H SH P) =
      SmoothNativeBibundle.Map.ident P :=
  SmoothNativeBibundle.Map.inverse_comp _

/-- Every sheaf bibundle is represented by the span built from its recovered actual total-space cover. -/
def essentialSurjectivityIso
    (Q : SheafGroupoid.Bibundle (Realization.operations G SG) (Realization.operations H SH)) :
    Comparison.sheafBibundle G SG H SH
      (ofBibundle G SG H SH (SmoothNativeBibundle.Recovery.bibundle G SG Q)) ≅ Q :=
  sheafObjectComparison G SG H SH (SmoothNativeBibundle.Recovery.bibundle G SG Q) ≪≫
    SmoothNativeBibundle.Recovery.counitIso G SG Q

/-- The inverse mapping functor uses the recovered total-space span and the actual full-hom comparison. -/
def objectRecoveryFunctor :
    letI := mappingCategory G SG H SH
    SheafGroupoid.Bibundle (Realization.operations G SG) (Realization.operations H SH) ⥤
      Span (m := m) (n := n) G SG H := by
  letI := mappingCategory G SG H SH
  let hF := Comparison.sheafMappingFullyFaithful G SG H SH
  exact {
    obj Q := ofBibundle G SG H SH (SmoothNativeBibundle.Recovery.bibundle G SG Q)
    map {Q R} f := hF.preimage
      ((essentialSurjectivityIso G SG H SH Q).hom ≫ f ≫ (essentialSurjectivityIso G SG H SH R).inv)
    map_id Q := by
      apply hF.map_injective
      simp only [Functor.FullyFaithful.map_preimage, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    map_comp {Q R T} f g := by
      apply hF.map_injective
      simp only [Functor.FullyFaithful.map_preimage, CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc] }

/-- The derived object comparison is natural for every bibundle map. -/
def objectRecoveryCounit :
    letI := mappingCategory G SG H SH
    objectRecoveryFunctor G SG H SH ⋙ Comparison.sheafMappingFunctor G SG H SH ≅ 𝟭 _ := by
  letI := mappingCategory G SG H SH
  exact NatIso.ofComponents (essentialSurjectivityIso G SG H SH) (fun f => by
    change (Comparison.sheafMappingFunctor G SG H SH).map
      ((Comparison.sheafMappingFullyFaithful G SG H SH).preimage _) ≫ _ = _
    rw [Functor.FullyFaithful.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.id_map])

/-- The span roundtrip is the unique common-cover transformation inducing the object comparison. -/
def objectRecoveryUnit :
    letI := mappingCategory G SG H SH
    𝟭 (Span (m := m) (n := n) G SG H) ≅
      Comparison.sheafMappingFunctor G SG H SH ⋙ objectRecoveryFunctor G SG H SH := by
  letI := mappingCategory G SG H SH
  exact recoveryUnit (Comparison.sheafMappingFunctor G SG H SH)
    (objectRecoveryFunctor G SG H SH) (Comparison.sheafMappingFullyFaithful G SG H SH)
    (objectRecoveryCounit G SG H SH)

/-- Full native anafunctor mapping equivalence, with the actual total-space inverse and chosen roundtrips. -/
def mappingEquivalence :
    letI := mappingCategory G SG H SH
    Span (m := m) (n := n) G SG H ≌
      SheafGroupoid.Bibundle (Realization.operations G SG) (Realization.operations H SH) := by
  letI := mappingCategory G SG H SH
  exact recoveryEquivalence (Comparison.sheafMappingFunctor G SG H SH)
    (objectRecoveryFunctor G SG H SH) (Comparison.sheafMappingFullyFaithful G SG H SH)
    (objectRecoveryCounit G SG H SH)

/-- The mapping comparison reaches actual tensor stack maps and every modification. -/
def stackMappingEquivalence :
    letI := mappingCategory G SG H SH
    Span (m := m) (n := n) G SG H ≌
      ((SheafGroupoid.Bundle.pseudofunctor (Realization.operations G SG)) ⟶
        SheafGroupoid.Bundle.pseudofunctor (Realization.operations H SH)) := by
  letI := mappingCategory G SG H SH
  exact (mappingEquivalence G SG H SH).trans SheafGroupoid.Bibundle.concreteStackEquivalence

end SquareKit.SmoothNativeAnafunctor.ObjectComparison
