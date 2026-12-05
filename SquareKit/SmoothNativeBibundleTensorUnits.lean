import SquareKit.SmoothNativeBibundleTensorCoherence

/-! Native identity representatives, unit constraints, and their triangle law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Tensor
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n k : ℕ} {B C O A V W E F : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace V] [ChartedSpace (Space k) V] [IsManifold (modelWithCorners k) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space k) W] [IsManifold (modelWithCorners k) ∞ W]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space n) F] [IsManifold (modelWithCorners n) ∞ F]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (K : Operations V W) [K.Laws] (SK : K.Geometry (n := k))
  (P : Bibundle (E := E) G SG H SH) (Q : Bibundle (E := F) H SH K SK)

section TwoStep
variable {E₁ E₂ : Type}
  [TopologicalSpace E₁] [ChartedSpace (Space m) E₁] [IsManifold (modelWithCorners m) ∞ E₁]
  [TopologicalSpace E₂] [ChartedSpace (Space m) E₂] [IsManifold (modelWithCorners m) ∞ E₂]
  {P₁ : Bibundle (E := E₁) G SG H SH} {P₂ : Bibundle (E := E₂) G SG H SH}
private theorem twoStep (f : Map P P₁) (g : Map P₁ P₂) (a : E) (b : E₁) (c : E₂)
    (hab : f.toFun a = b) (hbc : g.toFun b = c) : (f.comp g).toFun a = c :=
  map_three_step G SG H SH P f g (Map.ident P₂) a b c c hab hbc rfl
end TwoStep

abbrev IdentityTotal := Recovery.Total G SG
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG))
abbrev identityTotalIso := Recovery.totalIso G SG
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG))

def identityUnitSection (b : B) : (SheafGroupoid.Bundle.total
    (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG)).right).obj.obj realStage :=
  ⟨(pointSection m B b,pointSection m B b),SheafGroupoid.Bibundle.identityPoint
    (H := SmoothNativeGroupoid.Realization.operations G SG) ⟨pointSection m B b⟩⟩

def identityUnit (b : B) : IdentityTotal G SG :=
  realSectionEquiv m (IdentityTotal G SG) ((identityTotalIso G SG).inv.hom.app realStage (identityUnitSection G SG b))

theorem identityUnit_total (b : B) :
    (identityTotalIso G SG).hom.hom.app realStage (pointSection m (IdentityTotal G SG) (identityUnit G SG b)) =
    identityUnitSection G SG b := by
  change (SmoothOpenSite.realSections.mapIso (identityTotalIso G SG)).toEquiv
    ((realSectionEquiv m (IdentityTotal G SG)).symm ((realSectionEquiv m (IdentityTotal G SG))
      ((SmoothOpenSite.realSections.mapIso (identityTotalIso G SG)).toEquiv.symm (identityUnitSection G SG b)))) = _
  erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem identityUnit_projection (b : B) : (identity G SG).right.projection (identityUnit G SG b) = b := by
  apply (pointSection m B).injective
  have h := congrArg (fun f => f.hom.app realStage (pointSection m (IdentityTotal G SG) (identityUnit G SG b)))
    (Recovery.totalIso_projection G SG (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG)))
  change (SheafGroupoid.Bundle.projection (SheafGroupoid.Bibundle.identity
    (SmoothNativeGroupoid.Realization.operations G SG)).right).hom.app realStage
      ((identityTotalIso G SG).hom.hom.app realStage (pointSection m (IdentityTotal G SG) (identityUnit G SG b))) = _ at h
  rw [identityUnit_total] at h
  exact (map_pointSection (identity G SG).right.projection (identity G SG).right.projection_smooth
    (identityUnit G SG b)).symm.trans h.symm

theorem identityUnit_anchor (b : B) : (identity G SG).right.anchor (identityUnit G SG b) = b := by
  apply (pointSection m B).injective
  have h := congrArg (fun f => f.hom.app realStage (pointSection m (IdentityTotal G SG) (identityUnit G SG b)))
    (Recovery.totalIso_anchor G SG (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG)))
  change (SheafGroupoid.Bundle.anchor (SheafGroupoid.Bibundle.identity
    (SmoothNativeGroupoid.Realization.operations G SG)).right).hom.app realStage
      ((identityTotalIso G SG).hom.hom.app realStage (pointSection m (IdentityTotal G SG) (identityUnit G SG b))) = _ at h
  rw [identityUnit_total] at h
  exact (map_pointSection (identity G SG).right.anchor (identity G SG).right.anchor_smooth
    (identityUnit G SG b)).symm.trans h.symm

def identityUnitFiber (b : B) := pointFiberAt G SG G SG (identity G SG) (identityUnit G SG b) b b
  (identityUnit_projection G SG b) (identityUnit_anchor G SG b)

theorem identityUnitFiber_comparison (b : B) :
    (identityComparison G SG).hom.hom.app _ (identityUnitFiber G SG b) =
      SheafGroupoid.Bibundle.identityPoint (H := SmoothNativeGroupoid.Realization.operations G SG) ⟨pointSection m B b⟩ := by
  have h := (Recovery.counitFamily_section G SG
    (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG))
    ⟨pointSection m B b⟩ ⟨pointSection m B b⟩ (identityUnitFiber G SG b)).symm.trans (identityUnit_total G SG b)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

def rightUnitRaw (e : E) : Raw G SG H SH H SH P (identity H SH) :=
  ⟨(e,identityUnit H SH (P.right.anchor e)),(identityUnit_projection H SH (P.right.anchor e)).symm⟩
def rightUnitPoint (e : E) := quotientMap G SG H SH H SH P (identity H SH) (rightUnitRaw G SG H SH P e)
def rightUnitFiber (e : E) := quotientFiberAt G SG H SH H SH P (identity H SH)
  (rightUnitRaw G SG H SH P e) (P.right.projection e) (P.right.anchor e) rfl
  (identityUnit_anchor H SH (P.right.anchor e))

def rightUnitComparison : Realization.toBibundle G SG (bibundle G SG H SH H SH P (identity H SH)) ≅
    SheafGroupoid.Bibundle.tensor (Realization.toBibundle G SG P)
      (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations H SH)) :=
  comparison G SG H SH H SH P (identity H SH) ≪≫
    SheafGroupoid.Bibundle.tensorIso (Iso.refl _) (identityComparison H SH)

def rightUnitSheafFiber (e : E) := SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
  (Realization.toBibundle G SG P).right
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations H SH)).right
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations H SH)).left
  (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
    ⟨pointSection m B (P.right.projection e)⟩)
  ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl)
  ⟨pointSection n O (P.right.anchor e)⟩
  (SheafGroupoid.Bibundle.identityPoint (H := SmoothNativeGroupoid.Realization.operations H SH)
    ⟨pointSection n O (P.right.anchor e)⟩)

theorem rightUnitComparison_fiber (e : E) :
    (rightUnitComparison G SG H SH P).hom.hom.app _ (rightUnitFiber G SG H SH P e) =
    rightUnitSheafFiber G SG H SH P e := by
  change (SheafGroupoid.Bibundle.mapFamily (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle G SG P))
    (identityComparison H SH).hom).app _
    ((Recovery.counitFamily G SG (sheafTensor G SG H SH H SH P (identity H SH))).app _
      (rightUnitFiber G SG H SH P e)) = _
  erw [quotientFiberAt_counit G SG H SH H SH P (identity H SH) (rightUnitRaw G SG H SH P e)
    (P.right.projection e) (P.right.anchor e) (P.right.anchor e) rfl rfl
    (identityUnit_anchor H SH (P.right.anchor e))]
  rw [SheafGroupoid.Bibundle.mapFamily_tensorPoint]
  change SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (Realization.toBibundle G SG P).right
    (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations H SH)).right
    (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations H SH)).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection e)⟩)
    ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl)
    ⟨pointSection n O (P.right.anchor e)⟩
    ((identityComparison H SH).hom.hom.app _ (identityUnitFiber H SH (P.right.anchor e))) = _
  rw [identityUnitFiber_comparison H SH (P.right.anchor e)]
  rfl

theorem rightUnitor_comparison : Map.Realization.toSheafMap G SG (rightUnitor G SG H SH P) ≫
    (𝟙 (Realization.toBibundle G SG P)) =
  (rightUnitComparison G SG H SH P).hom ≫ (SheafGroupoid.Bibundle.rightUnitor (Realization.toBibundle G SG P)).hom := by
  rw [rightUnitor_realization, Category.comp_id]
  exact (Category.assoc _ _ _).symm

theorem rightUnitor_fiber (e : E) :
    (Map.Realization.toSheafMap G SG (rightUnitor G SG H SH P)).hom.app _
      (rightUnitFiber G SG H SH P e) = pointFiberAt G SG H SH P e _ _ rfl rfl :=
  SheafGroupoid.Bibundle.fiber_eq_of_comparison
    (Map.Realization.toSheafMap G SG (rightUnitor G SG H SH P)) (rightUnitComparison G SG H SH P).hom
    (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle G SG P))
    (SheafGroupoid.Bibundle.rightUnitor (Realization.toBibundle G SG P)).hom
    (rightUnitor_comparison G SG H SH P) _ _ _ _ _ _
    (rightUnitComparison_fiber G SG H SH P e)
    (SheafGroupoid.Bibundle.rightUnitor_identityPoint (Realization.toBibundle G SG P) _ _
      (pointFiberAt G SG H SH P e _ _ rfl rfl)) rfl

theorem rightUnitor_point (e : E) : (rightUnitor G SG H SH P).toFun (rightUnitPoint G SG H SH P e) = e := by
  apply (pointSection m E).injective
  have h := congrArg Subtype.val (rightUnitor_fiber G SG H SH P e)
  exact (map_pointFiber G SG H SH (bibundle G SG H SH H SH P (identity H SH))
    (rightUnitor G SG H SH P) (rightUnitPoint G SG H SH P e) (P.right.projection e) (P.right.anchor e)
    (congrFun (quotientMap_projection G SG H SH H SH P (identity H SH)) (rightUnitRaw G SG H SH P e))
    ((quotientMap_anchor G SG H SH H SH P (identity H SH) (rightUnitRaw G SG H SH P e)).trans
      (identityUnit_anchor H SH (P.right.anchor e)))).symm.trans h

theorem rightUnitor_inverse_point (e : E) :
    (rightUnitor G SG H SH P).inverse.toFun e = rightUnitPoint G SG H SH P e := by
  apply (rightUnitor G SG H SH P).toMap.injective
  exact ((rightUnitor G SG H SH P).toMap.apply_inverse e).trans (rightUnitor_point G SG H SH P e).symm

def leftUnitRaw (e : E) : Raw G SG G SG H SH (identity G SG) P :=
  ⟨(identityUnit G SG (P.right.projection e),e),identityUnit_anchor G SG (P.right.projection e)⟩
def leftUnitPoint (e : E) := quotientMap G SG G SG H SH (identity G SG) P (leftUnitRaw G SG H SH P e)
def leftUnitFiber (e : E) := quotientFiberAt G SG G SG H SH (identity G SG) P
  (leftUnitRaw G SG H SH P e) (P.right.projection e) (P.right.anchor e)
  (identityUnit_projection G SG (P.right.projection e)) rfl

def leftUnitComparison : Realization.toBibundle G SG (bibundle G SG G SG H SH (identity G SG) P) ≅
    SheafGroupoid.Bibundle.tensor (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG))
      (Realization.toBibundle G SG P) :=
  comparison G SG G SG H SH (identity G SG) P ≪≫
    SheafGroupoid.Bibundle.tensorIso (identityComparison G SG) (Iso.refl _)

def leftUnitSheafFiber (e : E) := SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG)).right
  (Realization.toBibundle G SG P).right (Realization.toBibundle G SG P).left
  (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
    ⟨pointSection m B (P.right.projection e)⟩)
  ⟨pointSection m B (P.right.projection e)⟩
  (SheafGroupoid.Bibundle.identityPoint (H := SmoothNativeGroupoid.Realization.operations G SG)
    ⟨pointSection m B (P.right.projection e)⟩)
  ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl)

theorem leftUnitComparison_fiber (e : E) :
    (leftUnitComparison G SG H SH P).hom.hom.app _ (leftUnitFiber G SG H SH P e) =
    leftUnitSheafFiber G SG H SH P e := by
  change (SheafGroupoid.Bibundle.mapFamily (identityComparison G SG).hom
    (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle G SG P))).app _
    ((Recovery.counitFamily G SG (sheafTensor G SG G SG H SH (identity G SG) P)).app _
      (leftUnitFiber G SG H SH P e)) = _
  erw [quotientFiberAt_counit G SG G SG H SH (identity G SG) P (leftUnitRaw G SG H SH P e)
    (P.right.projection e) (P.right.projection e) (P.right.anchor e)
    (identityUnit_projection G SG (P.right.projection e)) (identityUnit_anchor G SG (P.right.projection e)) rfl]
  rw [SheafGroupoid.Bibundle.mapFamily_tensorPoint]
  change SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG)).right
    (Realization.toBibundle G SG P).right (Realization.toBibundle G SG P).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection e)⟩)
    ⟨pointSection m B (P.right.projection e)⟩
    ((identityComparison G SG).hom.hom.app _ (identityUnitFiber G SG (P.right.projection e)))
    ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl) = _
  rw [identityUnitFiber_comparison G SG (P.right.projection e)]
  rfl

theorem leftUnitor_comparison : Map.Realization.toSheafMap G SG (leftUnitor G SG H SH P) ≫
    (𝟙 (Realization.toBibundle G SG P)) =
  (leftUnitComparison G SG H SH P).hom ≫ (SheafGroupoid.Bibundle.leftUnitor (Realization.toBibundle G SG P)).hom := by
  rw [leftUnitor_realization, Category.comp_id]
  exact (Category.assoc _ _ _).symm

theorem leftUnitor_fiber (e : E) :
    (Map.Realization.toSheafMap G SG (leftUnitor G SG H SH P)).hom.app _
      (leftUnitFiber G SG H SH P e) = pointFiberAt G SG H SH P e _ _ rfl rfl :=
  SheafGroupoid.Bibundle.fiber_eq_of_comparison
    (Map.Realization.toSheafMap G SG (leftUnitor G SG H SH P)) (leftUnitComparison G SG H SH P).hom
    (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle G SG P))
    (SheafGroupoid.Bibundle.leftUnitor (Realization.toBibundle G SG P)).hom
    (leftUnitor_comparison G SG H SH P) _ _ _ _ _ _
    (leftUnitComparison_fiber G SG H SH P e)
    (SheafGroupoid.Bibundle.leftUnitor_identityPoint (Realization.toBibundle G SG P) _ _
      (pointFiberAt G SG H SH P e _ _ rfl rfl)) rfl

theorem leftUnitor_point (e : E) : (leftUnitor G SG H SH P).toFun (leftUnitPoint G SG H SH P e) = e := by
  apply (pointSection m E).injective
  have h := congrArg Subtype.val (leftUnitor_fiber G SG H SH P e)
  exact (map_pointFiber G SG H SH (bibundle G SG G SG H SH (identity G SG) P)
    (leftUnitor G SG H SH P) (leftUnitPoint G SG H SH P e) (P.right.projection e) (P.right.anchor e)
    ((congrFun (quotientMap_projection G SG G SG H SH (identity G SG) P) (leftUnitRaw G SG H SH P e)).trans
      (identityUnit_projection G SG (P.right.projection e)))
    (quotientMap_anchor G SG G SG H SH (identity G SG) P (leftUnitRaw G SG H SH P e))).symm.trans h

theorem leftUnitor_inverse_point (e : E) :
    (leftUnitor G SG H SH P).inverse.toFun e = leftUnitPoint G SG H SH P e := by
  apply (leftUnitor G SG H SH P).toMap.injective
  exact ((leftUnitor G SG H SH P).toMap.apply_inverse e).trans (leftUnitor_point G SG H SH P e).symm

theorem leftUnitor_pointAt (e : E) (b : B) (hb : P.right.projection e = b) :
    (leftUnitor G SG H SH P).toFun
      (quotientMap G SG G SG H SH (identity G SG) P
        ⟨(identityUnit G SG b,e),(identityUnit_anchor G SG b).trans hb.symm⟩) = e := by
  subst b
  exact leftUnitor_point G SG H SH P e

def triangleLeft : Map (leftAssociated G SG H SH H SH P (identity H SH) K SK Q)
    (bibundle G SG H SH K SK P Q) :=
  (associator G SG H SH H SH P (identity H SH) K SK Q).comp
    (map G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q)
      (Map.ident P) (leftUnitor H SH K SK Q))

def triangleRight : Map (leftAssociated G SG H SH H SH P (identity H SH) K SK Q)
    (bibundle G SG H SH K SK P Q) :=
  map G SG H SH K SK (bibundle G SG H SH H SH P (identity H SH)) Q
    (rightUnitor G SG H SH P) (Map.ident Q)

def triangleInput : Map (bibundle G SG H SH K SK P Q)
    (leftAssociated G SG H SH H SH P (identity H SH) K SK Q) :=
  map G SG H SH K SK P Q (rightUnitor G SG H SH P).inverse (Map.ident Q)

def triangleRaw (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    Raw G SG H SH K SK (bibundle G SG H SH H SH P (identity H SH)) Q :=
  ⟨(rightUnitPoint G SG H SH P e,f),
    (quotientMap_anchor G SG H SH H SH P (identity H SH) (rightUnitRaw G SG H SH P e)).trans
      ((identityUnit_anchor H SH (P.right.anchor e)).trans he)⟩
def trianglePoint (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :=
  quotientMap G SG H SH K SK (bibundle G SG H SH H SH P (identity H SH)) Q (triangleRaw G SG H SH K SK P Q e f he)

theorem triangleInput_pair (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    (triangleInput G SG H SH K SK P Q).toFun (quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩) =
    trianglePoint G SG H SH K SK P Q e f he :=
  map_pair_image G SG H SH K SK P Q (rightUnitor G SG H SH P).inverse (Map.ident Q) e f he
    (rightUnitPoint G SG H SH P e) f (triangleRaw G SG H SH K SK P Q e f he).property
    (rightUnitor_inverse_point G SG H SH P e) rfl

def triangleMiddleRaw (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    Raw G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q) :=
  ⟨(e,quotientMap H SH H SH K SK (identity H SH) Q
    ⟨(identityUnit H SH (P.right.anchor e),f),(identityUnit_anchor H SH (P.right.anchor e)).trans he⟩),
    (identityUnit_projection H SH (P.right.anchor e)).symm.trans
      (congrFun (quotientMap_projection H SH H SH K SK (identity H SH) Q)
        ⟨(identityUnit H SH (P.right.anchor e),f),(identityUnit_anchor H SH (P.right.anchor e)).trans he⟩).symm⟩
def triangleMiddlePoint (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :=
  quotientMap G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q) (triangleMiddleRaw G SG H SH K SK P Q e f he)

theorem triangle_associator_point (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    (associator G SG H SH H SH P (identity H SH) K SK Q).toFun (trianglePoint G SG H SH K SK P Q e f he) =
    triangleMiddlePoint G SG H SH K SK P Q e f he :=
  associator_quotientMap G SG H SH H SH P (identity H SH) K SK Q e (identityUnit H SH (P.right.anchor e)) f
    (identityUnit_projection H SH (P.right.anchor e)).symm ((identityUnit_anchor H SH (P.right.anchor e)).trans he)

theorem triangle_map_leftUnitor_point (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    (map G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q)
      (Map.ident P) (leftUnitor H SH K SK Q)).toFun (triangleMiddlePoint G SG H SH K SK P Q e f he) =
    quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩ :=
  map_pair_image G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q)
    (Map.ident P) (leftUnitor H SH K SK Q) e
    (quotientMap H SH H SH K SK (identity H SH) Q
      ⟨(identityUnit H SH (P.right.anchor e),f),(identityUnit_anchor H SH (P.right.anchor e)).trans he⟩)
    (triangleMiddleRaw G SG H SH K SK P Q e f he).property e f he rfl
    (leftUnitor_pointAt H SH K SK Q f (P.right.anchor e) he.symm)

theorem triangleLeft_point (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    (triangleLeft G SG H SH K SK P Q).toFun (trianglePoint G SG H SH K SK P Q e f he) =
    quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩ :=
  twoStep G SG K SK (leftAssociated G SG H SH H SH P (identity H SH) K SK Q)
    (associator G SG H SH H SH P (identity H SH) K SK Q)
    (map G SG H SH K SK P (bibundle H SH H SH K SK (identity H SH) Q) (Map.ident P) (leftUnitor H SH K SK Q))
    (trianglePoint G SG H SH K SK P Q e f he) (triangleMiddlePoint G SG H SH K SK P Q e f he)
    (quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩)
    (triangle_associator_point G SG H SH K SK P Q e f he)
    (triangle_map_leftUnitor_point G SG H SH K SK P Q e f he)

theorem triangleRight_point (e : E) (f : F) (he : P.right.anchor e = Q.right.projection f) :
    (triangleRight G SG H SH K SK P Q).toFun (trianglePoint G SG H SH K SK P Q e f he) =
    quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩ :=
  map_pair_image G SG H SH K SK (bibundle G SG H SH H SH P (identity H SH)) Q
    (rightUnitor G SG H SH P) (Map.ident Q) (rightUnitPoint G SG H SH P e) f
    (triangleRaw G SG H SH K SK P Q e f he).property e f he (rightUnitor_point G SG H SH P e) rfl

theorem triangle_onInput (z : Raw G SG H SH K SK P Q) :
    (triangleLeft G SG H SH K SK P Q).toFun
      ((triangleInput G SG H SH K SK P Q).toFun (quotientMap G SG H SH K SK P Q z)) =
    (triangleRight G SG H SH K SK P Q).toFun
      ((triangleInput G SG H SH K SK P Q).toFun (quotientMap G SG H SH K SK P Q z)) :=
  (congrArg (triangleLeft G SG H SH K SK P Q).toFun
    (triangleInput_pair G SG H SH K SK P Q z.val.1 z.val.2 z.property)).trans
    ((triangleLeft_point G SG H SH K SK P Q z.val.1 z.val.2 z.property).trans
      ((triangleRight_point G SG H SH K SK P Q z.val.1 z.val.2 z.property).symm.trans
        (congrArg (triangleRight G SG H SH K SK P Q).toFun
          (triangleInput_pair G SG H SH K SK P Q z.val.1 z.val.2 z.property)).symm))

/-- The native triangle holds on all points and hence as an equality of smooth biequivariant maps. -/
theorem triangle : triangleLeft G SG H SH K SK P Q = triangleRight G SG H SH K SK P Q :=
  map_ext_surjective G SG K SK (leftAssociated G SG H SH H SH P (identity H SH) K SK Q)
    ((triangleInput G SG H SH K SK P Q).toFun ∘ quotientMap G SG H SH K SK P Q)
    ((triangleInput G SG H SH K SK P Q).toMap.surjective.comp (quotientMap_surjective G SG H SH K SK P Q))
    (triangleLeft G SG H SH K SK P Q) (triangleRight G SG H SH K SK P Q)
    (triangle_onInput G SG H SH K SK P Q)

end SquareKit.SmoothNativeBibundle.Tensor
