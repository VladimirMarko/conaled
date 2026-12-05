import SquareKit.SmoothNativeGroupoidProperness

/-! Properness transport through the actual smooth divisions of a biprincipal bibundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Properness
open ManifoldRealization SmoothNativeGroupoid SmoothNativeAnafunctor SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (P : Bibundle (E := E) G SG H SH) (hP : P.LeftPrincipal)

abbrev EqualAnchor := Model hP.anchor_etale.contMDiff hP.anchor_etale

theorem leftDivision_source (z : EqualAnchor G SG H SH P hP) :
    G.source (P.leftDivision hP z) = P.right.projection z.val.2 :=
  SmoothNativePrincipalBundle.Pairing.division_target hP.anchor_etale P.right.projection_smooth
    SG.source_etale P.left.act P.left.smooth.continuous P.left.anchor hP.unique_arrows z

theorem leftDivision_act (z : EqualAnchor G SG H SH P hP) :
    P.left.act ⟨(z.val.2,P.leftDivision hP z),(leftDivision_source G SG H SH P hP z).symm⟩ = z.val.1 := by
  have hi : ((P.leftPairing hP).symm z).val.1 = z.val.2 :=
    congrArg (fun w : EqualAnchor G SG H SH P hP => w.val.2) ((P.leftPairing hP).apply_symm_apply z)
  have ha : P.left.act ((P.leftPairing hP).symm z) = z.val.1 :=
    congrArg (fun w : EqualAnchor G SG H SH P hP => w.val.1) ((P.leftPairing hP).apply_symm_apply z)
  refine Eq.trans ?_ ha
  apply congrArg P.left.act
  exact Subtype.ext (Prod.ext hi.symm rfl)

theorem leftDivision_target (z : EqualAnchor G SG H SH P hP) :
    G.target (P.leftDivision hP z) = P.right.projection z.val.1 :=
  (P.left.projection ⟨(z.val.2,P.leftDivision hP z),(leftDivision_source G SG H SH P hP z).symm⟩).symm.trans
    (congrArg P.right.projection (leftDivision_act G SG H SH P hP z))

theorem leftDivision_pairing (q : P.LeftDomain) : P.leftDivision hP (P.leftPairing hP q) = q.val.2 :=
  congrArg (fun w : P.LeftDomain => w.val.2) ((P.leftPairing hP).symm_apply_apply q)

theorem leftDivision_unique (z : EqualAnchor G SG H SH P hP) (g : C)
    (hg : P.right.projection z.val.2 = G.source g)
    (ha : P.left.act ⟨(z.val.2,g),hg⟩ = z.val.1) : P.leftDivision hP z = g := by
  have he : P.leftPairing hP ⟨(z.val.2,g),hg⟩ = z := Subtype.ext (Prod.ext ha rfl)
  exact (congrArg (P.leftDivision hP) he).symm.trans (leftDivision_pairing G SG H SH P hP _)

abbrev LeftCoverArrow := Pullback.Arrow H SH P.right.anchor hP.anchor_etale

/-- The division functor lifts to the actual groupoid over the other anchor. -/
def divisionFunctor : Functor (m := m) (n := m) (coverOperations G SG H SH P)
    (Pullback.operations H SH P.right.anchor hP.anchor_etale) :=
  SmoothNativeAnafunctor.Composition.liftFunctor _ (coverGeometry G SG H SH P)
    H SH P.right.anchor hP.anchor_etale (inducedFunctor G SG H SH P) id contMDiff_id (fun _ => rfl)

def rightActionPair (a : LeftCoverArrow G SG H SH P hP) : P.right.ActionDomain :=
  ⟨(a.val.2,a.val.1.val.2),a.property.symm⟩

theorem rightActionPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (rightActionPair G SG H SH P hP) :=
  modelLift_smooth P.right.anchor_smooth SH.target_etale
    (Pullback.target H SH P.right.anchor hP.anchor_etale)
    (Pullback.middle H SH P.right.anchor hP.anchor_etale) _
    (Pullback.target_etale H SH P.right.anchor hP.anchor_etale).contMDiff
    (Pullback.middle_smooth H SH P.right.anchor hP.anchor_etale).continuous

def leftActedPair (a : LeftCoverArrow G SG H SH P hP) : EqualAnchor G SG H SH P hP :=
  ⟨(P.right.act (rightActionPair G SG H SH P hP a),a.val.1.val.1),
    (P.right.act_anchor (rightActionPair G SG H SH P hP a)).trans a.val.1.property.symm⟩

theorem leftActedPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (leftActedPair G SG H SH P hP) :=
  modelLift_smooth hP.anchor_etale.contMDiff hP.anchor_etale
    (P.right.act ∘ rightActionPair G SG H SH P hP)
    (Pullback.source H SH P.right.anchor hP.anchor_etale) _
    (P.right.act_smooth.comp (rightActionPair_smooth G SG H SH P hP))
    (Pullback.source_etale H SH P.right.anchor hP.anchor_etale).contMDiff.continuous

def inverseArrow (a : LeftCoverArrow G SG H SH P hP) : CoverArrow G SG H SH P :=
  Pullback.arrow G SG P.right.projection P.right.projection_etale a.val.1.val.1
    (P.leftDivision hP (leftActedPair G SG H SH P hP a)) a.val.2
    (leftDivision_source G SG H SH P hP (leftActedPair G SG H SH P hP a)).symm
    ((leftDivision_target G SG H SH P hP (leftActedPair G SG H SH P hP a)).trans (P.right.invariant (rightActionPair G SG H SH P hP a)))

theorem inverseArrow_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (inverseArrow G SG H SH P hP) :=
  Pullback.lift_smooth G SG P.right.projection P.right.projection_etale _ _ _ _ _
    (Pullback.source_etale H SH P.right.anchor hP.anchor_etale).contMDiff
    ((P.leftDivision_smooth hP).comp (leftActedPair_smooth G SG H SH P hP))
    (Pullback.target_etale H SH P.right.anchor hP.anchor_etale).contMDiff

theorem inverse_division (a : CoverArrow G SG H SH P) :
    inverseArrow G SG H SH P hP ((divisionFunctor G SG H SH P hP).map a) = a := by
  apply Pullback.arrow_ext G SG P.right.projection P.right.projection_etale
  · rfl
  · change P.leftDivision hP
      (leftActedPair G SG H SH P hP ((divisionFunctor G SG H SH P hP).map a)) = a.val.1.val.2
    apply leftDivision_unique G SG H SH P hP _ a.val.1.val.2 a.val.1.property
    exact (arrowMap_act G SG H SH P a).symm
  · rfl

theorem division_inverse (a : LeftCoverArrow G SG H SH P hP) :
    (divisionFunctor G SG H SH P hP).map (inverseArrow G SG H SH P hP a) = a := by
  apply Pullback.arrow_ext H SH P.right.anchor hP.anchor_etale
  · rfl
  · change arrowMap G SG H SH P (inverseArrow G SG H SH P hP a) = a.val.1.val.2
    apply division_unique G SG H SH P _ a.val.1.val.2 a.property.symm
    exact (leftDivision_act G SG H SH P hP (leftActedPair G SG H SH P hP a)).symm
  · rfl

/-- Both divisions give a source-target preserving diffeomorphism of the actual cover arrow manifolds. -/
def arrowDiffeomorph : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    (CoverArrow G SG H SH P) (LeftCoverArrow G SG H SH P hP) ∞ where
  toFun := (divisionFunctor G SG H SH P hP).map
  invFun := inverseArrow G SG H SH P hP
  left_inv := inverse_division G SG H SH P hP
  right_inv := division_inverse G SG H SH P hP
  contMDiff_toFun := (divisionFunctor G SG H SH P hP).map_smooth
  contMDiff_invFun := inverseArrow_smooth G SG H SH P hP

theorem arrowDiffeomorph_source (a : CoverArrow G SG H SH P) :
    Pullback.source H SH P.right.anchor hP.anchor_etale (arrowDiffeomorph G SG H SH P hP a) =
      Pullback.source G SG P.right.projection P.right.projection_etale a := rfl

theorem arrowDiffeomorph_target (a : CoverArrow G SG H SH P) :
    Pullback.target H SH P.right.anchor hP.anchor_etale (arrowDiffeomorph G SG H SH P hP a) =
      Pullback.target G SG P.right.projection P.right.projection_etale a := rfl

include hP in
/-- Properness is transported by biprincipality, using the two actual surjective étale anchor covers. -/
theorem proper_iff : SmoothNativeGroupoid.Properness.Proper G ↔ SmoothNativeGroupoid.Properness.Proper H := by
  constructor
  · intro hG
    apply (SmoothNativeGroupoid.Properness.pullback_iff H SH P.right.anchor hP.anchor_etale
      hP.anchor_surjective).mp
    have h := SmoothNativeGroupoid.Properness.pullback G SG P.right.projection P.right.projection_etale hG
    exact h.comp (arrowDiffeomorph G SG H SH P hP).symm.toHomeomorph.isProperMap
  · intro hH
    apply (SmoothNativeGroupoid.Properness.pullback_iff G SG P.right.projection P.right.projection_etale
      P.right.projection_surjective).mp
    have h := SmoothNativeGroupoid.Properness.pullback H SH P.right.anchor hP.anchor_etale hH
    exact h.comp (arrowDiffeomorph G SG H SH P hP).toHomeomorph.isProperMap

end SquareKit.SmoothNativeBibundle.Properness
