import SquareKit.SmoothNativeBibundlePrincipality
import SquareKit.SheafGroupoidBibundleTensor
import SquareKit.SmoothTorsorPoints

/-! The actual composable-pair manifold and its map to the realized sheaf tensor. -/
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

abbrev leftSheaf := Realization.toBibundle G SG P
abbrev rightSheaf := Realization.toBibundle H SH Q
abbrev sheafTensor := SheafGroupoid.Bibundle.tensor (leftSheaf G SG H SH P) (rightSheaf H SH K SK Q)
abbrev Total := Recovery.Total G SG (sheafTensor G SG H SH K SK P Q)
abbrev recovered := Recovery.bibundle G SG (sheafTensor G SG H SH K SK P Q)
abbrev totalIso := Recovery.totalIso G SG (sheafTensor G SG H SH K SK P Q)

/-- The carrier is the actual anchor–projection subtype pullback, with its normalized atlas. -/
abbrev Raw := Model P.right.anchor_smooth Q.right.projection_etale
abbrev first := map (n := m) (m := m) (fun z : Raw G SG H SH K SK P Q => z.val.1)
  (sheets P.right.anchor_smooth Q.right.projection_etale).smooth_proj
abbrev second := map (n := m) (m := n) (fun z : Raw G SG H SH K SK P Q => z.val.2)
  (model_second_smooth P.right.anchor_smooth Q.right.projection_etale)
abbrev rawSquare := model_isPullback P.right.anchor_smooth Q.right.projection_etale

abbrev leftIso := SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display
  (SmoothNativeGroupoid.Realization.operations H SH) (Realization.projection G SG P) (Realization.anchor G SG P))
abbrev rightIso := SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display
  (SmoothNativeGroupoid.Realization.operations K SK) (Realization.projection H SH Q) (Realization.anchor H SH Q))

lemma leftIso_anchor : (leftIso G SG H SH P).hom ≫ map P.right.anchor P.right.anchor_smooth =
    SheafGroupoid.Bundle.BalancedProduct.anchor (leftSheaf G SG H SH P).right :=
  (Principality.realized_anchor G SG P).symm

lemma rightIso_projection : (rightIso H SH K SK Q).hom ≫ map Q.right.projection Q.right.projection_smooth =
    (rightSheaf H SH K SK Q).right.toAction.projection := by
  exact (SheafGroupoid.Bundle.FromTotal.Action.toAction_projection
    (SmoothNativePrincipalBundle.Realization.totalAction Q.right.toRightAction)).symm

abbrev ordinarySource := SheafGroupoid.Bundle.BalancedProduct.ordinarySource
  (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right
abbrev ordinaryFirst := SheafGroupoid.Bundle.BalancedProduct.ordinarySecond
  (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right ≫ (leftIso G SG H SH P).hom
abbrev ordinarySecond := SheafGroupoid.Bundle.BalancedProduct.ordinaryFirst
  (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right ≫ (rightIso H SH K SK Q).hom

lemma ordinarySquare : IsPullback (ordinaryFirst G SG H SH K SK P Q) (ordinarySecond G SG H SH K SK P Q)
    (map P.right.anchor P.right.anchor_smooth) (map Q.right.projection Q.right.projection_smooth) := by
  refine (SheafGroupoid.Bundle.BalancedProduct.ordinary_pullback
    (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right).flip.of_iso'
    (Iso.refl _) (leftIso G SG H SH P).symm (rightIso H SH K SK Q).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ordinaryFirst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ordinarySecond, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.symm_hom, Iso.refl_hom]
    exact (Iso.inv_comp_eq _).mpr (leftIso_anchor G SG H SH P).symm
  · simp only [Iso.symm_hom, Iso.refl_hom]
    exact (Iso.inv_comp_eq _).mpr (rightIso_projection H SH K SK Q).symm

/-- All-stage comparison of the actual composable pairs with the sheaf balanced-product source. -/
def rawIso : object m (Raw G SG H SH K SK P Q) ≅ ordinarySource G SG H SH K SK P Q :=
  (rawSquare G SG H SH K SK P Q).isoIsPullback _ _ (ordinarySquare G SG H SH K SK P Q)

@[reassoc (attr := simp)] theorem rawIso_first :
    (rawIso G SG H SH K SK P Q).hom ≫ ordinaryFirst G SG H SH K SK P Q = first G SG H SH K SK P Q :=
  (rawSquare G SG H SH K SK P Q).isoIsPullback_hom_fst _ _ _

@[reassoc (attr := simp)] theorem rawIso_second :
    (rawIso G SG H SH K SK P Q).hom ≫ ordinarySecond G SG H SH K SK P Q = second G SG H SH K SK P Q :=
  (rawSquare G SG H SH K SK P Q).isoIsPullback_hom_snd _ _ _

def quotientHom : object m (Raw G SG H SH K SK P Q) ⟶ object m (Total G SG H SH K SK P Q) :=
  (rawIso G SG H SH K SK P Q).hom ≫
    SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
      (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left ≫
    (totalIso G SG H SH K SK P Q).inv

/-- The canonical smooth map is reconstructed from the actual sheaf balanced map. -/
def quotientMap : Raw G SG H SH K SK P Q → Total G SG H SH K SK P Q :=
  reconstruct (quotientHom G SG H SH K SK P Q)

theorem quotientMap_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (quotientMap G SG H SH K SK P Q) := reconstruct_smooth _

@[simp] theorem quotientMap_realization : map (quotientMap G SG H SH K SK P Q)
    (quotientMap_smooth G SG H SH K SK P Q) = quotientHom G SG H SH K SK P Q := map_reconstruct _

instance quotientHom_locallySurjective : Presheaf.IsLocallySurjective SmoothOpenSite.topology
    (quotientHom G SG H SH K SK P Q).hom := by
  dsimp only [quotientHom]
  infer_instance

/-- Surjectivity concerns ordinary points; no detection of arbitrary sections by points is used. -/
theorem quotientMap_surjective : Function.Surjective (quotientMap G SG H SH K SK P Q) := by
  intro y
  obtain ⟨x,hx⟩ := SmoothOpenSite.realSections_map_surjective (quotientHom G SG H SH K SK P Q)
    (pointSection m (Total G SG H SH K SK P Q) y)
  obtain ⟨z,rfl⟩ := (pointSection m (Raw G SG H SH K SK P Q)).surjective x
  refine ⟨z,(pointSection m (Total G SG H SH K SK P Q)).injective ?_⟩
  rw [← map_pointSection (quotientMap G SG H SH K SK P Q) (quotientMap_smooth G SG H SH K SK P Q),
    quotientMap_realization]
  exact hx

lemma leftIso_projection : (leftIso G SG H SH P).hom ≫ map P.right.projection P.right.projection_smooth =
    (leftSheaf G SG H SH P).right.toAction.projection :=
  (SheafGroupoid.Bundle.FromTotal.Action.toAction_projection
    (SmoothNativePrincipalBundle.Realization.totalAction P.right.toRightAction)).symm

lemma quotientHom_projection : quotientHom G SG H SH K SK P Q ≫
    map (recovered G SG H SH K SK P Q).right.projection (recovered G SG H SH K SK P Q).right.projection_smooth =
      first G SG H SH K SK P Q ≫ map P.right.projection P.right.projection_smooth := by
  erw [← Recovery.totalIso_projection G SG (sheafTensor G SG H SH K SK P Q)]
  simp only [quotientHom, Category.assoc, Iso.inv_hom_id_assoc]
  erw [SheafGroupoid.Bundle.BalancedProduct.balancedMap_projection]
  erw [← leftIso_projection G SG H SH P]
  have h := congrArg (fun f => f ≫ map P.right.projection P.right.projection_smooth) (rawIso_first G SG H SH K SK P Q)
  simp only [ordinaryFirst, Category.assoc] at h
  convert h using 1
  rfl

def rawProjection (z : Raw G SG H SH K SK P Q) : B := P.right.projection z.val.1

theorem rawProjection_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
    (rawProjection G SG H SH K SK P Q) :=
  fun z => IsLocalDiffeomorphAt.comp (modelWithCorners m) B
    (model_first_localDiffeomorph P.right.anchor_smooth Q.right.projection_etale z)
    (P.right.projection_etale z.val.1)

theorem quotientMap_projection : (recovered G SG H SH K SK P Q).right.projection ∘
    quotientMap G SG H SH K SK P Q = rawProjection G SG H SH K SK P Q := by
  apply map_injective ((recovered G SG H SH K SK P Q).right.projection_smooth.comp
    (quotientMap_smooth G SG H SH K SK P Q)) (rawProjection_etale G SG H SH K SK P Q).contMDiff
  rw [map_comp (quotientMap G SG H SH K SK P Q) (recovered G SG H SH K SK P Q).right.projection
    (quotientMap_smooth G SG H SH K SK P Q) (recovered G SG H SH K SK P Q).right.projection_smooth,
    quotientMap_realization, quotientHom_projection]
  exact (map_comp (fun z : Raw G SG H SH K SK P Q => z.val.1) P.right.projection
    (sheets P.right.anchor_smooth Q.right.projection_etale).smooth_proj P.right.projection_smooth).symm

/-- The canonical balanced map is locally a homeomorphism, without any separation assumption. -/
theorem quotientMap_localHomeomorph : IsLocalHomeomorph (quotientMap G SG H SH K SK P Q) :=
  (show IsLocalHomeomorph ((recovered G SG H SH K SK P Q).right.projection ∘
      quotientMap G SG H SH K SK P Q) from
    (quotientMap_projection G SG H SH K SK P Q).symm ▸ (rawProjection_etale G SG H SH K SK P Q).isLocalHomeomorph).of_comp
    (recovered G SG H SH K SK P Q).right.projection_etale.isLocalHomeomorph
    (quotientMap_smooth G SG H SH K SK P Q).continuous

/-- Smoothness of the inverse follows through the étale raw projection, not from continuity alone. -/
theorem quotientMap_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
    (quotientMap G SG H SH K SK P Q) := by
  intro z
  obtain ⟨e,hz,he⟩ := quotientMap_localHomeomorph G SG H SH K SK P Q z
  refine ⟨{ e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ },hz,?_⟩
  · change ContMDiffOn (modelWithCorners m) (modelWithCorners m) ∞ e e.source
    rw [← he]
    exact (quotientMap_smooth G SG H SH K SK P Q).contMDiffOn
  · intro y hy
    have hc : ContinuousAt e.symm y := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)
    have hcomp : rawProjection G SG H SH K SK P Q ∘ e.symm =ᶠ[nhds y]
        (recovered G SG H SH K SK P Q).right.projection := by
      filter_upwards [e.open_target.mem_nhds hy] with t ht
      change rawProjection G SG H SH K SK P Q (e.symm t) = _
      rw [← quotientMap_projection G SG H SH K SK P Q]
      change (recovered G SG H SH K SK P Q).right.projection
        (quotientMap G SG H SH K SK P Q (e.symm t)) = _
      rw [he, e.right_inv ht]
    have hs := ((recovered G SG H SH K SK P Q).right.projection_smooth y).congr_of_eventuallyEq hcomp
    let hd := rawProjection_etale G SG H SH K SK P Q (e.symm y)
    have hi := hd.contMDiffAt_localInverse.comp y hs
    exact (hi.congr_of_eventuallyEq (hd.localInverse_eventuallyEq_left.comp_tendsto hc).symm).contMDiffWithinAt
  · intro x _
    exact congrFun he x

end SquareKit.SmoothNativeBibundle.Tensor
