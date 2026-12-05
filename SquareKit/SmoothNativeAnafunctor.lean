import SquareKit.SmoothNativeGroupoidPullback
import SquareKit.SmoothNativeBibundle

/-! Smooth cover spans and the span determined by a native principal bibundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor
open ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid SmoothNativeBibundle
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))

/-- An anafunctor has an actual smooth covering manifold and a smooth functor on its pullback groupoid. -/
structure Span where
  dimension : ℕ
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [charted : ChartedSpace (Space dimension) Carrier]
  [manifold : IsManifold (modelWithCorners dimension) ∞ Carrier]
  cover : Carrier → B
  cover_etale : IsLocalDiffeomorph (modelWithCorners dimension) (modelWithCorners m) ∞ cover
  cover_surjective : Function.Surjective cover
  functor : SmoothNativeGroupoid.Functor (m := dimension) (n := n)
    (Pullback.operations G SG cover cover_etale) H

attribute [instance] Span.topology Span.charted Span.manifold

variable (P : Bibundle (E := E) G SG H SH)

omit [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O]
  [IsManifold (modelWithCorners n) ∞ A] in
theorem division_target (z : P.right.EqualBase) : H.target (P.right.division z) = P.right.anchor z.val.2 :=
  SmoothNativePrincipalBundle.Pairing.division_target P.right.projection_etale P.right.anchor_smooth SH.target_etale
    P.right.act P.right.act_smooth.continuous P.right.invariant P.right.unique_arrows z

theorem division_act (z : P.right.EqualBase) :
    P.right.act ⟨(z.val.2,P.right.division z),(division_target G SG H SH P z).symm⟩ = z.val.1 := by
  have hf := SmoothNativePrincipalBundle.Pairing.inverse_first P.right.projection_etale P.right.anchor_smooth SH.target_etale
    P.right.act P.right.act_smooth.continuous P.right.invariant P.right.unique_arrows z
  have hs := SmoothNativePrincipalBundle.Pairing.division_spec P.right.projection_etale P.right.anchor_smooth SH.target_etale
    P.right.act P.right.act_smooth.continuous P.right.invariant P.right.unique_arrows z
  refine Eq.trans ?_ hs
  apply congrArg P.right.act
  exact Subtype.ext (Prod.ext hf.symm rfl)

theorem division_source (z : P.right.EqualBase) : H.source (P.right.division z) = P.right.anchor z.val.1 :=
  (P.right.act_anchor ⟨(z.val.2,P.right.division z),(division_target G SG H SH P z).symm⟩).symm.trans
    (congrArg P.right.anchor (division_act G SG H SH P z))

omit [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O]
  [IsManifold (modelWithCorners n) ∞ A] in
theorem division_unique (z : P.right.EqualBase) (a : A) (ha : P.right.anchor z.val.2 = H.target a)
    (h : P.right.act ⟨(z.val.2,a),ha⟩ = z.val.1) : P.right.division z = a := by
  have he : P.right.actionPairing ⟨(z.val.2,a),ha⟩ = z := Subtype.ext (Prod.ext h rfl)
  exact (congrArg P.right.division he).symm.trans (P.right.division_action ⟨(z.val.2,a),ha⟩)

abbrev CoverArrow := Pullback.Arrow G SG P.right.projection P.right.projection_etale
abbrev coverOperations := Pullback.operations G SG P.right.projection P.right.projection_etale
abbrev coverGeometry := Pullback.geometry G SG P.right.projection P.right.projection_etale

def actedPair (a : CoverArrow G SG H SH P) : P.right.EqualBase :=
  ⟨(P.left.act a.val.1,a.val.2),(P.left.projection a.val.1).trans a.property⟩

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actedPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (actedPair G SG H SH P) :=
  modelLift_smooth P.right.projection_smooth P.right.projection_etale
    (fun a : CoverArrow G SG H SH P => P.left.act a.val.1) (fun a => a.val.2) _
    (P.left.smooth.comp (sheets (Pullback.sourceArrowTarget_etale G SG P.right.projection P.right.projection_etale).contMDiff
      P.right.projection_etale).smooth_proj)
    (Pullback.target_etale G SG P.right.projection P.right.projection_etale).contMDiff.continuous

def arrowMap (a : CoverArrow G SG H SH P) : A := P.right.division (actedPair G SG H SH P a)

theorem arrowMap_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (arrowMap G SG H SH P) :=
  P.right.division_smooth.comp (actedPair_smooth G SG H SH P)

theorem arrowMap_source (a : CoverArrow G SG H SH P) :
    H.source (arrowMap G SG H SH P a) = P.right.anchor a.val.1.val.1 :=
  (division_source G SG H SH P (actedPair G SG H SH P a)).trans (P.left.anchor a.val.1)

theorem arrowMap_target (a : CoverArrow G SG H SH P) :
    H.target (arrowMap G SG H SH P a) = P.right.anchor a.val.2 :=
  division_target G SG H SH P (actedPair G SG H SH P a)

theorem arrowMap_act (a : CoverArrow G SG H SH P) :
    P.right.act ⟨(a.val.2,arrowMap G SG H SH P a),(arrowMap_target G SG H SH P a).symm⟩ = P.left.act a.val.1 :=
  division_act G SG H SH P (actedPair G SG H SH P a)

theorem arrowMap_unit (e : E) : arrowMap G SG H SH P ((coverOperations G SG H SH P).unit e) = H.unit (P.right.anchor e) := by
  apply division_unique G SG H SH P _ _ (Operations.Laws.unit_target (G := H) _).symm
  exact (P.right.act_unit e).trans (P.left.unit e).symm

theorem arrowMap_composition (a b : CoverArrow G SG H SH P)
    (hab : (coverOperations G SG H SH P).target a = (coverOperations G SG H SH P).source b) :
    arrowMap G SG H SH P ((coverOperations G SG H SH P).comp a b hab) =
      H.comp (arrowMap G SG H SH P a) (arrowMap G SG H SH P b)
        ((arrowMap_target G SG H SH P a).trans
          ((congrArg P.right.anchor hab).trans (arrowMap_source G SG H SH P b).symm)) := by
  let ha := arrowMap G SG H SH P a
  let hb := arrowMap G SG H SH P b
  have haT : P.right.anchor b.val.1.val.1 = H.target ha :=
    (congrArg P.right.anchor hab).symm.trans (arrowMap_target G SG H SH P a).symm
  have hbT : P.right.anchor b.val.2 = H.target hb := (arrowMap_target G SG H SH P b).symm
  have hmid : G.target a.val.1.val.2 = G.source b.val.1.val.2 :=
    a.property.trans ((congrArg P.right.projection hab).trans b.val.1.property)
  have hcomp : H.target ha = H.source hb :=
    (arrowMap_target G SG H SH P a).trans
      ((congrArg P.right.anchor hab).trans (arrowMap_source G SG H SH P b).symm)
  have haspec : P.right.act ⟨(b.val.1.val.1,ha),haT⟩ = P.left.act a.val.1 := by
    refine Eq.trans ?_ (arrowMap_act G SG H SH P a)
    apply congrArg P.right.act
    exact Subtype.ext (Prod.ext hab.symm rfl)
  apply division_unique G SG H SH P _ _
    (hbT.trans (Operations.Laws.comp_target (G := H) ha hb hcomp).symm)
  change P.right.act ⟨(b.val.2,H.comp ha hb hcomp),_⟩ =
    P.left.act ⟨(a.val.1.val.1,G.comp a.val.1.val.2 b.val.1.val.2 hmid),_⟩
  refine (P.right.act_comp b.val.2 ha hb hcomp hbT).trans ?_
  calc
    P.right.act ⟨(P.right.act ⟨(b.val.2,hb),hbT⟩,ha),_⟩ =
        P.right.act ⟨(P.left.act b.val.1,ha),(P.left.anchor b.val.1).trans haT⟩ := by
      apply congrArg P.right.act
      exact Subtype.ext (Prod.ext (arrowMap_act G SG H SH P b) rfl)
    _ = P.left.act ⟨(P.right.act ⟨(b.val.1.val.1,ha),haT⟩,b.val.1.val.2),
        (P.right.invariant ⟨(b.val.1.val.1,ha),haT⟩).trans b.val.1.property⟩ :=
      (P.left.commute b.val.1.val.1 b.val.1.val.2 ha b.val.1.property haT).symm
    _ = P.left.act ⟨(P.left.act a.val.1,b.val.1.val.2),(P.left.projection a.val.1).trans hmid⟩ := by
      apply congrArg P.left.act
      exact Subtype.ext (Prod.ext haspec rfl)
    _ = _ := (P.left.comp a.val.1.val.1 a.val.1.val.2 b.val.1.val.2 hmid a.val.1.property).symm

/-- Smooth division turns the bibundle into an honest functor on its cover pullback groupoid. -/
def inducedFunctor : SmoothNativeGroupoid.Functor (m := m) (n := n) (coverOperations G SG H SH P) H where
  obj := P.right.anchor
  map := arrowMap G SG H SH P
  obj_smooth := P.right.anchor_smooth
  map_smooth := arrowMap_smooth G SG H SH P
  source := arrowMap_source G SG H SH P
  target := arrowMap_target G SG H SH P
  unit := arrowMap_unit G SG H SH P
  composition := arrowMap_composition G SG H SH P

def ofBibundle : Span (m := m) (n := n) G SG H where
  dimension := m
  Carrier := E
  cover := P.right.projection
  cover_etale := P.right.projection_etale
  cover_surjective := P.right.projection_surjective
  functor := inducedFunctor G SG H SH P

end SquareKit.SmoothNativeAnafunctor
