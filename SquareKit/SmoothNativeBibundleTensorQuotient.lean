import SquareKit.SmoothNativeBibundleTensor

/-! The middle-arrow balancing relation and the topology of its ordinary quotient. -/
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

/-- Balancing uses the two actual native actions with their source and target equations. -/
def Balanced (x y : Raw G SG H SH K SK P Q) : Prop :=
  ∃ g : A, ∃ hp : P.right.anchor x.val.1 = H.target g,
    ∃ hq : Q.right.projection y.val.2 = H.source g,
      P.right.act ⟨(x.val.1,g),hp⟩ = y.val.1 ∧ Q.left.act ⟨(y.val.2,g),hq⟩ = x.val.2

/-- A native point gives a split fiber at any equal pair of specified anchors. -/
def pointFiberAt (e : E) (b : B) (o : O)
    (hb : P.right.projection e = b) (ha : P.right.anchor e = o) :
    SheafGroupoid.Bundle.Fiber (SmoothNativeGroupoid.Realization.operations H SH)
      (SmoothNativeGroupoid.Realization.operations G SG).objects (leftSheaf G SG H SH P).right.family
      (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
        ⟨pointSection m B b⟩) ⟨pointSection n O o⟩ :=
  ⟨pointSection m E e, Prod.ext
    ((map_pointSection P.right.projection P.right.projection_smooth e).trans (congrArg (pointSection m B) hb))
    ((map_pointSection P.right.anchor P.right.anchor_smooth e).trans (congrArg (pointSection n O) ha))⟩

theorem rightAct_point {b : (SmoothNativeGroupoid.Realization.operations G SG).Section realStage}
    {a c : (SmoothNativeGroupoid.Realization.operations H SH).Section realStage} (g : a ⟶ c)
    (z : SheafGroupoid.Bundle.Fiber (SmoothNativeGroupoid.Realization.operations H SH)
      (SmoothNativeGroupoid.Realization.operations G SG).objects (leftSheaf G SG H SH P).right.family
      (SheafGroupoid.Bundle.atSection b) c)
    (q : P.right.ActionDomain) (hz : z.val = pointSection m E q.val.1)
    (hg : SheafGroupoid.sectionEquiv g.map = pointSection n A q.val.2) :
    ((leftSheaf G SG H SH P).right.act (SheafGroupoid.Bundle.atSection b) g z).val =
      pointSection m E (P.right.act q) := by
  let e := SheafGroupoid.Bundle.FromTotal.fiberEquiv (SmoothNativeGroupoid.Realization.operations H SH)
    (Realization.projection G SG P) (Realization.anchor G SG P) (SheafGroupoid.Bundle.atSection b) c z
  have hi : SheafGroupoid.sectionEquiv
      (SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction e.val g.map
        (e.property.2.trans g.target.symm)) = pointSection m P.right.ActionDomain q := by
    apply Types.ext_of_isPullback (SheafImage.sections_isPullback
      (SmoothNativePrincipalBundle.Realization.square P.right.toRightAction) realStage)
    · rw [← SheafGroupoid.sectionEquiv_comp, SmoothNativePrincipalBundle.Realization.actionPair_first]
      change SheafGroupoid.sectionEquiv (SheafGroupoid.sectionEquiv.symm z.val) = _
      rw [Equiv.apply_symm_apply]
      exact hz.trans (map_pointSection (fun t : P.right.ActionDomain => t.val.1)
        (sheets P.right.anchor_smooth SH.target_etale).smooth_proj q).symm
    · rw [← SheafGroupoid.sectionEquiv_comp, SmoothNativePrincipalBundle.Realization.actionPair_second]
      exact hg.trans (map_pointSection (fun t : P.right.ActionDomain => t.val.2)
        (model_second_smooth P.right.anchor_smooth SH.target_etale) q).symm
  change SheafGroupoid.sectionEquiv
    (SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction e.val g.map
      (e.property.2.trans g.target.symm) ≫ map P.right.act P.right.act_smooth) = _
  rw [SheafGroupoid.sectionEquiv_comp, hi]
  exact map_pointSection P.right.act P.right.act_smooth q

def pairSection (z : Raw G SG H SH K SK P Q) : (ordinarySource G SG H SH K SK P Q).obj.obj realStage :=
  SheafGroupoid.Bundle.BalancedProduct.pairPoint (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection z.val.1)⟩)
    ⟨pointSection n O (P.right.anchor z.val.1)⟩
    (pointFiberAt G SG H SH P z.val.1 _ _ rfl rfl)
    ⟨pointSection k V (Q.right.anchor z.val.2)⟩
    (pointFiberAt H SH K SK Q z.val.2 _ _ z.property.symm rfl)

theorem rawIso_point (z : Raw G SG H SH K SK P Q) :
    (rawIso G SG H SH K SK P Q).hom.hom.app realStage (pointSection m (Raw G SG H SH K SK P Q) z) =
      pairSection G SG H SH K SK P Q z := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback (ordinarySquare G SG H SH K SK P Q) realStage)
  · have h := congrArg (fun f => f.hom.app realStage (pointSection m (Raw G SG H SH K SK P Q) z))
      (rawIso_first G SG H SH K SK P Q)
    exact h.trans (map_pointSection (fun t : Raw G SG H SH K SK P Q => t.val.1)
      (sheets P.right.anchor_smooth Q.right.projection_etale).smooth_proj z)
  · have h := congrArg (fun f => f.hom.app realStage (pointSection m (Raw G SG H SH K SK P Q) z))
      (rawIso_second G SG H SH K SK P Q)
    exact h.trans (map_pointSection (fun t : Raw G SG H SH K SK P Q => t.val.2)
      (model_second_smooth P.right.anchor_smooth Q.right.projection_etale) z)

/-- Equality of quotient images is exactly equality under the genuine sheaf balanced map. -/
theorem quotientMap_eq_iff (x y : Raw G SG H SH K SK P Q) :
    quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y ↔
      (SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
        (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left).hom.app realStage
        (pairSection G SG H SH K SK P Q x) =
      (SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
        (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left).hom.app realStage
        (pairSection G SG H SH K SK P Q y) := by
  let bm := SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
    (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
  have he (z : Raw G SG H SH K SK P Q) :
      pointSection m (Total G SG H SH K SK P Q) (quotientMap G SG H SH K SK P Q z) =
      (totalIso G SG H SH K SK P Q).inv.hom.app realStage (bm.hom.app realStage
        (pairSection G SG H SH K SK P Q z)) := by
    rw [← map_pointSection (quotientMap G SG H SH K SK P Q) (quotientMap_smooth G SG H SH K SK P Q) z,
      quotientMap_realization]
    exact congrArg (fun t => (totalIso G SG H SH K SK P Q).inv.hom.app realStage (bm.hom.app realStage t))
      (rawIso_point G SG H SH K SK P Q z)
  constructor
  · intro h
    apply (SmoothOpenSite.realSections.mapIso (totalIso G SG H SH K SK P Q)).toEquiv.symm.injective
    exact (he x).symm.trans ((congrArg (pointSection m (Total G SG H SH K SK P Q)) h).trans (he y))
  · intro h
    apply (pointSection m (Total G SG H SH K SK P Q)).injective
    exact (he x).trans ((congrArg ((totalIso G SG H SH K SK P Q).inv.hom.app realStage) h).trans (he y).symm)

theorem pairSection_eq (z : Raw G SG H SH K SK P Q) (b : B) (v : V)
    (hb : P.right.projection z.val.1 = b) (hv : Q.right.anchor z.val.2 = v) :
    pairSection G SG H SH K SK P Q z =
      SheafGroupoid.Bundle.BalancedProduct.pairPoint (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right
        (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG) ⟨pointSection m B b⟩)
        ⟨pointSection n O (P.right.anchor z.val.1)⟩
        (pointFiberAt G SG H SH P z.val.1 b _ hb rfl) ⟨pointSection k V v⟩
        (pointFiberAt H SH K SK Q z.val.2 _ v z.property.symm hv) := by
  subst b
  subst v
  rfl

theorem quotientMap_eq_anchors (x y : Raw G SG H SH K SK P Q)
    (h : quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y) :
    P.right.projection x.val.1 = P.right.projection y.val.1 ∧
      Q.right.anchor x.val.2 = Q.right.anchor y.val.2 := by
  have hs := (quotientMap_eq_iff G SG H SH K SK P Q x y).mp h
  constructor
  · apply (pointSection m B).injective
    exact congrArg (fun z => z.1.1) hs
  · apply (pointSection k V).injective
    exact congrArg (fun z => z.1.2) hs

theorem quotientMap_kernel_common (x y : Raw G SG H SH K SK P Q)
    (hb : P.right.projection y.val.1 = P.right.projection x.val.1)
    (hv : Q.right.anchor y.val.2 = Q.right.anchor x.val.2) :
    quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y ↔
      (rightSheaf H SH K SK Q).left.act
        (SheafGroupoid.Bundle.connector (leftSheaf G SG H SH P).right
          (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
            ⟨pointSection m B (P.right.projection x.val.1)⟩)
          (pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl)
          (pointFiberAt G SG H SH P y.val.1 _ _ hb rfl))
        ⟨pointSection k V (Q.right.anchor x.val.2)⟩
        (pointFiberAt H SH K SK Q y.val.2 _ _ y.property.symm hv) =
          pointFiberAt H SH K SK Q x.val.2 _ _ x.property.symm rfl := by
  rw [eq_comm, quotientMap_eq_iff]
  rw [pairSection_eq G SG H SH K SK P Q y _ _ hb hv]
  exact SheafGroupoid.Bundle.BalancedProduct.balancedMap_kernel
    (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
    _ _ _ _ _ _ _ _

theorem balanced_of_quotientMap_eq (x y : Raw G SG H SH K SK P Q)
    (h : quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y) :
    Balanced G SG H SH K SK P Q x y := by
  obtain ⟨hb,hv⟩ := quotientMap_eq_anchors G SG H SH K SK P Q x y h
  let px := pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl
  let py := pointFiberAt G SG H SH P y.val.1 _ _ hb.symm rfl
  let g := SheafGroupoid.Bundle.connector (leftSheaf G SG H SH P).right _ px py
  let a := realSectionEquiv n A (SheafGroupoid.sectionEquiv g.map)
  have ha : pointSection n A a = SheafGroupoid.sectionEquiv g.map := Equiv.symm_apply_apply _ _
  have hs : Q.right.projection y.val.2 = H.source a := by
    apply (pointSection n O).injective
    have hh := ((SmoothNativeGroupoid.Realization.operations H SH).sectionArrowEquiv _ _ g).property.1
    exact (congrArg (pointSection n O) y.property.symm).trans
      (hh.symm.trans ((congrArg ((map H.source SH.source_etale.contMDiff).hom.app realStage) ha.symm).trans
        (map_pointSection H.source SH.source_etale.contMDiff a)))
  have ht : P.right.anchor x.val.1 = H.target a := by
    apply (pointSection n O).injective
    have hh := ((SmoothNativeGroupoid.Realization.operations H SH).sectionArrowEquiv _ _ g).property.2
    exact hh.symm.trans ((congrArg ((map H.target SH.target_etale.contMDiff).hom.app realStage) ha.symm).trans
      (map_pointSection H.target SH.target_etale.contMDiff a))
  refine ⟨a,ht,hs,?_,?_⟩
  · apply (pointSection m E).injective
    exact (rightAct_point G SG H SH P g px ⟨(x.val.1,a),ht⟩ rfl ha.symm).symm.trans
      (congrArg Subtype.val (SheafGroupoid.Bundle.connector_spec (leftSheaf G SG H SH P).right _ px py))
  · have hk := (quotientMap_kernel_common G SG H SH K SK P Q x y hb.symm hv.symm).mp h
    apply (pointSection n F).injective
    exact (Principality.leftAct_point H SH Q g _
      (pointFiberAt H SH K SK Q y.val.2 _ _ y.property.symm hv.symm)
      ⟨(y.val.2,a),hs⟩ rfl ha.symm).symm.trans (congrArg Subtype.val hk)

theorem connector_of_native (x y : Raw G SG H SH K SK P Q)
    (hb : P.right.projection y.val.1 = P.right.projection x.val.1)
    (a : A) (hp : P.right.anchor x.val.1 = H.target a)
    (hq : Q.right.projection y.val.2 = H.source a)
    (hpact : P.right.act ⟨(x.val.1,a),hp⟩ = y.val.1) :
    Principality.pointArrow H SH a (hq.symm.trans y.property.symm) hp.symm =
      SheafGroupoid.Bundle.connector (leftSheaf G SG H SH P).right
        (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
          ⟨pointSection m B (P.right.projection x.val.1)⟩)
        (pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl)
        (pointFiberAt G SG H SH P y.val.1 _ _ hb rfl) := by
  apply SheafGroupoid.Bundle.connector_unique (leftSheaf G SG H SH P).right
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection x.val.1)⟩)
    (pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl)
    (pointFiberAt G SG H SH P y.val.1 _ _ hb rfl)
    (Principality.pointArrow H SH a (hq.symm.trans y.property.symm) hp.symm)
  apply Subtype.ext
  exact (rightAct_point G SG H SH P _ (pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl)
    ⟨(x.val.1,a),hp⟩ rfl (Principality.pointArrow_value H SH a _ _)).trans
      (congrArg (pointSection m E) hpact)

theorem quotientMap_eq_of_balanced (x y : Raw G SG H SH K SK P Q)
    (h : Balanced G SG H SH K SK P Q x y) :
    quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y := by
  obtain ⟨a,hp,hq,hpact,hqact⟩ := h
  have hb : P.right.projection y.val.1 = P.right.projection x.val.1 :=
    (congrArg P.right.projection hpact).symm.trans (P.right.invariant ⟨(x.val.1,a),hp⟩)
  have hv : Q.right.anchor y.val.2 = Q.right.anchor x.val.2 :=
    (Q.left.anchor ⟨(y.val.2,a),hq⟩).symm.trans (congrArg Q.right.anchor hqact)
  let px := pointFiberAt G SG H SH P x.val.1 _ _ rfl rfl
  let py := pointFiberAt G SG H SH P y.val.1 _ _ hb rfl
  let g := Principality.pointArrow H SH a (hq.symm.trans y.property.symm) hp.symm
  have hc := connector_of_native G SG H SH K SK P Q x y hb a hp hq hpact
  apply (quotientMap_kernel_common G SG H SH K SK P Q x y hb hv).mpr
  change (rightSheaf H SH K SK Q).left.act (SheafGroupoid.Bundle.connector _ _ px py) _ _ = _
  rw [← hc]
  apply Subtype.ext
  exact (Principality.leftAct_point H SH Q g _
    (pointFiberAt H SH K SK Q y.val.2 _ _ y.property.symm hv)
    ⟨(y.val.2,a),hq⟩ rfl (Principality.pointArrow_value H SH a _ _)).trans
      (congrArg (pointSection n F) hqact)

/-- The kernel is precisely native middle-arrow balancing, with both actions retained. -/
theorem quotientMap_eq_balanced (x y : Raw G SG H SH K SK P Q) :
    quotientMap G SG H SH K SK P Q x = quotientMap G SG H SH K SK P Q y ↔ Balanced G SG H SH K SK P Q x y :=
  ⟨balanced_of_quotientMap_eq G SG H SH K SK P Q x y,
    quotientMap_eq_of_balanced G SG H SH K SK P Q x y⟩

/-- The equivalence relation is the native arrow relation; its laws follow from the proved kernel. -/
def balancingSetoid : Setoid (Raw G SG H SH K SK P Q) where
  r := Balanced G SG H SH K SK P Q
  iseqv := {
    refl x := (quotientMap_eq_balanced G SG H SH K SK P Q x x).mp rfl
    symm := fun {x y} h => (quotientMap_eq_balanced G SG H SH K SK P Q y x).mp
      ((quotientMap_eq_balanced G SG H SH K SK P Q x y).mpr h).symm
    trans := fun {x y z} hxy hyz => (quotientMap_eq_balanced G SG H SH K SK P Q x z).mp
      (((quotientMap_eq_balanced G SG H SH K SK P Q x y).mpr hxy).trans
        ((quotientMap_eq_balanced G SG H SH K SK P Q y z).mpr hyz)) }

/-- The ordinary quotient carries the quotient topology of actual composable native pairs. -/
abbrev Quotient := _root_.Quotient (balancingSetoid G SG H SH K SK P Q)

def quotientContinuousMap : C(Raw G SG H SH K SK P Q, Total G SG H SH K SK P Q) :=
  ⟨quotientMap G SG H SH K SK P Q,(quotientMap_smooth G SG H SH K SK P Q).continuous⟩

theorem quotientMap_isQuotientMap : Topology.IsQuotientMap (quotientContinuousMap G SG H SH K SK P Q) :=
  (quotientMap_etale G SG H SH K SK P Q).isOpenMap.isQuotientMap
    (quotientMap_smooth G SG H SH K SK P Q).continuous (quotientMap_surjective G SG H SH K SK P Q)

/-- The quotient topology agrees with the globally recovered tensor manifold topology. -/
def quotientHomeomorph : Quotient G SG H SH K SK P Q ≃ₜ Total G SG H SH K SK P Q :=
  (Homeomorph.Quotient.congrRight (r := balancingSetoid G SG H SH K SK P Q)
    (r' := Setoid.ker (quotientContinuousMap G SG H SH K SK P Q))
    (fun x y => (quotientMap_eq_balanced G SG H SH K SK P Q x y).symm)).trans
    (quotientMap_isQuotientMap G SG H SH K SK P Q).homeomorph

@[simp] theorem quotientHomeomorph_mk (z : Raw G SG H SH K SK P Q) :
    quotientHomeomorph G SG H SH K SK P Q (_root_.Quotient.mk _ z) = quotientMap G SG H SH K SK P Q z := rfl

def quotientProjection : Quotient G SG H SH K SK P Q → B :=
  (recovered G SG H SH K SK P Q).right.projection ∘ quotientHomeomorph G SG H SH K SK P Q

theorem quotientProjection_localHomeomorph : IsLocalHomeomorph (quotientProjection G SG H SH K SK P Q) :=
  (recovered G SG H SH K SK P Q).right.projection_etale.isLocalHomeomorph.comp
    (quotientHomeomorph G SG H SH K SK P Q).isLocalHomeomorph

/-- Projection sheets on the proved quotient topology supply its atlas. -/
def quotientSheets : SmoothLocalHomeomorph.ProjectionSheets (quotientProjection G SG H SH K SK P Q) where
  sheet z := Classical.choose (quotientProjection_localHomeomorph G SG H SH K SK P Q z)
  mem_source z := (Classical.choose_spec (quotientProjection_localHomeomorph G SG H SH K SK P Q z)).1
  projection z := (Classical.choose_spec (quotientProjection_localHomeomorph G SG H SH K SK P Q z)).2.symm

instance quotientCharts : ChartedSpace (Space m) (Quotient G SG H SH K SK P Q) :=
  (quotientSheets G SG H SH K SK P Q).chartedSpace
instance quotientManifold : IsManifold (modelWithCorners m) ∞ (Quotient G SG H SH K SK P Q) :=
  (quotientSheets G SG H SH K SK P Q).isManifold

theorem quotientProjection_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
    (quotientProjection G SG H SH K SK P Q) := (quotientSheets G SG H SH K SK P Q).localDiffeomorph

/-- The quotient atlas agrees smoothly with global realization, over the actual base projection. -/
def quotientDiffeomorph : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    (Quotient G SG H SH K SK P Q) (Total G SG H SH K SK P Q) ∞ :=
  SmoothEtaleMaps.diffeomorphOver (quotientProjection_etale G SG H SH K SK P Q)
    (recovered G SG H SH K SK P Q).right.projection_etale
    (quotientHomeomorph G SG H SH K SK P Q) (quotientHomeomorph G SG H SH K SK P Q).continuous
    (quotientHomeomorph G SG H SH K SK P Q).bijective rfl

@[simp] theorem quotientDiffeomorph_mk (z : Raw G SG H SH K SK P Q) :
    quotientDiffeomorph G SG H SH K SK P Q (_root_.Quotient.mk _ z) = quotientMap G SG H SH K SK P Q z := rfl

theorem quotient_mk_eq : (_root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q)) =
    (quotientDiffeomorph G SG H SH K SK P Q).symm ∘ quotientMap G SG H SH K SK P Q := by
  funext z
  exact ((quotientDiffeomorph G SG H SH K SK P Q).toEquiv.symm_apply_apply (_root_.Quotient.mk _ z)).symm

/-- The actual orbit projection is smooth for the constructed quotient atlas. -/
theorem quotient_mk_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (_root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q)) := by
  rw [quotient_mk_eq]
  exact (quotientDiffeomorph G SG H SH K SK P Q).symm.contMDiff.comp (quotientMap_smooth G SG H SH K SK P Q)

def balanceLeft (e : E) (f : F) (a : A)
    (hp : P.right.anchor e = H.target a) (hq : Q.right.projection f = H.source a) : Raw G SG H SH K SK P Q :=
  ⟨(e,Q.left.act ⟨(f,a),hq⟩),hp.trans (Q.left.projection ⟨(f,a),hq⟩).symm⟩

def balanceRight (e : E) (f : F) (a : A)
    (hp : P.right.anchor e = H.target a) (hq : Q.right.projection f = H.source a) : Raw G SG H SH K SK P Q :=
  ⟨(P.right.act ⟨(e,a),hp⟩,f),(P.right.act_anchor ⟨(e,a),hp⟩).trans hq.symm⟩

/-- The orbit projection satisfies the actual balancing equation. -/
theorem quotient_balance (e : E) (f : F) (a : A)
    (hp : P.right.anchor e = H.target a) (hq : Q.right.projection f = H.source a) :
    _root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q) (balanceLeft G SG H SH K SK P Q e f a hp hq) =
      _root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q) (balanceRight G SG H SH K SK P Q e f a hp hq) :=
  _root_.Quotient.sound ⟨a,hp,hq,rfl,rfl⟩

/-- Holding the first point fixed loses no information about the second point in the balanced quotient. -/
theorem quotient_same_first_injective (x y : Raw G SG H SH K SK P Q)
    (hfirst : x.val.1 = y.val.1)
    (h : _root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q) x = _root_.Quotient.mk _ y) :
    x = y := by
  rcases x with ⟨⟨e,f⟩,hx⟩
  rcases y with ⟨⟨e',f'⟩,hy⟩
  change e = e' at hfirst
  subst e'
  obtain ⟨a,hp,hq,hpact,hqact⟩ := _root_.Quotient.exact h
  have hu : (⟨a,hp⟩ : {a : A // P.right.anchor e = H.target a}) =
      ⟨H.unit (P.right.anchor e),(Operations.Laws.unit_target (G := H) _).symm⟩ :=
    (P.right.unique_arrows e e rfl).unique hpact (P.right.act_unit e)
  have ha : a = H.unit (Q.right.projection f') :=
    (congrArg Subtype.val hu).trans (congrArg H.unit hy)
  have hd : (⟨(f',a),hq⟩ : Q.LeftDomain) =
      ⟨(f',H.unit (Q.right.projection f')),(Operations.Laws.unit_source (G := H) _).symm⟩ :=
    Subtype.ext (Prod.ext rfl ha)
  change Q.left.act ⟨(f',a),hq⟩ = f at hqact
  rw [hd,Q.left.unit] at hqact
  exact Subtype.ext (Prod.ext rfl hqact.symm)

def rightActionPair (e : E) (f : F) (a : W)
    (he : P.right.anchor e = Q.right.projection f) (ha : Q.right.anchor f = K.target a) : Raw G SG H SH K SK P Q :=
  ⟨(e,Q.right.act ⟨(f,a),ha⟩),he.trans (Q.right.invariant ⟨(f,a),ha⟩).symm⟩

/-- A right-action arrow remains recoverable from its action on a tensor class. -/
theorem quotient_rightAction_injective (e : E) (f : F) (a b : W)
    (he : P.right.anchor e = Q.right.projection f)
    (ha : Q.right.anchor f = K.target a) (hb : Q.right.anchor f = K.target b)
    (h : _root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q)
      (rightActionPair G SG H SH K SK P Q e f a he ha) =
      _root_.Quotient.mk _ (rightActionPair G SG H SH K SK P Q e f b he hb)) : a = b := by
  have hp := quotient_same_first_injective G SG H SH K SK P Q
    (rightActionPair G SG H SH K SK P Q e f a he ha)
    (rightActionPair G SG H SH K SK P Q e f b he hb) rfl h
  have hact := congrArg (fun z => z.val.2) hp
  have hi : (⟨(f,a),ha⟩ : Q.right.ActionDomain) = ⟨(f,b),hb⟩ := by
    apply Q.right.actionPairing.injective
    exact Subtype.ext (Prod.ext hact rfl)
  exact congrArg (fun z => z.val.2) hi

end SquareKit.SmoothNativeBibundle.Tensor
