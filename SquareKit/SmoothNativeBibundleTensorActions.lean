import SquareKit.SmoothNativeBibundleTensorMaps

/-! The middle-arrow balancing relation and the topology of its ordinary quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Recovery
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}
  {P Q : SheafGroupoid.Bibundle (SmoothNativeGroupoid.Realization.operations G SG)
    (SmoothNativeGroupoid.Realization.operations H SH)}

theorem counit_right
    (x : (SmoothNativeGroupoid.Realization.operations G SG).objects.obj.Elements)
    {a b : (SmoothNativeGroupoid.Realization.operations H SH).Section x.obj} (g : a ⟶ b)
    (z : SheafGroupoid.Bundle.Fiber (SmoothNativeGroupoid.Realization.operations H SH)
      (SmoothNativeGroupoid.Realization.operations G SG).objects (realized G SG P).right.family x b) :
    (counitFamily G SG P).app (SheafGroupoid.Bundle.point _ _ x a)
      ((realized G SG P).right.act x g z) =
    P.right.act x g ((counitFamily G SG P).app (SheafGroupoid.Bundle.point _ _ x b) z) :=
  (counitIso G SG P).hom.equivariant x g z
end SquareKit.SmoothNativeBibundle.Recovery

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

lemma quotientHom_anchor : quotientHom G SG H SH K SK P Q ≫
    ManifoldRealization.map (recovered G SG H SH K SK P Q).right.anchor (recovered G SG H SH K SK P Q).right.anchor_smooth =
      second G SG H SH K SK P Q ≫ ManifoldRealization.map Q.right.anchor Q.right.anchor_smooth := by
  erw [← Recovery.totalIso_anchor G SG (sheafTensor G SG H SH K SK P Q)]
  simp only [quotientHom, Category.assoc, Iso.inv_hom_id_assoc]
  erw [SheafGroupoid.Bundle.BalancedProduct.balancedMap_anchor]
  erw [← leftIso_anchor H SH K SK Q]
  have h := congrArg (fun f => f ≫ ManifoldRealization.map Q.right.anchor Q.right.anchor_smooth)
    (rawIso_second G SG H SH K SK P Q)
  simp only [ordinarySecond, Category.assoc] at h
  convert h using 1

theorem quotientMap_anchor (z : Raw G SG H SH K SK P Q) :
    (recovered G SG H SH K SK P Q).right.anchor (quotientMap G SG H SH K SK P Q z) =
      Q.right.anchor z.val.2 := by
  have h := quotientHom_anchor G SG H SH K SK P Q
  rw [← quotientMap_realization, second, ← ManifoldRealization.map_comp,
    ← ManifoldRealization.map_comp] at h
  exact congrFun (ManifoldRealization.map_injective _ _ h) z

/-- The actual left outer action changes only the first representative. -/
def leftActionPair (e : E) (f : F) (a : C)
    (he : P.right.anchor e = Q.right.projection f) (ha : P.right.projection e = G.source a) :
    Raw G SG H SH K SK P Q :=
  ⟨(P.left.act ⟨(e,a),ha⟩,f),(P.left.anchor ⟨(e,a),ha⟩).trans he⟩

theorem quotientMap_total_point (z : Raw G SG H SH K SK P Q) :
    (totalIso G SG H SH K SK P Q).hom.hom.app realStage
      (pointSection m (Total G SG H SH K SK P Q) (quotientMap G SG H SH K SK P Q z)) =
    (SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
      (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left).hom.app realStage
      (pairSection G SG H SH K SK P Q z) := by
  rw [← map_pointSection (quotientMap G SG H SH K SK P Q) (quotientMap_smooth G SG H SH K SK P Q) z,
    quotientMap_realization]
  change (totalIso G SG H SH K SK P Q).hom.hom.app realStage
    ((totalIso G SG H SH K SK P Q).inv.hom.app realStage _) = _
  rw [← rawIso_point G SG H SH K SK P Q z]
  exact congrArg (fun t => t.hom.app realStage
    ((SheafGroupoid.Bundle.BalancedProduct.balancedMap (leftSheaf G SG H SH P).right
      (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left).hom.app realStage
      ((rawIso G SG H SH K SK P Q).hom.hom.app realStage (pointSection m (Raw G SG H SH K SK P Q) z))))
    (Iso.inv_hom_id (totalIso G SG H SH K SK P Q))

def tensorFiber (z : Raw G SG H SH K SK P Q) :=
  SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection z.val.1)⟩)
    ⟨pointSection n O (P.right.anchor z.val.1)⟩
    (pointFiberAt G SG H SH P z.val.1 _ _ rfl rfl)
    ⟨pointSection k V (Q.right.anchor z.val.2)⟩
    (pointFiberAt H SH K SK Q z.val.2 _ _ z.property.symm rfl)

def quotientFiber (z : Raw G SG H SH K SK P Q) :=
  pointFiberAt G SG K SK (recovered G SG H SH K SK P Q) (quotientMap G SG H SH K SK P Q z)
    (P.right.projection z.val.1) (Q.right.anchor z.val.2)
    (congrFun (quotientMap_projection G SG H SH K SK P Q) z)
    (quotientMap_anchor G SG H SH K SK P Q z)

theorem quotientFiber_counit (z : Raw G SG H SH K SK P Q) :
    (Recovery.counitFamily G SG (sheafTensor G SG H SH K SK P Q)).app _
      (quotientFiber G SG H SH K SK P Q z) = tensorFiber G SG H SH K SK P Q z := by
  have h := (Recovery.counitFamily_section G SG (sheafTensor G SG H SH K SK P Q)
    ⟨pointSection m B (P.right.projection z.val.1)⟩
    ⟨pointSection k V (Q.right.anchor z.val.2)⟩ (quotientFiber G SG H SH K SK P Q z)).symm.trans
    (quotientMap_total_point G SG H SH K SK P Q z)
  erw [pairSection, SheafGroupoid.Bundle.BalancedFactorization.balancedMap_pair] at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem quotient_rightAction (e : E) (f : F) (a : W)
    (he : P.right.anchor e = Q.right.projection f) (ha : Q.right.anchor f = K.target a) :
    (recovered G SG H SH K SK P Q).right.act
      ⟨(quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩,a),
        (quotientMap_anchor G SG H SH K SK P Q ⟨(e,f),he⟩).trans ha⟩ =
    quotientMap G SG H SH K SK P Q (rightActionPair G SG H SH K SK P Q e f a he ha) := by
  let z : Raw G SG H SH K SK P Q := ⟨(e,f),he⟩
  let b := P.right.projection e
  let o := P.right.anchor e
  let c := Principality.pointArrow K SK a rfl ha.symm
  let q := pointFiberAt H SH K SK Q f o (Q.right.anchor f) he.symm rfl
  let qz := quotientFiber G SG H SH K SK P Q z
  have hv := rightAct_point G SG K SK (recovered G SG H SH K SK P Q) c qz
    ⟨(quotientMap G SG H SH K SK P Q z,a),(quotientMap_anchor G SG H SH K SK P Q z).trans ha⟩
    rfl (Principality.pointArrow_value K SK a rfl ha.symm)
  have hq := rightAct_point H SH K SK Q c q ⟨(f,a),ha⟩ rfl
    (Principality.pointArrow_value K SK a rfl ha.symm)
  have hc := Recovery.counitFamily_section G SG (sheafTensor G SG H SH K SK P Q)
    ⟨pointSection m B b⟩ ⟨pointSection k V (K.source a)⟩
    ((leftSheaf G SG K SK (recovered G SG H SH K SK P Q)).right.act
      (SheafGroupoid.Bundle.atSection ⟨pointSection m B b⟩) c qz)
  rw [hv] at hc
  have hn := Recovery.counit_right G SG (P := sheafTensor G SG H SH K SK P Q)
    (SheafGroupoid.Bundle.atSection ⟨pointSection m B b⟩) c qz
  erw [quotientFiber_counit G SG H SH K SK P Q z] at hn
  erw [hn] at hc
  apply (pointSection m (Total G SG H SH K SK P Q)).injective
  apply (SmoothOpenSite.realSections.mapIso (totalIso G SG H SH K SK P Q)).toEquiv.injective
  change (totalIso G SG H SH K SK P Q).hom.hom.app realStage _ = _
  erw [hc, quotientMap_total_point]
  let z' := rightActionPair G SG H SH K SK P Q e f a he ha
  have hp : P.right.projection z'.val.1 = b := rfl
  have hk : Q.right.anchor z'.val.2 = K.source a := Q.right.act_anchor ⟨(f,a),ha⟩
  rw [pairSection_eq G SG H SH K SK P Q z' b (K.source a) hp hk]
  have hq' : pointFiberAt H SH K SK Q z'.val.2 (P.right.anchor z'.val.1) (K.source a)
      z'.property.symm hk =
      (rightSheaf H SH K SK Q).right.act (SheafGroupoid.Bundle.atSection ⟨pointSection n O o⟩) c q := by
    apply Subtype.ext
    exact hq.symm
  rw [hq']
  exact (SheafGroupoid.Bundle.BalancedFactorization.balancedMap_equivariant
    (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
    (SheafGroupoid.Bundle.atSection ⟨pointSection m B b⟩) ⟨pointSection n O o⟩
    (pointFiberAt G SG H SH P e b o rfl rfl) c q).symm

theorem pairSection_at (z : Raw G SG H SH K SK P Q) (b : B) (o : O) (v : V)
    (hb : P.right.projection z.val.1 = b) (ho : P.right.anchor z.val.1 = o)
    (hv : Q.right.anchor z.val.2 = v) :
    pairSection G SG H SH K SK P Q z =
      SheafGroupoid.Bundle.BalancedProduct.pairPoint (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right
        (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG) ⟨pointSection m B b⟩)
        ⟨pointSection n O o⟩ (pointFiberAt G SG H SH P z.val.1 b o hb ho)
        ⟨pointSection k V v⟩ (pointFiberAt H SH K SK Q z.val.2 o v (z.property.symm.trans ho) hv) := by
  subst b
  subst o
  subst v
  rfl

theorem quotient_leftAction (e : E) (f : F) (a : C)
    (he : P.right.anchor e = Q.right.projection f) (ha : P.right.projection e = G.source a) :
    (recovered G SG H SH K SK P Q).left.act
      ⟨(quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩,a),
        (congrFun (quotientMap_projection G SG H SH K SK P Q) ⟨(e,f),he⟩).trans ha⟩ =
    quotientMap G SG H SH K SK P Q (leftActionPair G SG H SH K SK P Q e f a he ha) := by
  let z : Raw G SG H SH K SK P Q := ⟨(e,f),he⟩
  let b := P.right.projection e
  let o := P.right.anchor e
  let v := Q.right.anchor f
  let c := Principality.pointArrow G SG a ha.symm rfl
  let p := pointFiberAt G SG H SH P e b o rfl rfl
  let q := pointFiberAt H SH K SK Q f o v he.symm rfl
  let qz := quotientFiber G SG H SH K SK P Q z
  have hv := Principality.leftAct_point G SG (recovered G SG H SH K SK P Q) c
    ⟨pointSection k V v⟩ qz
    ⟨(quotientMap G SG H SH K SK P Q z,a),(congrFun (quotientMap_projection G SG H SH K SK P Q) z).trans ha⟩
    rfl (Principality.pointArrow_value G SG a ha.symm rfl)
  have hp := Principality.leftAct_point G SG P c ⟨pointSection n O o⟩ p ⟨(e,a),ha⟩ rfl
    (Principality.pointArrow_value G SG a ha.symm rfl)
  have hc := Recovery.counitFamily_section G SG (sheafTensor G SG H SH K SK P Q)
    ⟨pointSection m B (G.target a)⟩ ⟨pointSection k V v⟩
    ((leftSheaf G SG K SK (recovered G SG H SH K SK P Q)).left.act c ⟨pointSection k V v⟩ qz)
  rw [hv] at hc
  have hn := Recovery.counit_left G SG (sheafTensor G SG H SH K SK P Q) c ⟨pointSection k V v⟩ qz
  erw [quotientFiber_counit G SG H SH K SK P Q z] at hn
  erw [hn] at hc
  apply (pointSection m (Total G SG H SH K SK P Q)).injective
  apply (SmoothOpenSite.realSections.mapIso (totalIso G SG H SH K SK P Q)).toEquiv.injective
  change (totalIso G SG H SH K SK P Q).hom.hom.app realStage _ = _
  erw [hc, quotientMap_total_point]
  let z' := leftActionPair G SG H SH K SK P Q e f a he ha
  have hb : P.right.projection z'.val.1 = G.target a := P.left.projection ⟨(e,a),ha⟩
  have ho : P.right.anchor z'.val.1 = o := P.left.anchor ⟨(e,a),ha⟩
  rw [pairSection_at G SG H SH K SK P Q z' (G.target a) o v hb ho rfl]
  have hp' : pointFiberAt G SG H SH P z'.val.1 (G.target a) o hb ho =
      (leftSheaf G SG H SH P).left.act c ⟨pointSection n O o⟩ p := by
    apply Subtype.ext
    exact hp.symm
  rw [hp']
  exact (SheafGroupoid.Bundle.BalancedAction.balancedMap_left_equivariant
    (leftSheaf G SG H SH P).right (leftSheaf G SG H SH P).left
    (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
    c ⟨pointSection n O o⟩ p ⟨pointSection k V v⟩ q).symm

def quotientFiberAt (z : Raw G SG H SH K SK P Q) (b : B) (v : V)
    (hb : P.right.projection z.val.1 = b) (hv : Q.right.anchor z.val.2 = v) :=
  pointFiberAt G SG K SK (recovered G SG H SH K SK P Q) (quotientMap G SG H SH K SK P Q z) b v
    ((congrFun (quotientMap_projection G SG H SH K SK P Q) z).trans hb)
    ((quotientMap_anchor G SG H SH K SK P Q z).trans hv)

theorem quotientFiberAt_counit (z : Raw G SG H SH K SK P Q) (b : B) (o : O) (v : V)
    (hb : P.right.projection z.val.1 = b) (ho : P.right.anchor z.val.1 = o)
    (hv : Q.right.anchor z.val.2 = v) :
    (Recovery.counitFamily G SG (sheafTensor G SG H SH K SK P Q)).app _
      (quotientFiberAt G SG H SH K SK P Q z b v hb hv) =
    SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
      (leftSheaf G SG H SH P).right (rightSheaf H SH K SK Q).right (rightSheaf H SH K SK Q).left
      (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG) ⟨pointSection m B b⟩)
      ⟨pointSection n O o⟩ (pointFiberAt G SG H SH P z.val.1 b o hb ho)
      ⟨pointSection k V v⟩ (pointFiberAt H SH K SK Q z.val.2 o v (z.property.symm.trans ho) hv) := by
  subst b
  subst o
  subst v
  exact quotientFiber_counit G SG H SH K SK P Q z

end SquareKit.SmoothNativeBibundle.Tensor
