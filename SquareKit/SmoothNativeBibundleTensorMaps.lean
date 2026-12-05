import SquareKit.SmoothNativeBibundleTensorQuotient

/-! All smooth biequivariant tensor maps, with the comparison on actual balanced quotients. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bibundle
open CategoryTheory
variable {G H : Operations SmoothOpenSite.topology} [G.Laws] [H.Laws]
  {P Q R : Bibundle G H}
theorem totalMap_comp (f : Map P Q) (g : Map Q R) :
    (Map.comp f g).toMap.totalMap = f.toMap.totalMap ≫ g.toMap.totalMap := rfl
end SquareKit.SheafGroupoid.Bibundle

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

theorem counitFamily_total_display (R : SheafGroupoid.Bibundle
    (SmoothNativeGroupoid.Realization.operations G SG) (SmoothNativeGroupoid.Realization.operations H SH)) :
    SplitSheaf.totalMap (counitFamily G SG R) =
      (Tensor.leftIso G SG H SH (bibundle G SG R)).hom ≫ (totalIso G SG R).hom :=
  SmoothNativePrincipalBundle.Recovery.counitFamily_total H SH R.right

theorem counit_total (R : SheafGroupoid.Bibundle
    (SmoothNativeGroupoid.Realization.operations G SG) (SmoothNativeGroupoid.Realization.operations H SH)) :
    (counitIso G SG R).hom.toMap.totalMap =
      (Tensor.leftIso G SG H SH (bibundle G SG R)).hom ≫ (totalIso G SG R).hom :=
  counitFamily_total_display G SG R

theorem recoverMap_total_family (t : SheafGroupoid.Bibundle.Map P Q) :
    (Map.Realization.toSheafMap G SG (recoverMap G SG t)).toMap.totalMap ≫
      ((Tensor.leftIso G SG H SH (bibundle G SG Q)).hom ≫ (totalIso G SG Q).hom) =
    ((Tensor.leftIso G SG H SH (bibundle G SG P)).hom ≫ (totalIso G SG P).hom) ≫ t.toMap.totalMap := by
  have hc := congrArg (fun k : SheafGroupoid.Bibundle.Map (realized G SG P) Q => k.toMap.totalMap)
    (counit_natural G SG t)
  erw [SheafGroupoid.Bibundle.totalMap_comp
      (Map.Realization.toSheafMap G SG (recoverMap G SG t)) (counitIso G SG Q).hom,
    SheafGroupoid.Bibundle.totalMap_comp (counitIso G SG P).hom t,
    counit_total G SG Q,counit_total G SG P] at hc
  exact hc

theorem recoverMap_total (t : SheafGroupoid.Bibundle.Map P Q) :
    ManifoldRealization.map (recoverMap G SG t).toFun (recoverMap G SG t).smooth ≫ (totalIso G SG Q).hom =
      (totalIso G SG P).hom ≫ t.toMap.totalMap := by
  have hm := SmoothNativePrincipalBundle.Map.Realization.toSheafMap_total (recoverMap G SG t).toMap
  apply (cancel_epi (Tensor.leftIso G SG H SH (bibundle G SG P)).hom).mp
  change (Tensor.leftIso G SG H SH (bibundle G SG P)).hom ≫
      (ManifoldRealization.map (recoverMap G SG t).toFun (recoverMap G SG t).smooth ≫ (totalIso G SG Q).hom) = _
  rw [← Category.assoc, ← hm, Category.assoc]
  exact recoverMap_total_family G SG t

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

variable {E' F' E'' F'' : Type}
  [TopologicalSpace E'] [ChartedSpace (Space m) E'] [IsManifold (modelWithCorners m) ∞ E']
  [TopologicalSpace F'] [ChartedSpace (Space n) F'] [IsManifold (modelWithCorners n) ∞ F']
  [TopologicalSpace E''] [ChartedSpace (Space m) E''] [IsManifold (modelWithCorners m) ∞ E'']
  [TopologicalSpace F''] [ChartedSpace (Space n) F''] [IsManifold (modelWithCorners n) ∞ F'']
  {P' : Bibundle (E := E') G SG H SH} {Q' : Bibundle (E := F') H SH K SK}
  {P'' : Bibundle (E := E'') G SG H SH} {Q'' : Bibundle (E := F'') H SH K SK}

/-- The canonical tensor carrier is the recovered native manifold; quotientDiffeomorph supplies
its proved comparison with the actual balanced quotient topology and atlas. -/
abbrev bibundle := recovered G SG H SH K SK P Q

def map (f : Map P P') (g : Map Q Q') :
    Map (bibundle G SG H SH K SK P Q) (bibundle G SG H SH K SK P' Q') :=
  Recovery.recoverMap G SG (SheafGroupoid.Bibundle.map
    (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g))

@[simp] theorem map_ident : map G SG H SH K SK P Q (Map.ident P) (Map.ident Q) =
    Map.ident (bibundle G SG H SH K SK P Q) := by
  unfold map
  rw [Map.Realization.toSheafMap_ident,Map.Realization.toSheafMap_ident,
    SheafGroupoid.Bibundle.map_id]
  exact Recovery.recoverMap_ident G SG (P := sheafTensor G SG H SH K SK P Q)

theorem map_comp (f : Map P P') (f' : Map P' P'') (g : Map Q Q') (g' : Map Q' Q'') :
    map G SG H SH K SK P Q (f.comp f') (g.comp g') =
      (map G SG H SH K SK P Q f g).comp (map G SG H SH K SK P' Q' f' g') := by
  unfold map
  rw [Map.Realization.toSheafMap_comp,Map.Realization.toSheafMap_comp]
  change Recovery.recoverMap G SG
    (SheafGroupoid.Bibundle.map
      ((Map.Realization.toSheafMap G SG f).comp (Map.Realization.toSheafMap G SG f'))
      ((Map.Realization.toSheafMap H SH g).comp (Map.Realization.toSheafMap H SH g'))) = _
  rw [SheafGroupoid.Bibundle.map_comp]
  exact Recovery.recoverMap_comp G SG _ _

/-- The structured counit intertwines tensoring all native maps with the sheaf tensor map. -/
theorem map_comparison (f : Map P P') (g : Map Q Q') :
    Map.Realization.toSheafMap G SG (map G SG H SH K SK P Q f g) ≫
      (Recovery.counitIso G SG (sheafTensor G SG H SH K SK P' Q')).hom =
    (Recovery.counitIso G SG (sheafTensor G SG H SH K SK P Q)).hom ≫
      SheafGroupoid.Bibundle.map (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g) :=
  Recovery.counit_natural G SG _

/-- On total sheaves, the recovered tensor map is conjugate by the geometric comparison. -/
theorem map_total (f : Map P P') (g : Map Q Q') :
    ManifoldRealization.map (map G SG H SH K SK P Q f g).toFun (map G SG H SH K SK P Q f g).smooth ≫
      (totalIso G SG H SH K SK P' Q').hom =
    (totalIso G SG H SH K SK P Q).hom ≫
      (SheafGroupoid.Bibundle.map (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g)).toMap.totalMap :=
  Recovery.recoverMap_total G SG _

def rawMap (f : Map P P') (g : Map Q Q') (z : Raw G SG H SH K SK P Q) : Raw G SG H SH K SK P' Q' :=
  ⟨(f.toFun z.val.1,g.toFun z.val.2),(f.anchor z.val.1).trans (z.property.trans (g.projection z.val.2).symm)⟩

theorem rawMap_smooth (f : Map P P') (g : Map Q Q') :
    ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (rawMap G SG H SH K SK P Q f g) :=
  modelLift_smooth P'.right.anchor_smooth Q'.right.projection_etale _ _ _
    (f.smooth.comp (sheets P.right.anchor_smooth Q.right.projection_etale).smooth_proj)
    (g.smooth.comp (model_second_smooth P.right.anchor_smooth Q.right.projection_etale)).continuous

@[reassoc (attr := simp)] theorem rawMap_first (f : Map P P') (g : Map Q Q') :
    ManifoldRealization.map (rawMap G SG H SH K SK P Q f g) (rawMap_smooth G SG H SH K SK P Q f g) ≫
      first G SG H SH K SK P' Q' = first G SG H SH K SK P Q ≫ ManifoldRealization.map f.toFun f.smooth := by
  rw [first,first,← ManifoldRealization.map_comp,← ManifoldRealization.map_comp]
  rfl

@[reassoc (attr := simp)] theorem rawMap_second (f : Map P P') (g : Map Q Q') :
    ManifoldRealization.map (rawMap G SG H SH K SK P Q f g) (rawMap_smooth G SG H SH K SK P Q f g) ≫
      second G SG H SH K SK P' Q' = second G SG H SH K SK P Q ≫ ManifoldRealization.map g.toFun g.smooth := by
  rw [second,second,← ManifoldRealization.map_comp,← ManifoldRealization.map_comp]
  rfl

theorem realizedMap_total (f : Map P P') :
    (Map.Realization.toSheafMap G SG f).toMap.totalMap ≫ (leftIso G SG H SH P').hom =
      (leftIso G SG H SH P).hom ≫ ManifoldRealization.map f.toFun f.smooth :=
  SmoothNativePrincipalBundle.Map.Realization.toSheafMap_total f.toMap

@[reassoc (attr := simp)] theorem rawBoth_first (f : Map P P') (g : Map Q Q') :
    SheafGroupoid.Bibundle.rawBoth (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g) ≫
      ordinaryFirst G SG H SH K SK P' Q' = ordinaryFirst G SG H SH K SK P Q ≫ ManifoldRealization.map f.toFun f.smooth := by
  unfold SheafGroupoid.Bibundle.rawBoth
  simp only [ordinaryFirst, IsPullback.lift_snd_assoc, Category.assoc]
  rw [realizedMap_total G SG H SH P f]

@[reassoc (attr := simp)] theorem rawBoth_second (f : Map P P') (g : Map Q Q') :
    SheafGroupoid.Bibundle.rawBoth (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g) ≫
      ordinarySecond G SG H SH K SK P' Q' = ordinarySecond G SG H SH K SK P Q ≫ ManifoldRealization.map g.toFun g.smooth := by
  unfold SheafGroupoid.Bibundle.rawBoth
  simp only [ordinarySecond, IsPullback.lift_fst_assoc, Category.assoc]
  rw [realizedMap_total H SH K SK Q g]

/-- The actual pair map realizes the sheaf map of balanced-product representatives. -/
theorem rawMap_comparison (f : Map P P') (g : Map Q Q') :
    ManifoldRealization.map (rawMap G SG H SH K SK P Q f g) (rawMap_smooth G SG H SH K SK P Q f g) ≫
      (rawIso G SG H SH K SK P' Q').hom =
    (rawIso G SG H SH K SK P Q).hom ≫
      SheafGroupoid.Bibundle.rawBoth (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g) := by
  apply (ordinarySquare G SG H SH K SK P' Q').hom_ext
  · simp only [Category.assoc,rawIso_first,rawBoth_first,rawMap_first,rawIso_first_assoc]
  · simp only [Category.assoc,rawIso_second,rawBoth_second,rawMap_second,rawIso_second_assoc]

theorem rawMap_quotientHom (f : Map P P') (g : Map Q Q') :
    ManifoldRealization.map (rawMap G SG H SH K SK P Q f g) (rawMap_smooth G SG H SH K SK P Q f g) ≫
      quotientHom G SG H SH K SK P' Q' =
    quotientHom G SG H SH K SK P Q ≫
      ManifoldRealization.map (map G SG H SH K SK P Q f g).toFun (map G SG H SH K SK P Q f g).smooth := by
  apply (cancel_mono (totalIso G SG H SH K SK P' Q').hom).mp
  simp only [quotientHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, rawMap_comparison, Category.assoc, map_total]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simpa only [Category.assoc, SheafGroupoid.Bibundle.map, SheafGroupoid.Bundle.Map.totalMap,
    leftSheaf, rightSheaf, sheafTensor] using congrArg
    (fun t => (rawIso G SG H SH K SK P Q).hom ≫ t)
    (SheafGroupoid.Bibundle.mapFamily_fac
      (Map.Realization.toSheafMap G SG f) (Map.Realization.toSheafMap H SH g)).symm

theorem map_quotientMap (f : Map P P') (g : Map Q Q') (z : Raw G SG H SH K SK P Q) :
    (map G SG H SH K SK P Q f g).toFun (quotientMap G SG H SH K SK P Q z) =
      quotientMap G SG H SH K SK P' Q' (rawMap G SG H SH K SK P Q f g z) := by
  have h := rawMap_quotientHom G SG H SH K SK P Q f g
  rw [← quotientMap_realization, ← quotientMap_realization,
    ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp] at h
  exact (congrFun (ManifoldRealization.map_injective _ _ h) z).symm

theorem rawMap_balanced (f : Map P P') (g : Map Q Q')
    {x y : Raw G SG H SH K SK P Q} (h : Balanced G SG H SH K SK P Q x y) :
    Balanced G SG H SH K SK P' Q' (rawMap G SG H SH K SK P Q f g x)
      (rawMap G SG H SH K SK P Q f g y) := by
  apply (quotientMap_eq_balanced G SG H SH K SK P' Q' _ _).mp
  rw [← map_quotientMap, ← map_quotientMap,
    (quotientMap_eq_balanced G SG H SH K SK P Q x y).mpr h]

/-- The induced map on the actual balancing quotient. -/
def quotientMapOf (f : Map P P') (g : Map Q Q') :
    Quotient G SG H SH K SK P Q → Quotient G SG H SH K SK P' Q' :=
  _root_.Quotient.map (rawMap G SG H SH K SK P Q f g)
    (fun _ _ h => rawMap_balanced G SG H SH K SK P Q f g h)

@[simp] theorem quotientMapOf_mk (f : Map P P') (g : Map Q Q') (z : Raw G SG H SH K SK P Q) :
    quotientMapOf G SG H SH K SK P Q f g (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (rawMap G SG H SH K SK P Q f g z) := rfl

theorem quotientMapOf_comparison (f : Map P P') (g : Map Q Q') (z : Quotient G SG H SH K SK P Q) :
    quotientDiffeomorph G SG H SH K SK P' Q' (quotientMapOf G SG H SH K SK P Q f g z) =
      (map G SG H SH K SK P Q f g).toFun (quotientDiffeomorph G SG H SH K SK P Q z) := by
  induction z using _root_.Quotient.inductionOn with
  | h z => exact (map_quotientMap G SG H SH K SK P Q f g z).symm

theorem quotientMapOf_smooth (f : Map P P') (g : Map Q Q') :
    ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (quotientMapOf G SG H SH K SK P Q f g) := by
  have he : quotientMapOf G SG H SH K SK P Q f g =
      (quotientDiffeomorph G SG H SH K SK P' Q').symm ∘
        (map G SG H SH K SK P Q f g).toFun ∘ quotientDiffeomorph G SG H SH K SK P Q := by
    funext z
    apply (quotientDiffeomorph G SG H SH K SK P' Q').injective
    change (quotientDiffeomorph G SG H SH K SK P' Q').toEquiv _ =
      (quotientDiffeomorph G SG H SH K SK P' Q').toEquiv
        ((quotientDiffeomorph G SG H SH K SK P' Q').toEquiv.symm _)
    rw [Equiv.apply_symm_apply]
    exact quotientMapOf_comparison G SG H SH K SK P Q f g z
  rw [he]
  exact (quotientDiffeomorph G SG H SH K SK P' Q').symm.contMDiff.comp
    ((map G SG H SH K SK P Q f g).smooth.comp (quotientDiffeomorph G SG H SH K SK P Q).contMDiff)

@[simp] theorem quotientMapOf_ident :
    quotientMapOf G SG H SH K SK P Q (Map.ident P) (Map.ident Q) = id := by
  funext z
  induction z using _root_.Quotient.inductionOn with
  | h z => rfl

theorem quotientMapOf_comp (f : Map P P') (f' : Map P' P'') (g : Map Q Q') (g' : Map Q' Q'') :
    quotientMapOf G SG H SH K SK P Q (f.comp f') (g.comp g') =
      quotientMapOf G SG H SH K SK P' Q' f' g' ∘ quotientMapOf G SG H SH K SK P Q f g := by
  funext z
  induction z using _root_.Quotient.inductionOn with
  | h z => rfl

theorem map_pointFiber (f : Map P P') (e : E) (b : B) (o : O)
    (hb : P.right.projection e = b) (ho : P.right.anchor e = o) :
    ((Map.Realization.toSheafMap G SG f).hom.app _ (pointFiberAt G SG H SH P e b o hb ho)).val =
      pointSection m E' (f.toFun e) :=
  map_pointSection f.toFun f.smooth e

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C]
  [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ E'] in
theorem map_ext_apply (f g : Map P P') (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Map.ext (SmoothNativePrincipalBundle.Map.ext f.toMap g.toMap (funext h))

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C]
  [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ E'] in
theorem map_ext_surjective {X : Type} (q : X → E) (hq : Function.Surjective q)
    (f g : Map P P') (h : ∀ x, f.toFun (q x) = g.toFun (q x)) : f = g := by
  apply map_ext_apply G SG H SH P f g
  intro e
  obtain ⟨x,rfl⟩ := hq e
  exact h x

theorem map_pair_image (f : Map P P') (g : Map Q Q') (e : E) (a : F)
    (he : P.right.anchor e = Q.right.projection a) (e' : E') (a' : F')
    (he' : P'.right.anchor e' = Q'.right.projection a')
    (hf : f.toFun e = e') (hg : g.toFun a = a') :
    (map G SG H SH K SK P Q f g).toFun (quotientMap G SG H SH K SK P Q ⟨(e,a),he⟩) =
      quotientMap G SG H SH K SK P' Q' ⟨(e',a'),he'⟩ :=
  (map_quotientMap G SG H SH K SK P Q f g ⟨(e,a),he⟩).trans
    (congrArg (quotientMap G SG H SH K SK P' Q') (Subtype.ext (Prod.ext hf hg)))

variable {E''' : Type} [TopologicalSpace E'''] [ChartedSpace (Space m) E''']
  [IsManifold (modelWithCorners m) ∞ E'''] {P''' : Bibundle (E := E''') G SG H SH}
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C]
  [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ E']
  [IsManifold (modelWithCorners m) ∞ E''] in
theorem map_three_step (f : Map P P') (g : Map P' P'') (h : Map P'' P''')
    (a : E) (b : E') (c : E'') (d : E''')
    (hab : f.toFun a = b) (hbc : g.toFun b = c) (hcd : h.toFun c = d) :
    (f.comp (g.comp h)).toFun a = d :=
  (congrArg (fun x => h.toFun (g.toFun x)) hab).trans ((congrArg h.toFun hbc).trans hcd)

end SquareKit.SmoothNativeBibundle.Tensor
