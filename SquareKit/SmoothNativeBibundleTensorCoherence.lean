import SquareKit.SmoothNativeBibundleTensorActions
import SquareKit.SheafGroupoidBibundleStackEquivalence

/-! Native composition constraints, compared with the actual balanced-product constraints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bibundle
open CategoryTheory
variable {G H : Operations SmoothOpenSite.topology} [G.Laws] [H.Laws]
  {P Q U V : Bibundle G H}
theorem fiber_eq_of_comparison (f : Map P Q) (u : Map P U) (v : Map Q V) (a : Map U V)
    (h : Map.comp f v = Map.comp u a) (x : G.objects.obj.Elements) (k : H.Section x.obj)
    (z : Bundle.Fiber H G.objects P.right.family x k) (w : Bundle.Fiber H G.objects Q.right.family x k)
    (z' : Bundle.Fiber H G.objects U.right.family x k) (w' : Bundle.Fiber H G.objects V.right.family x k)
    (hu : u.hom.app (Bundle.point H G.objects x k) z = z')
    (ha : a.hom.app (Bundle.point H G.objects x k) z' = w')
    (hv : v.hom.app (Bundle.point H G.objects x k) w = w') :
    f.hom.app (Bundle.point H G.objects x k) z = w := by
  apply v.toMap.injective x k
  have he := congrArg (fun t : Map P V => t.hom.app (Bundle.point H G.objects x k) z) h
  change v.hom.app _ (f.hom.app _ z) = a.hom.app _ (u.hom.app _ z) at he
  exact he.trans ((congrArg (a.hom.app _) hu).trans (ha.trans hv.symm))
end SquareKit.SheafGroupoid.Bibundle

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

abbrev identity := Recovery.bibundle G SG
  (SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG))

def identityComparison : Realization.toBibundle G SG (identity G SG) ≅
    SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG) :=
  Recovery.counitIso G SG _

def comparison : Realization.toBibundle G SG (bibundle G SG H SH K SK P Q) ≅
    sheafTensor G SG H SH K SK P Q := Recovery.counitIso G SG _

def rightUnitor : Map (bibundle G SG H SH H SH P (identity H SH)) P :=
  Map.Realization.fromSheafMap G SG
    ((comparison G SG H SH H SH P (identity H SH)).hom ≫
      SheafGroupoid.Bibundle.map (𝟙 (Realization.toBibundle G SG P)) (identityComparison H SH).hom ≫
      (SheafGroupoid.Bibundle.rightUnitor (Realization.toBibundle G SG P)).hom)

def leftUnitor : Map (bibundle G SG G SG H SH (identity G SG) P) P :=
  Map.Realization.fromSheafMap G SG
    ((comparison G SG G SG H SH (identity G SG) P).hom ≫
      SheafGroupoid.Bibundle.map (identityComparison G SG).hom (𝟙 (Realization.toBibundle G SG P)) ≫
      (SheafGroupoid.Bibundle.leftUnitor (Realization.toBibundle G SG P)).hom)

theorem rightUnitor_realization : Map.Realization.toSheafMap G SG (rightUnitor G SG H SH P) =
    (comparison G SG H SH H SH P (identity H SH)).hom ≫
      SheafGroupoid.Bibundle.map (𝟙 (Realization.toBibundle G SG P)) (identityComparison H SH).hom ≫
      (SheafGroupoid.Bibundle.rightUnitor (Realization.toBibundle G SG P)).hom :=
  Map.Realization.toSheafMap_fromSheafMap G SG _

theorem leftUnitor_realization : Map.Realization.toSheafMap G SG (leftUnitor G SG H SH P) =
    (comparison G SG G SG H SH (identity G SG) P).hom ≫
      SheafGroupoid.Bibundle.map (identityComparison G SG).hom (𝟙 (Realization.toBibundle G SG P)) ≫
      (SheafGroupoid.Bibundle.leftUnitor (Realization.toBibundle G SG P)).hom :=
  Map.Realization.toSheafMap_fromSheafMap G SG _

@[simp] theorem rightUnitor_inverse : (rightUnitor G SG H SH P).comp (rightUnitor G SG H SH P).inverse =
    Map.ident (bibundle G SG H SH H SH P (identity H SH)) := Map.comp_inverse _
@[simp] theorem rightUnitor_inverse_comp : (rightUnitor G SG H SH P).inverse.comp (rightUnitor G SG H SH P) =
    Map.ident P := Map.inverse_comp _
@[simp] theorem leftUnitor_inverse : (leftUnitor G SG H SH P).comp (leftUnitor G SG H SH P).inverse =
    Map.ident (bibundle G SG G SG H SH (identity G SG) P) := Map.comp_inverse _
@[simp] theorem leftUnitor_inverse_comp : (leftUnitor G SG H SH P).inverse.comp (leftUnitor G SG H SH P) =
    Map.ident P := Map.inverse_comp _

variable {l : ℕ} {D J T : Type}
  [TopologicalSpace D] [ChartedSpace (Space l) D] [IsManifold (modelWithCorners l) ∞ D]
  [TopologicalSpace J] [ChartedSpace (Space l) J] [IsManifold (modelWithCorners l) ∞ J]
  [TopologicalSpace T] [ChartedSpace (Space k) T] [IsManifold (modelWithCorners k) ∞ T]
  (L : Operations D J) [L.Laws] (SL : L.Geometry (n := l))
  (R : Bibundle (E := T) K SK L SL)

abbrev leftAssociated := bibundle G SG K SK L SL (bibundle G SG H SH K SK P Q) R
abbrev rightAssociated := bibundle G SG H SH L SL P (bibundle H SH K SK L SL Q R)

def leftComparison : Realization.toBibundle G SG (leftAssociated G SG H SH K SK P Q L SL R) ≅
    SheafGroupoid.Bibundle.tensor (sheafTensor G SG H SH K SK P Q) (Realization.toBibundle K SK R) :=
  comparison G SG K SK L SL (bibundle G SG H SH K SK P Q) R ≪≫
    SheafGroupoid.Bibundle.tensorIso (comparison G SG H SH K SK P Q) (Iso.refl _)

def rightComparison : Realization.toBibundle G SG (rightAssociated G SG H SH K SK P Q L SL R) ≅
    SheafGroupoid.Bibundle.tensor (Realization.toBibundle G SG P) (sheafTensor H SH K SK L SL Q R) :=
  comparison G SG H SH L SL P (bibundle H SH K SK L SL Q R) ≪≫
    SheafGroupoid.Bibundle.tensorIso (Iso.refl _) (comparison H SH K SK L SL Q R)

def associator : Map (leftAssociated G SG H SH K SK P Q L SL R) (rightAssociated G SG H SH K SK P Q L SL R) :=
  Map.Realization.fromSheafMap G SG
    ((leftComparison G SG H SH K SK P Q L SL R).hom ≫
      (SheafGroupoid.Bibundle.associator (Realization.toBibundle G SG P)
        (Realization.toBibundle H SH Q) (Realization.toBibundle K SK R)).hom ≫
      (rightComparison G SG H SH K SK P Q L SL R).inv)

theorem associator_realization : Map.Realization.toSheafMap G SG (associator G SG H SH K SK P Q L SL R) =
    (leftComparison G SG H SH K SK P Q L SL R).hom ≫
      (SheafGroupoid.Bibundle.associator (Realization.toBibundle G SG P)
        (Realization.toBibundle H SH Q) (Realization.toBibundle K SK R)).hom ≫
      (rightComparison G SG H SH K SK P Q L SL R).inv :=
  Map.Realization.toSheafMap_fromSheafMap G SG _

@[simp] theorem associator_inverse :
    (associator G SG H SH K SK P Q L SL R).comp (associator G SG H SH K SK P Q L SL R).inverse =
      Map.ident (leftAssociated G SG H SH K SK P Q L SL R) := Map.comp_inverse _
@[simp] theorem associator_inverse_comp :
    (associator G SG H SH K SK P Q L SL R).inverse.comp (associator G SG H SH K SK P Q L SL R) =
      Map.ident (rightAssociated G SG H SH K SK P Q L SL R) := Map.inverse_comp _

def leftTripleRaw (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    Raw G SG K SK L SL (bibundle G SG H SH K SK P Q) R :=
  ⟨(quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩,r),
    (quotientMap_anchor G SG H SH K SK P Q ⟨(e,f),he⟩).trans hf⟩

def rightTripleRaw (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    Raw G SG H SH L SL P (bibundle H SH K SK L SL Q R) :=
  ⟨(e,quotientMap H SH K SK L SL Q R ⟨(f,r),hf⟩),
    he.trans (congrFun (quotientMap_projection H SH K SK L SL Q R) ⟨(f,r),hf⟩).symm⟩

def leftTripleFiber (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :=
  quotientFiberAt G SG K SK L SL (bibundle G SG H SH K SK P Q) R
    (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf) (P.right.projection e) (R.right.anchor r)
    (congrFun (quotientMap_projection G SG H SH K SK P Q) ⟨(e,f),he⟩) rfl

def leftSheafTriple (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :=
  SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (sheafTensor G SG H SH K SK P Q).right (Realization.toBibundle K SK R).right (Realization.toBibundle K SK R).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection e)⟩)
    ⟨pointSection k V (Q.right.anchor f)⟩ (tensorFiber G SG H SH K SK P Q ⟨(e,f),he⟩)
    ⟨pointSection l D (R.right.anchor r)⟩ (pointFiberAt K SK L SL R r _ _ hf.symm rfl)

theorem leftComparison_triple (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (leftComparison G SG H SH K SK P Q L SL R).hom.hom.app _
      (leftTripleFiber G SG H SH K SK P Q L SL R e f r he hf) =
    leftSheafTriple G SG H SH K SK P Q L SL R e f r he hf := by
  change (SheafGroupoid.Bibundle.mapFamily (comparison G SG H SH K SK P Q).hom
    (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle K SK R))).app _
    ((Recovery.counitFamily G SG (sheafTensor G SG K SK L SL (bibundle G SG H SH K SK P Q) R)).app _ (leftTripleFiber G SG H SH K SK P Q L SL R e f r he hf)) = _
  erw [quotientFiberAt_counit G SG K SK L SL (bibundle G SG H SH K SK P Q) R
    (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf) (P.right.projection e) (Q.right.anchor f)
    (R.right.anchor r) (congrFun (quotientMap_projection G SG H SH K SK P Q) ⟨(e,f),he⟩)
    (quotientMap_anchor G SG H SH K SK P Q ⟨(e,f),he⟩) rfl]
  rw [SheafGroupoid.Bibundle.mapFamily_tensorPoint]
  change SheafGroupoid.Bundle.BalancedFactorization.tensorPoint _ _ _ _ _
    ((Recovery.counitFamily G SG (sheafTensor G SG H SH K SK P Q)).app _
      (quotientFiberAt G SG H SH K SK P Q ⟨(e,f),he⟩ _ _ rfl rfl)) _ _ = _
  erw [quotientFiberAt_counit G SG H SH K SK P Q ⟨(e,f),he⟩
    (P.right.projection e) (P.right.anchor e) (Q.right.anchor f) rfl rfl rfl]
  rfl

def rightTripleFiber (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :=
  quotientFiberAt G SG H SH L SL P (bibundle H SH K SK L SL Q R)
    (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf) (P.right.projection e) (R.right.anchor r)
    rfl (quotientMap_anchor H SH K SK L SL Q R ⟨(f,r),hf⟩)

def rightSheafTriple (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :=
  SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (Realization.toBibundle G SG P).right (sheafTensor H SH K SK L SL Q R).right (sheafTensor H SH K SK L SL Q R).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection e)⟩)
    ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl)
    ⟨pointSection l D (R.right.anchor r)⟩
    (SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
      (Realization.toBibundle H SH Q).right (Realization.toBibundle K SK R).right (Realization.toBibundle K SK R).left
      (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations H SH)
        ⟨pointSection n O (P.right.anchor e)⟩)
      ⟨pointSection k V (Q.right.anchor f)⟩ (pointFiberAt H SH K SK Q f _ _ he.symm rfl)
      ⟨pointSection l D (R.right.anchor r)⟩ (pointFiberAt K SK L SL R r _ _ hf.symm rfl))

theorem rightComparison_triple (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (rightComparison G SG H SH K SK P Q L SL R).hom.hom.app _
      (rightTripleFiber G SG H SH K SK P Q L SL R e f r he hf) =
    rightSheafTriple G SG H SH K SK P Q L SL R e f r he hf := by
  change (SheafGroupoid.Bibundle.mapFamily (SheafGroupoid.Bibundle.Map.ident (Realization.toBibundle G SG P))
    (comparison H SH K SK L SL Q R).hom).app _
    ((Recovery.counitFamily G SG (sheafTensor G SG H SH L SL P (bibundle H SH K SK L SL Q R))).app _
      (rightTripleFiber G SG H SH K SK P Q L SL R e f r he hf)) = _
  erw [quotientFiberAt_counit G SG H SH L SL P (bibundle H SH K SK L SL Q R)
    (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf) (P.right.projection e) (P.right.anchor e)
    (R.right.anchor r) rfl rfl (quotientMap_anchor H SH K SK L SL Q R ⟨(f,r),hf⟩)]
  rw [SheafGroupoid.Bibundle.mapFamily_tensorPoint]
  change SheafGroupoid.Bundle.BalancedFactorization.tensorPoint
    (Realization.toBibundle G SG P).right (sheafTensor H SH K SK L SL Q R).right
    (sheafTensor H SH K SK L SL Q R).left
    (SheafGroupoid.Bundle.atSection (H := SmoothNativeGroupoid.Realization.operations G SG)
      ⟨pointSection m B (P.right.projection e)⟩)
    ⟨pointSection n O (P.right.anchor e)⟩ (pointFiberAt G SG H SH P e _ _ rfl rfl)
    ⟨pointSection l D (R.right.anchor r)⟩
    ((Recovery.counitFamily H SH (sheafTensor H SH K SK L SL Q R)).app _
      (quotientFiberAt H SH K SK L SL Q R ⟨(f,r),hf⟩ _ _ he.symm rfl)) = _
  erw [quotientFiberAt_counit H SH K SK L SL Q R ⟨(f,r),hf⟩
    (P.right.anchor e) (Q.right.anchor f) (R.right.anchor r) he.symm rfl rfl]
  rfl

theorem associator_sheafTriple (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (SheafGroupoid.Bibundle.associator (Realization.toBibundle G SG P)
      (Realization.toBibundle H SH Q) (Realization.toBibundle K SK R)).hom.hom.app _
      (leftSheafTriple G SG H SH K SK P Q L SL R e f r he hf) =
    rightSheafTriple G SG H SH K SK P Q L SL R e f r he hf :=
  SheafGroupoid.Bibundle.associator_tensorPoint _ _ _ _ _ _ _ _ _ _

theorem associator_comparison : Map.Realization.toSheafMap G SG (associator G SG H SH K SK P Q L SL R) ≫
    (rightComparison G SG H SH K SK P Q L SL R).hom =
  (leftComparison G SG H SH K SK P Q L SL R).hom ≫
    (SheafGroupoid.Bibundle.associator (Realization.toBibundle G SG P)
      (Realization.toBibundle H SH Q) (Realization.toBibundle K SK R)).hom := by
  rw [associator_realization]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem associator_tripleFiber (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (Map.Realization.toSheafMap G SG (associator G SG H SH K SK P Q L SL R)).hom.app _
      (leftTripleFiber G SG H SH K SK P Q L SL R e f r he hf) =
    rightTripleFiber G SG H SH K SK P Q L SL R e f r he hf :=
  SheafGroupoid.Bibundle.fiber_eq_of_comparison
    (Map.Realization.toSheafMap G SG (associator G SG H SH K SK P Q L SL R))
    (leftComparison G SG H SH K SK P Q L SL R).hom
    (rightComparison G SG H SH K SK P Q L SL R).hom
    (SheafGroupoid.Bibundle.associator (Realization.toBibundle G SG P)
      (Realization.toBibundle H SH Q) (Realization.toBibundle K SK R)).hom
    (associator_comparison G SG H SH K SK P Q L SL R) _ _ _ _ _ _
    (leftComparison_triple G SG H SH K SK P Q L SL R e f r he hf)
    (associator_sheafTriple G SG H SH K SK P Q L SL R e f r he hf)
    (rightComparison_triple G SG H SH K SK P Q L SL R e f r he hf)

theorem associator_quotientMap (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (associator G SG H SH K SK P Q L SL R).toFun
      (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
        (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf)) =
    quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R)
      (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf) := by
  apply (pointSection m (Total G SG H SH L SL P (bibundle H SH K SK L SL Q R))).injective
  have h := congrArg Subtype.val (associator_tripleFiber G SG H SH K SK P Q L SL R e f r he hf)
  have hm := map_pointFiber G SG L SL (leftAssociated G SG H SH K SK P Q L SL R)
    (associator G SG H SH K SK P Q L SL R)
    (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf))
    (P.right.projection e) (R.right.anchor r)
    ((congrFun (quotientMap_projection G SG K SK L SL (bibundle G SG H SH K SK P Q) R)
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf)).trans
      (congrFun (quotientMap_projection G SG H SH K SK P Q) ⟨(e,f),he⟩))
    (quotientMap_anchor G SG K SK L SL (bibundle G SG H SH K SK P Q) R
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf))
  exact hm.symm.trans h

theorem associator_pair (e : E) (f : F) (r : T)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r) :
    (associator G SG H SH K SK P Q L SL R).toFun
      (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
        ⟨(quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩,r),
          (quotientMap_anchor G SG H SH K SK P Q ⟨(e,f),he⟩).trans hf⟩) =
    quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R)
      ⟨(e,quotientMap H SH K SK L SL Q R ⟨(f,r),hf⟩),
        he.trans (congrFun (quotientMap_projection H SH K SK L SL Q R) ⟨(f,r),hf⟩).symm⟩ :=
  associator_quotientMap G SG H SH K SK P Q L SL R e f r he hf

variable {d : ℕ} {Y Z U : Type}
  [TopologicalSpace Y] [ChartedSpace (Space d) Y] [IsManifold (modelWithCorners d) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace (Space d) Z] [IsManifold (modelWithCorners d) ∞ Z]
  [TopologicalSpace U] [ChartedSpace (Space l) U] [IsManifold (modelWithCorners l) ∞ U]
  (M : Operations Y Z) [M.Laws] (SM : M.Geometry (n := d))
  (S : Bibundle (E := U) L SL M SM)

abbrev fourSource := bibundle G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
abbrev fourTarget := bibundle G SG H SH M SM P (rightAssociated H SH K SK L SL Q R M SM S)

def pentagonShort : Map (fourSource G SG H SH K SK P Q L SL R M SM S)
    (fourTarget G SG H SH K SK P Q L SL R M SM S) :=
    (associator G SG K SK L SL (bibundle G SG H SH K SK P Q) R M SM S).comp
      (associator G SG H SH K SK P Q M SM (bibundle K SK L SL M SM R S))

def pentagonLong : Map (fourSource G SG H SH K SK P Q L SL R M SM S)
    (fourTarget G SG H SH K SK P Q L SL R M SM S) :=
    (map G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
      (associator G SG H SH K SK P Q L SL R) (Map.ident S)).comp
      ((associator G SG H SH L SL P (bibundle H SH K SK L SL Q R) M SM S).comp
        (map G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S)
          (Map.ident P) (associator H SH K SK L SL Q R M SM S)))

def fourPoint (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :=
  quotientMap G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
    ⟨(quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf),s),
      (quotientMap_anchor G SG K SK L SL (bibundle G SG H SH K SK P Q) R
        (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf)).trans hg⟩

theorem fourPoint_surjective (z : Total G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S) :
    ∃ e f r s he hf hg, fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg = z := by
  obtain ⟨w,hw⟩ := quotientMap_surjective G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S z
  obtain ⟨v,hv⟩ := quotientMap_surjective G SG K SK L SL (bibundle G SG H SH K SK P Q) R w.val.1
  obtain ⟨u,hu⟩ := quotientMap_surjective G SG H SH K SK P Q v.val.1
  have hf : Q.right.anchor u.val.2 = R.right.projection v.val.2 :=
    (quotientMap_anchor G SG H SH K SK P Q u).symm.trans
      ((congrArg (bibundle G SG H SH K SK P Q).right.anchor hu).trans v.property)
  have hg : R.right.anchor v.val.2 = S.right.projection w.val.2 :=
    (quotientMap_anchor G SG K SK L SL (bibundle G SG H SH K SK P Q) R v).symm.trans
      ((congrArg (leftAssociated G SG H SH K SK P Q L SL R).right.anchor hv).trans w.property)
  refine ⟨u.val.1,u.val.2,v.val.2,w.val.2,u.property,hf,hg,?_⟩
  have hi : leftTripleRaw G SG H SH K SK P Q L SL R u.val.1 u.val.2 v.val.2 u.property hf = v := by
    apply Subtype.ext
    exact Prod.ext hu rfl
  apply Eq.trans _ hw
  apply congrArg (quotientMap G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S)
  apply Subtype.ext
  exact Prod.ext ((congrArg (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R) hi).trans hv) rfl

def FourRaw := {z : E × F × T × U //
  P.right.anchor z.1 = Q.right.projection z.2.1 ∧
  Q.right.anchor z.2.1 = R.right.projection z.2.2.1 ∧
  R.right.anchor z.2.2.1 = S.right.projection z.2.2.2}

def fourRawPoint (z : FourRaw G SG H SH K SK P Q L SL R M SM S) :=
  fourPoint G SG H SH K SK P Q L SL R M SM S z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2
    z.property.1 z.property.2.1 z.property.2.2

theorem fourRawPoint_surjective : Function.Surjective (fourRawPoint G SG H SH K SK P Q L SL R M SM S) := by
  intro z
  obtain ⟨e,f,r,s,he,hf,hg,hz⟩ := fourPoint_surjective G SG H SH K SK P Q L SL R M SM S z
  exact ⟨⟨(e,f,r,s),he,hf,hg⟩,hz⟩

variable {E' : Type} [TopologicalSpace E'] [ChartedSpace (Space m) E']
  [IsManifold (modelWithCorners m) ∞ E'] {P' : Bibundle (E := E') G SG M SM}
theorem fourMap_ext (a b : Map (fourSource G SG H SH K SK P Q L SL R M SM S) P')
    (h : ∀ e f r s he hf hg,
      a.toFun (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
      b.toFun (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)) : a = b := by
  apply map_ext_surjective G SG M SM (fourSource G SG H SH K SK P Q L SL R M SM S)
    (fourRawPoint G SG H SH K SK P Q L SL R M SM S)
    (fourRawPoint_surjective G SG H SH K SK P Q L SL R M SM S) a b
  intro z
  exact h z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2 z.property.1 z.property.2.1 z.property.2.2

def fourResult (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :=
  quotientMap G SG H SH M SM P (rightAssociated H SH K SK L SL Q R M SM S)
    ⟨(e,quotientMap H SH K SK M SM Q (bibundle K SK L SL M SM R S)
      (rightTripleRaw H SH K SK L SL Q R M SM S f r s hf hg)),
      he.trans (congrFun (quotientMap_projection H SH K SK M SM Q (bibundle K SK L SL M SM R S))
        (rightTripleRaw H SH K SK L SL Q R M SM S f r s hf hg)).symm⟩

theorem pentagonShort_point (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (pentagonShort G SG H SH K SK P Q L SL R M SM S).toFun
      (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    fourResult G SG H SH K SK P Q L SL R M SM S e f r s he hf hg := by
  let u := quotientMap G SG H SH K SK P Q ⟨(e,f),he⟩
  let w := quotientMap K SK L SL M SM R S ⟨(r,s),hg⟩
  have hr : (bibundle G SG H SH K SK P Q).right.anchor u = R.right.projection r :=
    (quotientMap_anchor G SG H SH K SK P Q ⟨(e,f),he⟩).trans hf
  have hw : Q.right.anchor f = (bibundle K SK L SL M SM R S).right.projection w :=
    hf.trans (congrFun (quotientMap_projection K SK L SL M SM R S) ⟨(r,s),hg⟩).symm
  exact (congrArg (associator G SG H SH K SK P Q M SM (bibundle K SK L SL M SM R S)).toFun
    (associator_quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R M SM S u r s hr hg)).trans
    (associator_quotientMap G SG H SH K SK P Q M SM (bibundle K SK L SL M SM R S) e f w he hw)

end SquareKit.SmoothNativeBibundle.Tensor
