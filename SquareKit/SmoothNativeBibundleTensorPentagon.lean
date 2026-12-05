import SquareKit.SmoothNativeBibundleTensorCoherence

/-! The pentagon for native balanced composition, computed on actual representatives. -/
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

variable {l : ℕ} {D J T : Type}
  [TopologicalSpace D] [ChartedSpace (Space l) D] [IsManifold (modelWithCorners l) ∞ D]
  [TopologicalSpace J] [ChartedSpace (Space l) J] [IsManifold (modelWithCorners l) ∞ J]
  [TopologicalSpace T] [ChartedSpace (Space k) T] [IsManifold (modelWithCorners k) ∞ T]
  (L : Operations D J) [L.Laws] (SL : L.Geometry (n := l))
  (R : Bibundle (E := T) K SK L SL)

variable {d : ℕ} {Y Z U : Type}
  [TopologicalSpace Y] [ChartedSpace (Space d) Y] [IsManifold (modelWithCorners d) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace (Space d) Z] [IsManifold (modelWithCorners d) ∞ Z]
  [TopologicalSpace U] [ChartedSpace (Space l) U] [IsManifold (modelWithCorners l) ∞ U]
  (M : Operations Y Z) [M.Laws] (SM : M.Geometry (n := d))
  (S : Bibundle (E := U) L SL M SM)

def longFirstRaw (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    Raw G SG L SL M SM (rightAssociated G SG H SH K SK P Q L SL R) S :=
  ⟨(quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R)
    (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf),s),
    (quotientMap_anchor G SG H SH L SL P (bibundle H SH K SK L SL Q R)
      (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf)).trans
      ((quotientMap_anchor H SH K SK L SL Q R ⟨(f,r),hf⟩).trans hg)⟩

def longFirstPoint (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :=
  quotientMap G SG L SL M SM (rightAssociated G SG H SH K SK P Q L SL R) S
    (longFirstRaw G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)

def longSecondRaw (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    Raw G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S) :=
  ⟨(e,quotientMap H SH L SL M SM (bibundle H SH K SK L SL Q R) S
    (leftTripleRaw H SH K SK L SL Q R M SM S f r s hf hg)),
    he.trans ((congrFun (quotientMap_projection H SH L SL M SM (bibundle H SH K SK L SL Q R) S)
      (leftTripleRaw H SH K SK L SL Q R M SM S f r s hf hg)).trans
        (congrFun (quotientMap_projection H SH K SK L SL Q R) ⟨(f,r),hf⟩)).symm⟩

def longSecondPoint (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :=
  quotientMap G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S)
    (longSecondRaw G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)

theorem pentagonLong_first (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (map G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
      (associator G SG H SH K SK P Q L SL R) (Map.ident S)).toFun
      (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    longFirstPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg :=
  map_pair_image G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
    (associator G SG H SH K SK P Q L SL R) (Map.ident S)
    (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf)) s
    ((quotientMap_anchor G SG K SK L SL (bibundle G SG H SH K SK P Q) R
      (leftTripleRaw G SG H SH K SK P Q L SL R e f r he hf)).trans hg)
    (quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R)
      (rightTripleRaw G SG H SH K SK P Q L SL R e f r he hf)) s
    (longFirstRaw G SG H SH K SK P Q L SL R M SM S e f r s he hf hg).property
    (associator_quotientMap G SG H SH K SK P Q L SL R e f r he hf) rfl

theorem pentagonLong_second (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (associator G SG H SH L SL P (bibundle H SH K SK L SL Q R) M SM S).toFun
      (longFirstPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    longSecondPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg :=
  associator_quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R) M SM S
    e (quotientMap H SH K SK L SL Q R ⟨(f,r),hf⟩) s
    (he.trans (congrFun (quotientMap_projection H SH K SK L SL Q R) ⟨(f,r),hf⟩).symm)
    ((quotientMap_anchor H SH K SK L SL Q R ⟨(f,r),hf⟩).trans hg)

theorem pentagonLong_third (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (map G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S)
      (Map.ident P) (associator H SH K SK L SL Q R M SM S)).toFun
      (longSecondPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    fourResult G SG H SH K SK P Q L SL R M SM S e f r s he hf hg :=
  map_pair_image G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S)
    (Map.ident P) (associator H SH K SK L SL Q R M SM S) e
    (quotientMap H SH L SL M SM (bibundle H SH K SK L SL Q R) S
      (leftTripleRaw H SH K SK L SL Q R M SM S f r s hf hg))
    (longSecondRaw G SG H SH K SK P Q L SL R M SM S e f r s he hf hg).property e
    (quotientMap H SH K SK M SM Q (bibundle K SK L SL M SM R S)
      (rightTripleRaw H SH K SK L SL Q R M SM S f r s hf hg))
    (he.trans (congrFun (quotientMap_projection H SH K SK M SM Q (bibundle K SK L SL M SM R S))
      (rightTripleRaw H SH K SK L SL Q R M SM S f r s hf hg)).symm) rfl
    (associator_quotientMap H SH K SK L SL Q R M SM S f r s hf hg)

theorem pentagonLong_point (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (pentagonLong G SG H SH K SK P Q L SL R M SM S).toFun
      (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    fourResult G SG H SH K SK P Q L SL R M SM S e f r s he hf hg :=
  map_three_step G SG M SM (fourSource G SG H SH K SK P Q L SL R M SM S)
    (map G SG L SL M SM (leftAssociated G SG H SH K SK P Q L SL R) S
      (associator G SG H SH K SK P Q L SL R) (Map.ident S))
    (associator G SG H SH L SL P (bibundle H SH K SK L SL Q R) M SM S)
    (map G SG H SH M SM P (leftAssociated H SH K SK L SL Q R M SM S)
      (Map.ident P) (associator H SH K SK L SL Q R M SM S))
    (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (longFirstPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (longSecondPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (fourResult G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (pentagonLong_first G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (pentagonLong_second G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)
    (pentagonLong_third G SG H SH K SK P Q L SL R M SM S e f r s he hf hg)

theorem pentagon_point (e : E) (f : F) (r : T) (s : U)
    (he : P.right.anchor e = Q.right.projection f) (hf : Q.right.anchor f = R.right.projection r)
    (hg : R.right.anchor r = S.right.projection s) :
    (pentagonShort G SG H SH K SK P Q L SL R M SM S).toFun
      (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) =
    (pentagonLong G SG H SH K SK P Q L SL R M SM S).toFun
      (fourPoint G SG H SH K SK P Q L SL R M SM S e f r s he hf hg) :=
  (pentagonShort_point G SG H SH K SK P Q L SL R M SM S e f r s he hf hg).trans
    (pentagonLong_point G SG H SH K SK P Q L SL R M SM S e f r s he hf hg).symm

/-- Both composites of actual native associators agree, as smooth biequivariant maps. -/
theorem pentagon : pentagonShort G SG H SH K SK P Q L SL R M SM S =
    pentagonLong G SG H SH K SK P Q L SL R M SM S :=
  fourMap_ext G SG H SH K SK P Q L SL R M SM S
    (pentagonShort G SG H SH K SK P Q L SL R M SM S)
    (pentagonLong G SG H SH K SK P Q L SL R M SM S)
    (pentagon_point G SG H SH K SK P Q L SL R M SM S)

end SquareKit.SmoothNativeBibundle.Tensor
