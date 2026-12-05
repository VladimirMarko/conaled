import SquareKit.SmoothNativeBibundleTensorUnits

/-! Naturality of native tensor coherence maps. -/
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

variable {E' : Type} [TopologicalSpace E'] [ChartedSpace (Space m) E']
  [IsManifold (modelWithCorners m) ∞ E'] {P' : Bibundle (E := E') G SG H SH}

/-- Every point of the right-unit tensor has an actual identity representative. -/
theorem rightUnitPoint_surjective : Function.Surjective (rightUnitPoint G SG H SH P) := by
  intro z
  obtain ⟨e,he⟩ := (rightUnitor G SG H SH P).inverse.toMap.surjective z
  exact ⟨e,(rightUnitor_inverse_point G SG H SH P e).symm.trans he⟩

theorem map_rightUnitPoint (f : Map P P') (e : E) :
    (map G SG H SH H SH P (identity H SH) f (Map.ident (identity H SH))).toFun
      (rightUnitPoint G SG H SH P e) = rightUnitPoint G SG H SH P' (f.toFun e) :=
  map_pair_image G SG H SH H SH P (identity H SH) f (Map.ident (identity H SH))
    e (identityUnit H SH (P.right.anchor e)) (rightUnitRaw G SG H SH P e).property
    (f.toFun e) (identityUnit H SH (P'.right.anchor (f.toFun e)))
    (rightUnitRaw G SG H SH P' (f.toFun e)).property rfl
    (congrArg (identityUnit H SH) (f.anchor e).symm)

/-- The right unitor is natural for every smooth biequivariant map. -/
theorem rightUnitor_natural (f : Map P P') :
    (map G SG H SH H SH P (identity H SH) f (Map.ident (identity H SH))).comp
      (rightUnitor G SG H SH P') = (rightUnitor G SG H SH P).comp f := by
  apply map_ext_surjective G SG H SH (bibundle G SG H SH H SH P (identity H SH))
    (rightUnitPoint G SG H SH P) (rightUnitPoint_surjective G SG H SH P)
  intro e
  have hleft := map_three_step G SG H SH (bibundle G SG H SH H SH P (identity H SH))
    (map G SG H SH H SH P (identity H SH) f (Map.ident (identity H SH)))
    (rightUnitor G SG H SH P') (Map.ident P')
    (rightUnitPoint G SG H SH P e) (rightUnitPoint G SG H SH P' (f.toFun e))
    (f.toFun e) (f.toFun e) (map_rightUnitPoint G SG H SH P f e)
    (rightUnitor_point G SG H SH P' (f.toFun e)) rfl
  have hright := map_three_step G SG H SH (bibundle G SG H SH H SH P (identity H SH))
    (rightUnitor G SG H SH P) f (Map.ident P')
    (rightUnitPoint G SG H SH P e) e (f.toFun e) (f.toFun e)
    (rightUnitor_point G SG H SH P e) rfl rfl
  exact hleft.trans hright.symm

/-- Every point of the left-unit tensor has an actual identity representative. -/
theorem leftUnitPoint_surjective : Function.Surjective (leftUnitPoint G SG H SH P) := by
  intro z
  obtain ⟨e,he⟩ := (leftUnitor G SG H SH P).inverse.toMap.surjective z
  exact ⟨e,(leftUnitor_inverse_point G SG H SH P e).symm.trans he⟩

theorem map_leftUnitPoint (f : Map P P') (e : E) :
    (map G SG G SG H SH (identity G SG) P (Map.ident (identity G SG)) f).toFun
      (leftUnitPoint G SG H SH P e) = leftUnitPoint G SG H SH P' (f.toFun e) :=
  map_pair_image G SG G SG H SH (identity G SG) P (Map.ident (identity G SG)) f
    (identityUnit G SG (P.right.projection e)) e (leftUnitRaw G SG H SH P e).property
    (identityUnit G SG (P'.right.projection (f.toFun e))) (f.toFun e)
    (leftUnitRaw G SG H SH P' (f.toFun e)).property
    (congrArg (identityUnit G SG) (f.projection e).symm) rfl

/-- The left unitor is natural for every smooth biequivariant map. -/
theorem leftUnitor_natural (f : Map P P') :
    (map G SG G SG H SH (identity G SG) P (Map.ident (identity G SG)) f).comp
      (leftUnitor G SG H SH P') = (leftUnitor G SG H SH P).comp f := by
  apply map_ext_surjective G SG H SH (bibundle G SG G SG H SH (identity G SG) P)
    (leftUnitPoint G SG H SH P) (leftUnitPoint_surjective G SG H SH P)
  intro e
  have hleft := map_three_step G SG H SH (bibundle G SG G SG H SH (identity G SG) P)
    (map G SG G SG H SH (identity G SG) P (Map.ident (identity G SG)) f)
    (leftUnitor G SG H SH P') (Map.ident P')
    (leftUnitPoint G SG H SH P e) (leftUnitPoint G SG H SH P' (f.toFun e))
    (f.toFun e) (f.toFun e) (map_leftUnitPoint G SG H SH P f e)
    (leftUnitor_point G SG H SH P' (f.toFun e)) rfl
  have hright := map_three_step G SG H SH (bibundle G SG G SG H SH (identity G SG) P)
    (leftUnitor G SG H SH P) f (Map.ident P')
    (leftUnitPoint G SG H SH P e) e (f.toFun e) (f.toFun e)
    (leftUnitor_point G SG H SH P e) rfl rfl
  exact hleft.trans hright.symm

variable {l : ℕ} {D J T F' T' : Type}
  [TopologicalSpace D] [ChartedSpace (Space l) D] [IsManifold (modelWithCorners l) ∞ D]
  [TopologicalSpace J] [ChartedSpace (Space l) J] [IsManifold (modelWithCorners l) ∞ J]
  [TopologicalSpace T] [ChartedSpace (Space k) T] [IsManifold (modelWithCorners k) ∞ T]
  [TopologicalSpace F'] [ChartedSpace (Space n) F'] [IsManifold (modelWithCorners n) ∞ F']
  [TopologicalSpace T'] [ChartedSpace (Space k) T'] [IsManifold (modelWithCorners k) ∞ T']
  (L : Operations D J) [L.Laws] (SL : L.Geometry (n := l))
  (R : Bibundle (E := T) K SK L SL)
  {Q' : Bibundle (E := F') H SH K SK} {R' : Bibundle (E := T') K SK L SL}

def TripleRaw := {z : E × F × T //
  P.right.anchor z.1 = Q.right.projection z.2.1 ∧
  Q.right.anchor z.2.1 = R.right.projection z.2.2}

def tripleRawPoint (z : TripleRaw G SG H SH K SK P Q L SL R) :=
  quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R
    (leftTripleRaw G SG H SH K SK P Q L SL R z.val.1 z.val.2.1 z.val.2.2 z.property.1 z.property.2)

theorem tripleRawPoint_surjective : Function.Surjective (tripleRawPoint G SG H SH K SK P Q L SL R) := by
  intro z
  obtain ⟨v,hv⟩ := quotientMap_surjective G SG K SK L SL (bibundle G SG H SH K SK P Q) R z
  obtain ⟨u,hu⟩ := quotientMap_surjective G SG H SH K SK P Q v.val.1
  have hf : Q.right.anchor u.val.2 = R.right.projection v.val.2 :=
    (quotientMap_anchor G SG H SH K SK P Q u).symm.trans
      ((congrArg (bibundle G SG H SH K SK P Q).right.anchor hu).trans v.property)
  refine ⟨⟨(u.val.1,u.val.2,v.val.2),u.property,hf⟩,?_⟩
  have hi : leftTripleRaw G SG H SH K SK P Q L SL R u.val.1 u.val.2 v.val.2 u.property hf = v :=
    Subtype.ext (Prod.ext hu rfl)
  exact (congrArg (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R) hi).trans hv

def tripleMapLeft (f : Map P P') (g : Map Q Q') (h : Map R R') :=
  map G SG K SK L SL (bibundle G SG H SH K SK P Q) R (map G SG H SH K SK P Q f g) h

def tripleMapRight (f : Map P P') (g : Map Q Q') (h : Map R R') :=
  map G SG H SH L SL P (bibundle H SH K SK L SL Q R) f (map H SH K SK L SL Q R g h)

theorem tripleMapLeft_point (f : Map P P') (g : Map Q Q') (h : Map R R')
    (e : E) (a : F) (r : T) (he : P.right.anchor e = Q.right.projection a)
    (ha : Q.right.anchor a = R.right.projection r)
    (he' : P'.right.anchor (f.toFun e) = Q'.right.projection (g.toFun a))
    (ha' : Q'.right.anchor (g.toFun a) = R'.right.projection (h.toFun r)) :
    (tripleMapLeft G SG H SH K SK P Q L SL R f g h).toFun
      (quotientMap G SG K SK L SL (bibundle G SG H SH K SK P Q) R (leftTripleRaw G SG H SH K SK P Q L SL R e a r he ha)) =
      quotientMap G SG K SK L SL (bibundle G SG H SH K SK P' Q') R' (leftTripleRaw G SG H SH K SK P' Q' L SL R' (f.toFun e) (g.toFun a) (h.toFun r) he' ha') := by
  exact map_pair_image G SG K SK L SL (bibundle G SG H SH K SK P Q) R
    (map G SG H SH K SK P Q f g) h
    (quotientMap G SG H SH K SK P Q ⟨(e,a),he⟩) r
    (leftTripleRaw G SG H SH K SK P Q L SL R e a r he ha).property
    (quotientMap G SG H SH K SK P' Q' ⟨(f.toFun e,g.toFun a),he'⟩) (h.toFun r)
    (leftTripleRaw G SG H SH K SK P' Q' L SL R' (f.toFun e) (g.toFun a) (h.toFun r) he' ha').property
    (map_pair_image G SG H SH K SK P Q f g e a he (f.toFun e) (g.toFun a) he' rfl rfl) rfl

theorem tripleMapRight_point (f : Map P P') (g : Map Q Q') (h : Map R R')
    (e : E) (a : F) (r : T) (he : P.right.anchor e = Q.right.projection a)
    (ha : Q.right.anchor a = R.right.projection r)
    (he' : P'.right.anchor (f.toFun e) = Q'.right.projection (g.toFun a))
    (ha' : Q'.right.anchor (g.toFun a) = R'.right.projection (h.toFun r)) :
    (tripleMapRight G SG H SH K SK P Q L SL R f g h).toFun
      (quotientMap G SG H SH L SL P (bibundle H SH K SK L SL Q R) (rightTripleRaw G SG H SH K SK P Q L SL R e a r he ha)) =
      quotientMap G SG H SH L SL P' (bibundle H SH K SK L SL Q' R') (rightTripleRaw G SG H SH K SK P' Q' L SL R' (f.toFun e) (g.toFun a) (h.toFun r) he' ha') := by
  exact map_pair_image G SG H SH L SL P (bibundle H SH K SK L SL Q R)
    f (map H SH K SK L SL Q R g h)
    e (quotientMap H SH K SK L SL Q R ⟨(a,r),ha⟩)
    (rightTripleRaw G SG H SH K SK P Q L SL R e a r he ha).property
    (f.toFun e) (quotientMap H SH K SK L SL Q' R' ⟨(g.toFun a,h.toFun r),ha'⟩)
    (rightTripleRaw G SG H SH K SK P' Q' L SL R' (f.toFun e) (g.toFun a) (h.toFun r) he' ha').property
    rfl (map_pair_image H SH K SK L SL Q R g h a r ha (g.toFun a) (h.toFun r) ha' rfl rfl)

/-- Associativity commutes with arbitrary maps in all three inputs. -/
theorem associator_natural (f : Map P P') (g : Map Q Q') (h : Map R R') :
    (tripleMapLeft G SG H SH K SK P Q L SL R f g h).comp
      (associator G SG H SH K SK P' Q' L SL R') =
    (associator G SG H SH K SK P Q L SL R).comp
      (tripleMapRight G SG H SH K SK P Q L SL R f g h) := by
  apply map_ext_surjective G SG L SL (leftAssociated G SG H SH K SK P Q L SL R)
    (tripleRawPoint G SG H SH K SK P Q L SL R)
    (tripleRawPoint_surjective G SG H SH K SK P Q L SL R)
  intro z
  have he' : P'.right.anchor (f.toFun z.val.1) = Q'.right.projection (g.toFun z.val.2.1) :=
    (f.anchor z.val.1).trans (z.property.1.trans (g.projection z.val.2.1).symm)
  have ha' : Q'.right.anchor (g.toFun z.val.2.1) = R'.right.projection (h.toFun z.val.2.2) :=
    (g.anchor z.val.2.1).trans (z.property.2.trans (h.projection z.val.2.2).symm)
  have hleft := map_three_step G SG L SL (leftAssociated G SG H SH K SK P Q L SL R)
    (tripleMapLeft G SG H SH K SK P Q L SL R f g h)
    (associator G SG H SH K SK P' Q' L SL R')
    (Map.ident (rightAssociated G SG H SH K SK P' Q' L SL R'))
    (tripleRawPoint G SG H SH K SK P Q L SL R z) _ _ _
    (tripleMapLeft_point G SG H SH K SK P Q L SL R f g h
      z.val.1 z.val.2.1 z.val.2.2 z.property.1 z.property.2 he' ha')
    (associator_quotientMap G SG H SH K SK P' Q' L SL R'
      (f.toFun z.val.1) (g.toFun z.val.2.1) (h.toFun z.val.2.2) he' ha') rfl
  have hright := map_three_step G SG L SL (leftAssociated G SG H SH K SK P Q L SL R)
    (associator G SG H SH K SK P Q L SL R)
    (tripleMapRight G SG H SH K SK P Q L SL R f g h)
    (Map.ident (rightAssociated G SG H SH K SK P' Q' L SL R'))
    (tripleRawPoint G SG H SH K SK P Q L SL R z) _ _ _
    (associator_quotientMap G SG H SH K SK P Q L SL R
      z.val.1 z.val.2.1 z.val.2.2 z.property.1 z.property.2)
    (tripleMapRight_point G SG H SH K SK P Q L SL R f g h
      z.val.1 z.val.2.1 z.val.2.2 z.property.1 z.property.2 he' ha') rfl
  exact hleft.trans hright.symm

end SquareKit.SmoothNativeBibundle.Tensor
