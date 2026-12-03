import SquareKit.SmoothNativePrincipalComparison

/-! Native commuting actions on actual carriers, with all smooth biequivariant maps. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothNativeBibundle
open ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}

abbrev LeftDomain (P : SmoothNativePrincipalBundle.RightAction (m := m) (B := B) (E := E) H SH) :=
  Model P.projection_smooth SG.source_etale

/-- Covariant left action, with smoothness on its actual projection–source pullback. -/
structure LeftAction (P : SmoothNativePrincipalBundle.RightAction (m := m) (B := B) (E := E) H SH) where
  act : LeftDomain G SG P → E
  smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ act
  projection : ∀ q, P.projection (act q) = G.target q.val.2
  anchor : ∀ q, P.anchor (act q) = P.anchor q.val.1
  unit : ∀ e, act ⟨(e,G.unit (P.projection e)), (Operations.Laws.unit_source (G := G) _).symm⟩ = e
  comp : ∀ e g h (hgh : G.target g = G.source h) (hg : P.projection e = G.source g),
    act ⟨(e,G.comp g h hgh),hg.trans (Operations.Laws.comp_source (G := G) _ _ _).symm⟩ =
      act ⟨(act ⟨(e,g),hg⟩,h),(projection ⟨(e,g),hg⟩).trans hgh⟩
  commute : ∀ e g h (hg : P.projection e = G.source g) (hh : P.anchor e = H.target h),
    act ⟨(P.act ⟨(e,h),hh⟩,g),(P.invariant ⟨(e,h),hh⟩).trans hg⟩ =
      P.act ⟨(act ⟨(e,g),hg⟩,h),(anchor ⟨(e,g),hg⟩).trans hh⟩

variable (H SH)

/-- Right principality and a commuting left action; the right anchor remains arbitrary smooth. -/
structure Bibundle where
  right : SmoothNativePrincipalBundle.Principal (m := m) (B := B) (E := E) H SH
  left : LeftAction G SG right.toRightAction

namespace Bibundle
variable {G SG H SH} (P : Bibundle (E := E) G SG H SH)

abbrev LeftDomain := SmoothNativeBibundle.LeftDomain G SG P.right.toRightAction

/-- Left principality retains an actual smooth cover, across both model dimensions. -/
structure LeftPrincipal : Prop where
  anchor_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners n) ∞ P.right.anchor
  anchor_surjective : Function.Surjective P.right.anchor
  unique_arrows : SmoothNativePrincipalBundle.Pairing.UniqueArrows (p := P.right.anchor)
    P.right.projection_smooth SG.source_etale P.left.act

def leftPairing (hP : P.LeftPrincipal) : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    P.LeftDomain (Model hP.anchor_etale.contMDiff hP.anchor_etale) ∞ :=
  SmoothNativePrincipalBundle.Pairing.diffeomorph hP.anchor_etale P.right.projection_smooth
    SG.source_etale P.left.act P.left.smooth.continuous P.left.anchor hP.unique_arrows

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ A] in
theorem leftPairing_apply (hP : P.LeftPrincipal) (q : P.LeftDomain) :
    (P.leftPairing hP q).val = (P.left.act q,q.val.1) := rfl

def leftDivision (hP : P.LeftPrincipal) : Model hP.anchor_etale.contMDiff hP.anchor_etale → C :=
  SmoothNativePrincipalBundle.Pairing.division hP.anchor_etale P.right.projection_smooth
    SG.source_etale P.left.act P.left.smooth.continuous P.left.anchor hP.unique_arrows

omit [IsManifold (modelWithCorners n) ∞ A] in
theorem leftDivision_smooth (hP : P.LeftPrincipal) :
    ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (P.leftDivision hP) :=
  SmoothNativePrincipalBundle.Pairing.division_smooth _ _ _ _ _ _ _
end Bibundle

section Maps
variable {G SG H SH} {F D : Type}
  [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  [TopologicalSpace D] [ChartedSpace (Space m) D] [IsManifold (modelWithCorners m) ∞ D]
  (P : Bibundle (E := E) G SG H SH) (Q : Bibundle (E := F) G SG H SH)

structure Map extends SmoothNativePrincipalBundle.Map P.right Q.right where
  left_equivariant : ∀ q : P.LeftDomain, toFun (P.left.act q) =
    Q.left.act ⟨(toFun q.val.1,q.val.2),(projection q.val.1).trans q.property⟩

namespace Map
variable {P Q}
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
@[ext] theorem ext {f g : Map P Q} (h : f.toMap = g.toMap) : f = g := by
  cases f; cases g; cases h; rfl

def ident (P : Bibundle (E := E) G SG H SH) : Map P P where
  toMap := SmoothNativePrincipalBundle.Map.ident P.right
  left_equivariant _ := rfl

def comp (f : Map P Q) {R : Bibundle (E := D) G SG H SH} (g : Map Q R) : Map P R where
  toMap := f.toMap.comp g.toMap
  left_equivariant q := by
    change g.toFun (f.toFun (P.left.act q)) = _
    exact (congrArg g.toFun (f.left_equivariant q)).trans (g.left_equivariant _)

/-- Biequivariant inverses are derived from right principality. -/
def inverse (f : Map P Q) : Map Q P where
  toMap := f.toMap.inverse
  left_equivariant q := by
    apply f.toMap.injective
    refine (f.toMap.apply_inverse (Q.left.act q)).trans ?_
    refine Eq.trans ?_ (f.left_equivariant _).symm
    congr 1
    apply Subtype.ext
    exact Prod.ext (f.toMap.apply_inverse q.val.1).symm rfl

omit [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[simp] theorem comp_inverse (f : Map P Q) : f.comp f.inverse = ident P := by
  apply Map.ext
  exact f.toMap.comp_inverse
omit [IsManifold (modelWithCorners m) ∞ E] in
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[simp] theorem inverse_comp (f : Map P Q) : f.inverse.comp f = ident Q := by
  apply Map.ext
  exact f.toMap.inverse_comp
end Map
end Maps

namespace Unit
variable {H SH}

def leftAction (P : SmoothNativePrincipalBundle.RightAction (m := m) (B := B) (E := E) H SH) :
    LeftAction (SmoothNativeGroupoid.Unit.operations B) (SmoothNativeGroupoid.Unit.geometry (n := m) B) P where
  act q := q.val.1
  smooth := (sheets P.projection_smooth (SmoothNativeGroupoid.Unit.geometry (n := m) B).source_etale).smooth_proj
  projection q := q.property
  anchor _ := rfl
  unit _ := rfl
  comp _ _ _ _ _ := rfl
  commute _ _ _ _ _ := rfl

def bibundle (P : SmoothNativePrincipalBundle.Principal (m := m) (B := B) (E := E) H SH) :
    Bibundle (m := m) (n := n) (E := E) (SmoothNativeGroupoid.Unit.operations B) (SmoothNativeGroupoid.Unit.geometry (n := m) B) H SH where
  right := P
  left := leftAction (m := m) (n := n) P.toRightAction

/-- Every smooth map gives a bibundle between unit groupoids, without a cover hypothesis on the anchor. -/
def ofSmoothMap (f : B → O) (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f) :
    Bibundle (E := B) (SmoothNativeGroupoid.Unit.operations B) (SmoothNativeGroupoid.Unit.geometry (n := m) B)
      (SmoothNativeGroupoid.Unit.operations O) (SmoothNativeGroupoid.Unit.geometry (n := n) O) :=
  bibundle (SmoothNativePrincipalBundle.Unit.bundle f hf)
end Unit

end SquareKit.SmoothNativeBibundle
