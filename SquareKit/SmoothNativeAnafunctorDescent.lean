import SquareKit.SmoothNativeAnafunctorRefinement
import SquareKit.SmoothNativeNaturalTransformation
import SquareKit.SmoothNativeBibundleTensorDescent

/-! Smooth transformations descend along actual surjective étale cover refinements. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.NaturalTransformation
open CategoryTheory ManifoldRealization
open scoped Manifold ContDiff
variable {d m n : ℕ} {X R B C O A : Type}
  [TopologicalSpace X] [ChartedSpace (Space d) X]
  [TopologicalSpace R] [ChartedSpace (Space d) R]
  [TopologicalSpace B] [ChartedSpace (Space m) B]
  [TopologicalSpace C] [ChartedSpace (Space m) C]
  [TopologicalSpace O] [ChartedSpace (Space n) O]
  [TopologicalSpace A] [ChartedSpace (Space n) A]
  {K : Operations X R} [K.Laws] {G : Operations B C} [G.Laws]
  {H : Operations O A} [H.Laws]
  (e : Functor (m := d) (n := m) K G) [e.toFunctor.IsEquivalence]
  {f g : Functor (m := m) (n := n) G H}

abbrev precomposition := (e.toFunctor.asEquivalence.congrLeft (E := H.Object)).inverse

def descendedNatTrans (α : NaturalTransformation (e.comp f) (e.comp g)) :
    f.toFunctor ⟶ g.toFunctor := (precomposition e).preimage α.toNatTrans

theorem descendedNatTrans_restrict (α : NaturalTransformation (e.comp f) (e.comp g)) :
    CategoryTheory.Functor.whiskerLeft e.toFunctor (descendedNatTrans e α) = α.toNatTrans :=
  (precomposition e).map_preimage _

theorem descendedNatTrans_app (α : NaturalTransformation (e.comp f) (e.comp g)) (x : X) :
    ((descendedNatTrans e α).app (e.obj x)).val = α.app x :=
  congrArg (fun η : e.toFunctor ⋙ f.toFunctor ⟶ e.toFunctor ⋙ g.toFunctor => (η.app x).val)
    (descendedNatTrans_restrict e α)

variable (he : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ e.obj)
  (hs : Function.Surjective e.obj)

include he hs in
theorem descendedNatTrans_smooth (α : NaturalTransformation (e.comp f) (e.comp g)) :
    ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
      (fun x : B => ((descendedNatTrans e α).app x).val) := by
  apply SmoothEtaleMaps.contMDiff_of_surjective_etale e.obj he hs
  have hh : (fun x : X => ((descendedNatTrans e α).app (e.obj x)).val) = α.app :=
    funext (descendedNatTrans_app e α)
  change ContMDiff (modelWithCorners d) (modelWithCorners n) ∞
    (fun x : X => ((descendedNatTrans e α).app (e.obj x)).val)
  rw [hh]
  exact α.smooth

/-- Categorical recovery becomes smooth by descent through the actual object cover. -/
def descend (α : NaturalTransformation (e.comp f) (e.comp g)) : NaturalTransformation f g :=
  ofNatTrans (descendedNatTrans e α) (descendedNatTrans_smooth e he hs α)

@[simp] theorem whiskerLeft_descend (α : NaturalTransformation (e.comp f) (e.comp g)) :
    whiskerLeft e (descend e he hs α) = α := by
  apply toNatTrans_injective
  exact descendedNatTrans_restrict e α

@[simp] theorem descend_whiskerLeft (α : NaturalTransformation f g) :
    descend e he hs (whiskerLeft e α) = α := by
  apply toNatTrans_injective
  exact (precomposition e).preimage_map α.toNatTrans

/-- No compatibility condition is added to a transformation on a cover groupoid. -/
def descentEquiv : NaturalTransformation f g ≃ NaturalTransformation (e.comp f) (e.comp g) where
  toFun := whiskerLeft e
  invFun := descend e he hs
  left_inv := descend_whiskerLeft e he hs
  right_inv := whiskerLeft_descend e he hs

end SquareKit.SmoothNativeGroupoid.NaturalTransformation

namespace SquareKit.SmoothNativeGroupoid.Pullback
open CategoryTheory ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m d e : ℕ} {B C X Y : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace X] [ChartedSpace (Space d) X] [IsManifold (modelWithCorners d) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (Space e) Y] [IsManifold (modelWithCorners e) ∞ Y]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (p : X → B) (hp : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ p)
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners e) (modelWithCorners m) ∞ q)
  (r : Y → X) (hr : ContMDiff (modelWithCorners e) (modelWithCorners d) ∞ r)
  (comm : ∀ y, p (r y) = q y)


/-- Full faithfulness of refinement follows from the two actual pullback projections. -/
def refinement_fullyFaithful : (refinementFunctor G SG p hp q hq r hr comm).toFunctor.FullyFaithful := by
  letI := (projection_fullyFaithful G SG p hp).faithful
  apply CategoryTheory.Functor.FullyFaithful.ofCompFaithful
    (G := (projection G SG p hp).toFunctor)
  have he : (refinementFunctor G SG p hp q hq r hr comm).toFunctor ⋙
      (projection G SG p hp).toFunctor = (projection G SG q hq).toFunctor := by
    exact congrArg (fun F => F.toFunctor) (refinement_projection G SG p hp q hq r hr comm)
  rw [he]
  exact projection_fullyFaithful G SG q hq

include hr comm in
 theorem refinement_isEquivalence (hs : Function.Surjective r) :
    (refinementFunctor G SG p hp q hq r hr comm).toFunctor.IsEquivalence := by
  letI := (refinement_fullyFaithful G SG p hp q hq r hr comm).faithful
  letI := (refinement_fullyFaithful G SG p hp q hq r hr comm).full
  letI := CategoryTheory.Functor.essSurj_of_surj
    (F := (refinementFunctor G SG p hp q hq r hr comm).toFunctor) hs
  exact ⟨inferInstance,inferInstance,inferInstance⟩

variable {n : ℕ} {O A : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O]
  [TopologicalSpace A] [ChartedSpace (Space n) A]
  {H : Operations O A} [H.Laws]

/-- The full smooth transformation recovery is derived for a concrete refinement. -/
def refinementDescentEquiv
    (hre : IsLocalDiffeomorph (modelWithCorners e) (modelWithCorners d) ∞ r)
    (hs : Function.Surjective r)
    (f g : Functor (m := d) (n := n) (operations G SG p hp) H) :
    NaturalTransformation f g ≃
      NaturalTransformation ((refinementFunctor G SG p hp q hq r hr comm).comp f)
        ((refinementFunctor G SG p hp q hq r hr comm).comp g) := by
  letI := refinement_isEquivalence G SG p hp q hq r hr comm hs
  exact NaturalTransformation.descentEquiv _ hre hs

/-- Pullback along a common cover preserves and recovers every smooth transformation. -/
def commonFirstDescentEquiv (hqs : Function.Surjective q)
    (f g : Functor (m := d) (n := n) (operations G SG p hp) H) :
    NaturalTransformation f g ≃
      NaturalTransformation ((commonFirst G SG p hp q hq).comp f) ((commonFirst G SG p hp q hq).comp g) :=
  refinementDescentEquiv G SG p hp (commonCover p hp q hq) (commonCover_etale p hp q hq)
    (fun z => z.val.1) (sheets hp.contMDiff hq).smooth_proj (fun _ => rfl)
    (model_first_localDiffeomorph hp.contMDiff hq) (commonFirst_surjective p hp q hq hqs) f g

end SquareKit.SmoothNativeGroupoid.Pullback
