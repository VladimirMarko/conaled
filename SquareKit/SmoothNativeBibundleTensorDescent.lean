import SquareKit.SmoothNativeBibundleTensorMaps

/-! Smooth descent through the actual native balancing quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothEtaleMaps
open ManifoldRealization
open scoped Manifold ContDiff
variable {m n k : ℕ} {X Y Z : Type}
  [TopologicalSpace X] [ChartedSpace (Space m) X]
  [TopologicalSpace Y] [ChartedSpace (Space n) Y]
  [TopologicalSpace Z] [ChartedSpace (Space k) Z]

/-- Smoothness descends through a surjective local diffeomorphism using its actual local inverses. -/
theorem contMDiff_of_surjective_etale (q : X → Y)
    (hq : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners n) ∞ q)
    (hs : Function.Surjective q) (f : Y → Z)
    (hf : ContMDiff (modelWithCorners m) (modelWithCorners k) ∞ (f ∘ q)) :
    ContMDiff (modelWithCorners n) (modelWithCorners k) ∞ f := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  have hc := (hf ((hq x).localInverse (q x))).comp (q x) (hq x).contMDiffAt_localInverse
  exact hc.congr_of_eventuallyEq ((hq x).localInverse_eventuallyEq_right.fun_comp f).symm

end SquareKit.SmoothEtaleMaps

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

theorem quotient_mk_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
    (_root_.Quotient.mk (balancingSetoid G SG H SH K SK P Q)) := by
  rw [quotient_mk_eq]
  intro z
  exact IsLocalDiffeomorphAt.comp (modelWithCorners m) (Quotient G SG H SH K SK P Q)
    (quotientMap_etale G SG H SH K SK P Q z)
    ((quotientDiffeomorph G SG H SH K SK P Q).symm.isLocalDiffeomorph _)

variable {d : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (Space d) Z]
  (f : Raw G SG H SH K SK P Q → Z)
  (hbal : ∀ x y, Balanced G SG H SH K SK P Q x y → f x = f y)

/-- The ordinary quotient eliminator, with balancing checked for the native actions. -/
def quotientDesc : Quotient G SG H SH K SK P Q → Z := _root_.Quotient.lift f hbal

omit [TopologicalSpace Z] in
@[simp] theorem quotientDesc_mk (z : Raw G SG H SH K SK P Q) :
    quotientDesc G SG H SH K SK P Q f hbal (_root_.Quotient.mk _ z) = f z := rfl

theorem quotientDesc_smooth (hf : ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ f) :
    ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ (quotientDesc G SG H SH K SK P Q f hbal) :=
  SmoothEtaleMaps.contMDiff_of_surjective_etale _ (quotient_mk_etale G SG H SH K SK P Q)
    _root_.Quotient.mk_surjective (quotientDesc G SG H SH K SK P Q f hbal) hf

omit [TopologicalSpace Z] in
theorem quotientDesc_unique (g : Quotient G SG H SH K SK P Q → Z)
    (hg : ∀ z, g (_root_.Quotient.mk _ z) = f z) : g = quotientDesc G SG H SH K SK P Q f hbal := by
  funext x
  exact _root_.Quotient.inductionOn x hg

/-- The same descended map on the canonical native tensor, through the proved quotient diffeomorphism. -/
def smoothDesc : Total G SG H SH K SK P Q → Z :=
  quotientDesc G SG H SH K SK P Q f hbal ∘ (quotientDiffeomorph G SG H SH K SK P Q).symm

theorem smoothDesc_smooth (hf : ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ f) :
    ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ (smoothDesc G SG H SH K SK P Q f hbal) :=
  (quotientDesc_smooth G SG H SH K SK P Q f hbal hf).comp (quotientDiffeomorph G SG H SH K SK P Q).symm.contMDiff

omit [TopologicalSpace Z] in
theorem smoothDesc_fac (z : Raw G SG H SH K SK P Q) :
    smoothDesc G SG H SH K SK P Q f hbal (quotientMap G SG H SH K SK P Q z) = f z :=
  (congrArg (quotientDesc G SG H SH K SK P Q f hbal) (congrFun (quotient_mk_eq G SG H SH K SK P Q) z)).symm

omit [TopologicalSpace Z] in
theorem smoothDesc_unique (g : Total G SG H SH K SK P Q → Z)
    (hg : ∀ z, g (quotientMap G SG H SH K SK P Q z) = f z) : g = smoothDesc G SG H SH K SK P Q f hbal := by
  funext x
  obtain ⟨z,rfl⟩ := quotientMap_surjective G SG H SH K SK P Q x
  exact (hg z).trans (smoothDesc_fac G SG H SH K SK P Q f hbal z).symm

include hbal in
/-- The smooth quotient universal property has no separation or nonemptiness premise on the target. -/
theorem smoothDesc_existsUnique (hf : ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ f) :
    ∃! g : Total G SG H SH K SK P Q → Z,
      ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ g ∧
        ∀ z, g (quotientMap G SG H SH K SK P Q z) = f z :=
  ⟨smoothDesc G SG H SH K SK P Q f hbal,
    ⟨smoothDesc_smooth G SG H SH K SK P Q f hbal hf,smoothDesc_fac G SG H SH K SK P Q f hbal⟩,
    fun g hg => smoothDesc_unique G SG H SH K SK P Q f hbal g hg.2⟩

/-- Descent agrees with the actual all-stage quotient morphism. -/
theorem smoothDesc_realization [IsManifold (modelWithCorners d) ∞ Z]
    (hf : ContMDiff (modelWithCorners m) (modelWithCorners d) ∞ f) :
    quotientHom G SG H SH K SK P Q ≫
      ManifoldRealization.map (smoothDesc G SG H SH K SK P Q f hbal)
        (smoothDesc_smooth G SG H SH K SK P Q f hbal hf) = ManifoldRealization.map f hf := by
  rw [← quotientMap_realization, ← ManifoldRealization.map_comp]
  congr 1
  funext z
  exact smoothDesc_fac G SG H SH K SK P Q f hbal z

/-- The base projection is invariant under the actual middle-arrow balancing relation. -/
theorem rawProjection_balanced (x y : Raw G SG H SH K SK P Q)
    (h : Balanced G SG H SH K SK P Q x y) :
    rawProjection G SG H SH K SK P Q x = rawProjection G SG H SH K SK P Q y := by
  rw [← quotientMap_projection]
  exact congrArg (recovered G SG H SH K SK P Q).right.projection
    ((quotientMap_eq_balanced G SG H SH K SK P Q x y).mpr h)

/-- Descent of the composable-pair projection recovers the tensor's base projection. -/
theorem smoothDesc_projection :
    smoothDesc G SG H SH K SK P Q (rawProjection G SG H SH K SK P Q)
      (rawProjection_balanced G SG H SH K SK P Q) =
        (recovered G SG H SH K SK P Q).right.projection := by
  symm
  exact smoothDesc_unique G SG H SH K SK P Q _ _ _
    (congrFun (quotientMap_projection G SG H SH K SK P Q))

end SquareKit.SmoothNativeBibundle.Tensor
