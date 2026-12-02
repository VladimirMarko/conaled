import SquareKit.SmoothManifoldAction
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Ordinary points of a sheaf arrow out of a realized manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.ManifoldRealization
open CategoryTheory SmoothManifoldAction
open scoped Manifold ContDiff
variable {m n : ℕ} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]
  {F : Sheaf SmoothOpenSite.topology Type}

def realLabel (a : object m M ⟶ F) (x : M) : SmoothOpenSite.realSections.obj F :=
  a.hom.app _ (pointEquiv.symm x)

theorem realLabel_injective (a : object m M ⟶ F) [Mono a] : Function.Injective (realLabel a) :=
  ((CategoryTheory.mono_iff_injective _).mp inferInstance).comp pointEquiv.symm.injective

theorem realLabel_map (a : object n N ⟶ F) (f : M → N)
    (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f) (x : M) :
    realLabel (map f hf ≫ a) x = realLabel a (f x) := by
  change a.hom.app _ ((map f hf).hom.app _ (pointEquiv.symm x)) =
    a.hom.app _ (pointEquiv.symm (f x))
  apply congrArg (a.hom.app _)
  apply pointEquiv.injective
  simpa only [Equiv.apply_symm_apply] using (map_eval f hf (pointEquiv.symm x))

end SquareKit.ManifoldRealization
