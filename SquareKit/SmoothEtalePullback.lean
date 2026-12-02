import SquareKit.SmoothTransverseRealization
import Mathlib.Geometry.Manifold.LocalDiffeomorph
/-! Pullbacks along local diffeomorphisms specialize actual transverse pullbacks. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtalePullback
open CategoryTheory ManifoldRealization SmoothTransversality SmoothTransversePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {M N B : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]
  [TopologicalSpace B] [ChartedSpace (Space n) B] [IsManifold (modelWithCorners n) ∞ B]
  (f : M → B) {g : N → B}
  (hg : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ g)

include hg in
omit [IsManifold (modelWithCorners n) ∞ N] [IsManifold (modelWithCorners n) ∞ B] in
theorem transverse : Transverse (m := m) (n := n) (p := n) f g := by
  intro q v
  let e := hg.mfderivToContinuousLinearEquiv (by simp) q.val.2
  refine ⟨(0,e.symm (tangentTransport q.property (-v))), ?_⟩
  change (mfderiv (modelWithCorners m) (modelWithCorners n) f q.val.1) 0 -
    tangentTransport q.property.symm (e (e.symm (tangentTransport q.property (-v)))) = v
  rw [map_zero, e.apply_symm_apply]
  have ht : tangentTransport q.property.symm (tangentTransport q.property (-v)) = -v := by
    exact (tangentTransport_apply q.property.symm _).trans
      (tangentTransport_apply q.property _)
  rw [ht]
  exact zero_sub (-v) |>.trans (neg_neg v)

variable [IsManifold (modelWithCorners m) ∞ M]
variable (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f)

/-- The existing regular-level manifold, interpreted at every presentation stage. -/
abbrev realization := Realization.source hf hg.contMDiff (transverse f hg)

/-- The comparison uses the actual two projections of the ordinary subtype. -/
def comparisonIso : realization f hg hf ≅
    Realization.target hf hg.contMDiff :=
  Realization.comparisonIso hf hg.contMDiff (transverse f hg)

end SquareKit.SmoothEtalePullback
