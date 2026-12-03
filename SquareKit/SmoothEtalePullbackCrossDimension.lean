import SquareKit.SmoothEtalePullbackSheets

/-! Étale transversality across independent manifold dimensions, including empty domains. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtalePullback
open ManifoldRealization SmoothTransversality SmoothTransversePullback
open scoped Manifold ContDiff
variable {m n p : ℕ} {M N B : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]
  [TopologicalSpace B] [ChartedSpace (Space p) B] [IsManifold (modelWithCorners p) ∞ B]
  (f : M → B) {g : N → B}
  (hg : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners p) ∞ g)

include hg in
omit [IsManifold (modelWithCorners n) ∞ N] [IsManifold (modelWithCorners p) ∞ B] in
theorem transverseAcross : Transverse (m := m) (n := n) (p := p) f g := by
  intro q v
  let e := hg.mfderivToContinuousLinearEquiv (by simp) q.val.2
  refine ⟨(0,e.symm (tangentTransport q.property (-v))), ?_⟩
  change (mfderiv (modelWithCorners m) (modelWithCorners p) f q.val.1) 0 -
    tangentTransport q.property.symm (e (e.symm (tangentTransport q.property (-v)))) = v
  rw [map_zero, e.apply_symm_apply]
  have ht : tangentTransport q.property.symm (tangentTransport q.property (-v)) = -v := by
    exact (tangentTransport_apply q.property.symm _).trans
      (tangentTransport_apply q.property _)
  rw [ht]
  exact zero_sub (-v) |>.trans (neg_neg v)

end SquareKit.SmoothEtalePullback
