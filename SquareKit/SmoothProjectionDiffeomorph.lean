import SquareKit.SmoothLocalHomeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
/-! Projection sheets induce smooth local inverses, without separation hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothLocalHomeomorph.ProjectionSheets
open ManifoldRealization Set Topology Filter
open scoped Manifold ContDiff
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
  {n : ℕ} [ChartedSpace (Space n) B] [IsManifold (modelWithCorners n) ∞ B]
  {p : E → B} (S : ProjectionSheets p)

theorem localDiffeomorph :
    letI := S.chartedSpace (n := n)
    IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ p := by
  let := S.chartedSpace (n := n)
  intro z
  refine ⟨{ (S.sheet z).toPartialEquiv with
            open_source := (S.sheet z).open_source
            open_target := (S.sheet z).open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, S.mem_source z, ?_⟩
  · change ContMDiffOn (modelWithCorners n) (modelWithCorners n) ∞ (S.sheet z) (S.sheet z).source
    simpa only [S.projection] using (S.smooth_proj (n := n)).contMDiffOn
  · intro x hx
    have hc : ContinuousAt (S.sheet z).symm x :=
      (S.sheet z).symm.continuousOn.continuousAt ((S.sheet z).open_target.mem_nhds hx)
    have he : (p ∘ (S.sheet z).symm) =ᶠ[𝓝 x] id := by
      filter_upwards [(S.sheet z).open_target.mem_nhds hx] with y hy
      change p ((S.sheet z).symm y) = y
      simpa only [S.projection] using (S.sheet z).right_inv hy
    exact (S.smooth_of_proj_at (S.sheet z).symm x hc
      (contMDiffAt_id.congr_of_eventuallyEq he)).contMDiffWithinAt
  · intro x _
    exact congrFun (S.projection z).symm x
end SquareKit.SmoothLocalHomeomorph.ProjectionSheets
