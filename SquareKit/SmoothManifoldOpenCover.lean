import SquareKit.SmoothManifoldOpenGluing
import SquareKit.SheafFamilyCover

/-! Ordinary open covers are jointly locally surjective at every presentation stage. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.ManifoldRealization
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (modelWithCorners n) ∞ M] {J : Type}
  (U : J → TopologicalSpace.Opens M) (cover : ∀ x : M, ∃ i, x ∈ U i)

include cover in
theorem openCover_jointlyLocallySurjective :
    SheafFamilyCover.JointlyLocallySurjective (DisjointOpen.inclusion (n := n) U) := by
  have : Epi (Sigma.desc (DisjointOpen.inclusion (n := n) U)) := {
    left_cancellation := by
      intro F f g h
      apply DisjointOpen.hom_ext U cover f g
      intro i
      have hi := congrArg (fun t => Sigma.ι (fun i => object n (U i)) i ≫ t) h
      simpa only [← Category.assoc, Sigma.ι_comp_desc] using hi }
  exact SheafFamilyCover.jointlyLocallySurjective_iff_isLocallySurjective_desc _ |>.mpr
    ((Sheaf.isLocallySurjective_iff_epi _).mpr inferInstance)

end SquareKit.ManifoldRealization
