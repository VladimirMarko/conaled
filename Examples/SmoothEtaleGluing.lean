import Examples.SmoothNativeGroupoid
import Examples.SmoothEtaleMaps
import Examples.SmoothEtalePrincipality
import Examples.SmoothEtaleBundleRealization
import SquareKit.SmoothGroupoidBundleActionLaws
import SquareKit.SmoothGroupoidBundleGeometry
import SquareKit.SmoothGroupoidBundleRealization
import SquareKit.SmoothEtaleGluingComparison
import SquareKit.SmoothEtaleGluingRealization
import SquareKit.SmoothEtaleDescentGluing
import SquareKit.SmoothManifoldChartDiffeomorph
import SquareKit.SmoothManifoldIsoReconstruction
import SquareKit.SmoothManifoldOpenGluing
import SquareKit.SmoothGroupoidBundleLocalModel
import SquareKit.SmoothDoubledOrigin
import SquareKit.SmoothGroupoidRegularRealization
import SquareKit.SmoothGroupoidBundleAtlas
import SquareKit.SmoothEtalePullbackSheets
import SquareKit.SmoothEtalePullbackModel

/-! Empty and non-Hausdorff consumers of the actual étale gluing construction. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothEtaleGluing
open CategoryTheory TopologicalSpace SquareKit SquareKit.ManifoldRealization
open scoped Manifold ContDiff
abbrev emptyData : TopCat.GlueData :=
  TopCat.GlueData.ofOpenSubsets (fun i : Fin 0 => (Fin.elim0 i : Opens (Space 1)))

theorem empty_glued : IsEmpty emptyData.toGlueData.glued :=
  ⟨fun z => by obtain ⟨i,_,_⟩ := emptyData.ι_jointly_surjective z; exact Fin.elim0 i⟩

/-- The constructed atlas permits a non-Hausdorff base. -/
example : IsManifold (modelWithCorners 1) ∞ SmoothEtaleGluing.DoubledOrigin.Total :=
  inferInstance

example : ¬ T2Space SmoothEtaleGluing.DoubledOrigin.Total :=
  SmoothEtaleGluing.DoubledOrigin.not_t2Space

/-- The empty gluing carries its induced smooth structure without choosing a point. -/
example : let p : ∀ i : emptyData.J, emptyData.U i ⟶ TopCat.of (Space 1) :=
      fun i => Fin.elim0 i
    let hc : ∀ i j, emptyData.f i j ≫ p i = emptyData.t i j ≫ emptyData.f j i ≫ p j :=
      fun i => Fin.elim0 i
    let hp : ∀ i, IsLocalHomeomorph (p i) := fun i => Fin.elim0 i
    letI := SmoothEtaleGluing.chartedSpace emptyData p hc hp (n := 1)
    IsManifold (modelWithCorners 1) ∞ emptyData.toGlueData.glued := by
  exact SmoothEtaleGluing.isManifold _ _ _ _
end Examples.SmoothEtaleGluing
