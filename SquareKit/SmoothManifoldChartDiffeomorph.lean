import SquareKit.SmoothManifoldDisjointOpen
import SquareKit.SmoothManifoldOpenPullback

/-! Ordinary coordinate domains are diffeomorphic to their actual chart sources. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.ManifoldRealization
open CategoryTheory EuclideanOpen SmoothManifoldAction
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (modelWithCorners n) ∞ M]
  (e : OpenPartialHomeomorph M (Space n))
  (he : e ∈ IsManifold.maximalAtlas (modelWithCorners n) ∞ M)

abbrev chartSource : TopologicalSpace.Opens M := ⟨e.source,e.open_source⟩

def chartSourceDiffeomorph : Diffeomorph (modelWithCorners n) (modelWithCorners n)
    (ordinaryOpen (chartDomain e)) (chartSource e) ∞ where
  toFun x := ⟨chartPoint e x, chartPoint_source e x⟩
  invFun x := ⟨e x.val, by
    change e x.val ∈ Points (chartDomain e)
    rw [chartDomain_locus]
    exact e.map_source x.property⟩
  left_inv x := Subtype.ext (e.right_inv ((chartDomain_locus e) ▸ x.property))
  right_inv x := Subtype.ext (e.left_inv x.property)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (chartSource e) _).mp (chartPoint_smooth e he)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (ordinaryOpen (chartDomain e)) _).mp
    intro x
    exact (contMDiffAt_of_mem_maximalAtlas he x.property).comp x (contMDiff_subtype_val x)

include he in
omit [IsManifold (modelWithCorners n) ∞ M] in
/-- A smooth chart is étale on its whole ordinary coordinate domain. -/
theorem chartPoint_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞
    (show ordinaryOpen (chartDomain e) → M from chartPoint e) := by
  intro x
  exact ((chartSourceDiffeomorph e he).isLocalDiffeomorph x).comp (modelWithCorners n) M
    (open_inclusion_etale (chartSource e) (chartSourceDiffeomorph e he x))

theorem chart_eq_map (B : ChartFamily n M) (i : B.Index) :
    (principalIso (B.charts.domain i)).hom ≫ B.charts.chart i ≫ (atlasIso B).inv =
      map (show ordinaryOpen (B.charts.domain i) → M from chartPoint (B.chart i))
        (chartPoint_smooth _ (B.smooth i)) := by
  rw [chart_eq_hat]
  simp only [hat, Iso.hom_inv_id_assoc]

end SquareKit.ManifoldRealization
