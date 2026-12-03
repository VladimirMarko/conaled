import SquareKit.SmoothEtalePullbackModel
import SquareKit.SmoothManifoldOpenCover

/-! A continuous bijection over étale projections has a smooth inverse.
The three manifold dimensions are independent; neither projection must be surjective. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtaleMaps
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n k : ℕ} {X Y B : Type}
  [TopologicalSpace X] [ChartedSpace (Space m) X]
  [TopologicalSpace Y] [ChartedSpace (Space n) Y]
  [TopologicalSpace B] [ChartedSpace (Space k) B]
  {p : X → B} {q : Y → B}
  (hp : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners k) ∞ p)
  (hq : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners k) ∞ q)
  (f : X → Y) (hc : Continuous f) (hb : Function.Bijective f) (hw : q ∘ f = p)

/-- Continuity, the equation over the base, and bijectivity suffice. -/
def diffeomorphOver : Diffeomorph (modelWithCorners m) (modelWithCorners n) X Y ∞ := by
  have hl : IsLocalHomeomorph f :=
    (show IsLocalHomeomorph (q ∘ f) from hw.symm ▸ hp.isLocalHomeomorph).of_comp
      hq.isLocalHomeomorph hc
  let e := hl.toHomeomorphOfBijective hb
  refine { e.toEquiv with
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · exact smooth_of_etale_comp hq f hc (hw.symm ▸ hp.contMDiff)
  · apply smooth_of_etale_comp hp e.symm e.symm.continuous
    have he : p ∘ e.symm = q := by
      funext y
      exact (congrFun hw (e.symm y)).symm.trans (congrArg q (e.apply_symm_apply y))
    exact he.symm ▸ hq.contMDiff

@[simp] theorem diffeomorphOver_apply (x : X) : diffeomorphOver hp hq f hc hb hw x = f x := rfl

end SquareKit.SmoothEtaleMaps

namespace SquareKit.SmoothEtaleMaps
open CategoryTheory ManifoldRealization
open scoped Manifold ContDiff
variable {m n : ℕ} {X Y : Type}
  [TopologicalSpace X] [ChartedSpace (Space m) X] [IsManifold (modelWithCorners m) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (Space n) Y] [IsManifold (modelWithCorners n) ∞ Y]

/-- A surjective étale map is a cover at every sheaf stage, using its actual
smooth local inverses. Neither separation nor equality of dimensions is needed. -/
theorem map_isLocallySurjective (f : X → Y)
    (hf : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners n) ∞ f)
    (hs : Function.Surjective f) :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (map f hf.contMDiff).hom := by
  let U : X → TopologicalSpace.Opens Y := fun x =>
    ⟨(hf x).localInverse.source,(hf x).localInverse.open_source⟩
  have cover : ∀ y : Y, ∃ x, y ∈ U x := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,(hf x).localInverse_mem_source⟩
  have : Epi (map f hf.contMDiff) := {
    left_cancellation := by
      intro F u v h
      apply DisjointOpen.hom_ext U cover u v
      intro x
      let s : U x → X := fun y => (hf x).localInverse y.val
      have hsm : ContMDiff (modelWithCorners n) (modelWithCorners m) ∞ s := by
        intro y
        exact ((hf x).contMDiffOn_localInverse.contMDiffAt
          ((hf x).localInverse.open_source.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
      have he : map s hsm ≫ map f hf.contMDiff = DisjointOpen.inclusion U x := by
        rw [← map_comp]
        change map _ _ = map _ _
        congr 1
        funext y
        exact (hf x).localInverse_right_inv y.property
      have hh := congrArg (fun z => map s hsm ≫ z) h
      simpa only [← Category.assoc, he] using hh }
  exact (Sheaf.isLocallySurjective_iff_epi _).mpr inferInstance
end SquareKit.SmoothEtaleMaps
