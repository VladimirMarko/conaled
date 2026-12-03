import SquareKit.SmoothEtaleMaps

/-! Swapping actual étale pullbacks compares their independently constructed atlases. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtalePullback
open ManifoldRealization
open scoped Manifold ContDiff
variable {m n p : ℕ} {M N B : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]
  [TopologicalSpace B] [ChartedSpace (Space p) B] [IsManifold (modelWithCorners p) ∞ B]
  {f : M → B} {g : N → B}
  (hf : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners p) ∞ f)
  (hg : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners p) ∞ g)

/-- Actual coordinate swap is smooth between the two normalized atlases. -/
def swapDiffeomorph : Diffeomorph (modelWithCorners m) (modelWithCorners n)
    (Model hf.contMDiff hg) (Model hg.contMDiff hf) ∞ where
  toFun q := ⟨q.val.swap, q.property.symm⟩
  invFun q := ⟨q.val.swap, q.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (sheets hg.contMDiff hf).smooth_of_proj _ (by
    change Continuous (fun q : Model hf.contMDiff hg => (⟨q.val.swap,q.property.symm⟩ : Model hg.contMDiff hf))
    fun_prop)
    (model_second_smooth hf.contMDiff hg)
  contMDiff_invFun := (sheets hf.contMDiff hg).smooth_of_proj _ (by
    change Continuous (fun q : Model hg.contMDiff hf => (⟨q.val.swap,q.property.symm⟩ : Model hf.contMDiff hg))
    fun_prop)
    (model_second_smooth hg.contMDiff hf)

/-- The second projection is étale as well, with its actual target dimension. -/
theorem model_second_localDiffeomorph :
    IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners n) ∞
      (fun q : Model hf.contMDiff hg => q.val.2) := by
  intro q
  exact ((swapDiffeomorph hf hg).isLocalDiffeomorph q).comp (modelWithCorners n) N
    (model_first_localDiffeomorph hg.contMDiff hf (swapDiffeomorph hf hg q))

end SquareKit.SmoothEtalePullback
