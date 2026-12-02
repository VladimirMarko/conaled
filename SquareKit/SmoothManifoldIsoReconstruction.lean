import SquareKit.SmoothManifoldFullFaithfulness
import SquareKit.SmoothManifoldDiffeomorph
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Sheaf isomorphisms between realized manifolds reconstruct both smooth inverses. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.ManifoldRealization
open CategoryTheory
open scoped Manifold ContDiff
variable {m n : ℕ} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]

/-- Both inverse laws follow from full faithfulness, not just real-point bijectivity. -/
def reconstructIso (e : object m M ≅ object n N) :
    Diffeomorph (modelWithCorners m) (modelWithCorners n) M N ∞ where
  toFun := reconstruct e.hom
  invFun := reconstruct e.inv
  left_inv x := by
    have h := reconstruct_comp e.hom e.inv
    rw [e.hom_inv_id, reconstruct_id] at h
    exact (congrFun h x).symm
  right_inv x := by
    have h := reconstruct_comp e.inv e.hom
    rw [e.inv_hom_id, reconstruct_id] at h
    exact (congrFun h x).symm
  contMDiff_toFun := reconstruct_smooth e.hom
  contMDiff_invFun := reconstruct_smooth e.inv

@[simp] theorem diffeomorphIso_reconstructIso (e : object m M ≅ object n N) :
    diffeomorphIso (reconstructIso e) = e := by
  apply Iso.ext
  exact map_reconstruct e.hom

variable {X Y Z : Sheaf SmoothOpenSite.topology Type}
  {a : object m M ⟶ X} {b : object m M ⟶ Y}
  {c : object n N ⟶ X} {d : object n N ⟶ Y}
  {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Two actual represented pullbacks determine their smooth overlap connector. -/
def pullbackDiffeomorph (hM : IsPullback a b f g) (hN : IsPullback c d f g) :
    Diffeomorph (modelWithCorners m) (modelWithCorners n) M N ∞ :=
  reconstructIso (hM.isoPullback ≪≫ hN.isoPullback.symm)

theorem pullbackDiffeomorph_first (hM : IsPullback a b f g) (hN : IsPullback c d f g) :
    (diffeomorphIso (pullbackDiffeomorph hM hN)).hom ≫ c = a := by
  rw [pullbackDiffeomorph, diffeomorphIso_reconstructIso]
  conv_lhs => rhs; rw [← hN.isoPullback_hom_fst]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact hM.isoPullback_hom_fst

theorem pullbackDiffeomorph_second (hM : IsPullback a b f g) (hN : IsPullback c d f g) :
    (diffeomorphIso (pullbackDiffeomorph hM hN)).hom ≫ d = b := by
  rw [pullbackDiffeomorph, diffeomorphIso_reconstructIso]
  conv_lhs => rhs; rw [← hN.isoPullback_hom_snd]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact hM.isoPullback_hom_snd

end SquareKit.ManifoldRealization
