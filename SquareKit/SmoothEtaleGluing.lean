import Mathlib.Topology.Gluing
import Mathlib.Topology.IsLocalHomeomorph
import SquareKit.SmoothProjectionDiffeomorph

/-! Smooth structures on topological gluings with compatible local étale projections.
The topology is Mathlib’s actual glued topology; no separation or nonemptiness is assumed. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Topology Set
namespace SquareKit.SmoothEtaleGluing
variable (D : TopCat.GlueData.{0}) {B : Type} [TopologicalSpace B]
variable (p : ∀ i, D.U i ⟶ TopCat.of B)
variable (compatible : ∀ i j, D.f i j ≫ p i = D.t i j ≫ D.f j i ≫ p j)

def projection : D.toGlueData.glued ⟶ TopCat.of B :=
  Multicoequalizer.desc _ _ p (by rintro ⟨i,j⟩; exact compatible i j)

@[simp] theorem inclusion_projection (i : D.J) :
    D.toGlueData.ι i ≫ projection D p compatible = p i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- Surjectivity is exactly coverage by the local projections; the index may be empty. -/
theorem projection_surjective_iff : Function.Surjective (projection D p compatible) ↔
    ∀ b : B, ∃ i, ∃ x : D.U i, p i x = b := by
  constructor
  · intro h b
    obtain ⟨z,hz⟩ := h b
    obtain ⟨i,x,rfl⟩ := D.ι_jointly_surjective z
    refine ⟨i,x,?_⟩
    exact (congrArg (fun (f : D.U i ⟶ TopCat.of B) => f x)
      (inclusion_projection D p compatible i)).symm.trans hz
  · intro h b
    obtain ⟨i,x,hx⟩ := h b
    refine ⟨D.toGlueData.ι i x,?_⟩
    exact (congrArg (fun (f : D.U i ⟶ TopCat.of B) => f x)
      (inclusion_projection D p compatible i)).trans hx

theorem projection_isLocalHomeomorph (hp : ∀ i, IsLocalHomeomorph (p i)) :
    IsLocalHomeomorph (projection D p compatible) := by
  intro z
  obtain ⟨i,x,rfl⟩ := D.ι_jointly_surjective z
  have h : IsLocalHomeomorph ((projection D p compatible) ∘ D.toGlueData.ι i) := by
    have he : (projection D p compatible) ∘ D.toGlueData.ι i = p i :=
      congrArg (fun (f : D.U i ⟶ TopCat.of B) => (f : D.U i → B)) (inclusion_projection D p compatible i)
    rw [he]
    exact hp i
  exact h.isLocalHomeomorphOn.of_comp_right
    (D.ι_isOpenEmbedding i).isLocalHomeomorph.isLocalHomeomorphOn
    _ ⟨x, Set.mem_univ x, rfl⟩

def projectionSheets (hp : ∀ i, IsLocalHomeomorph (p i)) :
    SmoothLocalHomeomorph.ProjectionSheets (projection D p compatible) where
  sheet z := Classical.choose (projection_isLocalHomeomorph D p compatible hp z)
  mem_source z := (Classical.choose_spec (projection_isLocalHomeomorph D p compatible hp z)).1
  projection z := (Classical.choose_spec (projection_isLocalHomeomorph D p compatible hp z)).2.symm
end SquareKit.SmoothEtaleGluing

namespace SquareKit.SmoothEtaleGluing
open ManifoldRealization
open scoped Manifold ContDiff
variable (D : TopCat.GlueData.{0}) {B : Type} [TopologicalSpace B]
variable (p : ∀ i, D.U i ⟶ TopCat.of B)
variable (compatible : ∀ i j, D.f i j ≫ p i = D.t i j ≫ D.f j i ≫ p j)
variable (hp : ∀ i, IsLocalHomeomorph (p i))
variable {n : ℕ} [ChartedSpace (Space n) B] [IsManifold (modelWithCorners n) ∞ B]

@[instance_reducible]
def chartedSpace : ChartedSpace (Space n) D.toGlueData.glued :=
  (projectionSheets D p compatible hp).chartedSpace

theorem isManifold :
    letI := chartedSpace D p compatible hp (n := n)
    IsManifold (modelWithCorners n) ∞ D.toGlueData.glued :=
  (projectionSheets D p compatible hp).isManifold

/-- The descended projection has smooth local inverses for the induced atlas. -/
theorem projection_localDiffeomorph :
    letI := chartedSpace D p compatible hp (n := n)
    IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞
      (projection D p compatible) :=
  (projectionSheets D p compatible hp).localDiffeomorph

theorem smooth_iff_projection {k : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Space k) N] (f : N → D.toGlueData.glued) :
    letI := chartedSpace D p compatible hp (n := n)
    ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ f ↔
      Continuous f ∧ ContMDiff (modelWithCorners k) (modelWithCorners n) ∞
        ((projection D p compatible) ∘ f) :=
  (projectionSheets D p compatible hp).smooth_iff_proj f
end SquareKit.SmoothEtaleGluing
