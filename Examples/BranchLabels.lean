import Applications.Orbifolds.BranchLabels
import Examples.ProperLocalBranches

/-! The finite labels retain ineffective loops and allow empty endpoint fibers. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff
open TopologicalSpace Orbifolds.LocalBranches
namespace Examples.BranchLabels

namespace Ineffective
open Orbifolds.FiniteActionPresentation
open scoped Orbifolds.FiniteActionPresentation
abbrev S3 := Examples.FiniteActionPresentation.Trivial.S3
local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : MulAction S3 ℝ := Examples.FiniteActionPresentation.Trivial.action S3

/-- Every constructed diagram distinguishes ineffective labels in the actual endpoint fiber. -/
theorem distinct {U V : Opens ℝ} {J : Type*}
    (D : Diagram (arrowModel 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (source (G := S3) (M := ℝ)) target U V J)
    (x : ℝ) (hx : x ∈ U) (hy : x ∈ V) :
    (D.labels ⟨x,hx⟩ ⟨x,hy⟩ ⟨(Examples.FiniteActionPresentation.Trivial.swap01,x),rfl,rfl⟩).val ≠
      (D.labels ⟨x,hx⟩ ⟨x,hy⟩ ⟨(1,x),rfl,rfl⟩).val := by
  intro h
  have ha := congrArg Subtype.val ((D.labels ⟨x,hx⟩ ⟨x,hy⟩).injective (Subtype.ext h))
  exact (Examples.FiniteActionPresentation.Trivial.ineffective_noncompact x).2.2 ha

end Ineffective

example {U V : Opens ℝ} (x : U) (y : V) (h : x.val ≠ y.val) :
    ¬ (ProperLocalBranches.unitDiagram 𝓘(ℝ, ℝ) U V).reaches x y () := by
  intro hy
  exact (ProperLocalBranches.diagonal_fiber_empty _ _ h).false
    (((ProperLocalBranches.unitDiagram 𝓘(ℝ, ℝ) U V).labels x y).symm ⟨(), hy⟩)

open Orbifolds.QuarterTurn Orbifolds.QuarterTurn.DiskPresentation

example (x y : Disk) :
    Finite {a : Arrow // source a = x ∧ target a = y} ∧
    ∃ U V : Opens Disk, x ∈ U ∧ y ∈ V ∧
      ∃ D : Diagram arrowModel 𝓘(ℝ, ℂ) source target U V
        {a : Arrow // source a = x ∧ target a = y}, Nonempty (Bisections D 𝓘(ℝ, ℂ)) :=
  compact_bisections source_etale target_etale
    (fun _ h => anchor_proper.isCompact_preimage h) x y

end Examples.BranchLabels
