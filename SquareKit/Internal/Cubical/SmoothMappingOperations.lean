import SquareKit.Internal.Cubical.SmoothMappingCompute
import SquareKit.Internal.Cubical.SmoothDescendedTriangle

/-! Native fillings and recovery on the two representing objects. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K B : Context.{u}} {C : Ordinary.{u}} (p : B ⟶ K) {q : C ⟶ δ K}
    (Q : LocalOperations q) {F : Composition (delta p)} (hF : F.Lawful)

abbrev motiveOps := Q.pull (IsPullback.of_hasPullback q (projectionMap p))
abbrev sourceOps := (motiveOps p Q).product (𝟙 _) (imageOps hF).lawful
abbrev targetOps := (motiveOps p Q).product (includeLeaf (delta p)) hF

abbrev sourceStages := (sourceOps p Q hF).comp.toStages (sourceOps p Q hF).lawful
abbrev targetStages := (targetOps p Q hF).comp.toStages (targetOps p Q hF).lawful

abbrev backward := extend (motiveOps p Q)
abbrev homotopy := recovery (trace (motiveOps p Q))

theorem comparison :
    backward p Q ≫ forward p q = 𝟙 _ ∧
    endpointSub _ false ≫ homotopy p Q = (forward p q ≫ backward p Q).left ∧
    endpointSub _ true ≫ homotopy p Q = 𝟙 _ ∧
    homotopy p Q ≫ (sections p q).hom = projection (interval _) ≫ (sections p q).hom ∧
    homotopy p Q ≫ (forward p q).left = projection (interval _) ≫ (forward p q).left :=
  ⟨beta (motiveOps p Q), zero (motiveOps p Q), one (motiveOps p Q),
    recovery_over (trace (motiveOps p Q)), relative (motiveOps p Q)⟩
end SquareKit.Cubical.SmoothModes.Mapping
