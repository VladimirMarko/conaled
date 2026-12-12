import SquareKit.Internal.Cubical.SmoothPointRecovery
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! The two maps and relative recovery for any local motive over trees. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K : Context.{u}} {A D : Ordinary.{u}} {f : A ⟶ δ K} {r : D ⟶ trees f}
    (Q : LocalOperations r)

def restrict (f : A ⟶ δ K) (r : D ⟶ trees f) := pointMap (restrictSections f r)
def extend := pointMap (extendSections Q.patch Q.lawful)

theorem beta : extend Q ≫ restrict f r = 𝟙 _ :=
  congrArg pointMap (extendSections_restrictSections Q.patch Q.lawful)

abbrev trace := recoveryTrace Q.patch Q.lawful

theorem zero : endpointSub _ false ≫ recovery (trace Q) = (restrict f r ≫ extend Q).left :=
  recovery_zero _ _ _ (recoveryTrace_zero Q.patch Q.lawful)

theorem one : endpointSub _ true ≫ recovery (trace Q) = 𝟙 _ :=
  recovery_one _ (recoveryTrace_one Q.patch Q.lawful)

theorem relative : recovery (trace Q) ≫ (restrict f r).left =
    projection (interval _) ≫ (restrict f r).left :=
  recovery_relative _ _ (recoveryTrace_relative Q.patch Q.lawful)
end SquareKit.Cubical.SmoothModes.Mapping
