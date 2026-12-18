import SquareKit.Internal.GeometricMorphism
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! Adjunctions of continuous site functors yield geometric morphisms.
Both sheaf functors are computed by precomposition. -/
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory Limits
universe u v u' v' w
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [G.IsContinuous K J]

/-- Limits are computed in presheaves and precomposition is pointwise. -/
theorem precomposition_preserves (F : C ⥤ D) [F.IsContinuous J K] :
    PreservesFiniteLimits (F.sheafPushforwardContinuous (Type w) J K) := by
  constructor
  intro A inst fin
  have : PreservesLimitsOfShape A
      (F.sheafPushforwardContinuous (Type w) J K ⋙ sheafToPresheaf J (Type w)) :=
    preservesLimitsOfShape_of_natIso (F.sheafPushforwardContinuousCompSheafToPresheafIso
      (Type w) J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J (Type w))

noncomputable def ofContinuousAdjunction (adj : F ⊣ G) :
    GeometricMorphism (Sheaf J (Type w)) (Sheaf K (Type w)) where
  inverseImage := F.sheafPushforwardContinuous _ J K
  directImage := G.sheafPushforwardContinuous _ K J
  adjunction := adj.sheafPushforwardContinuous J K
  preservesFiniteLimits := precomposition_preserves J K F

end SquareKit.Internal.GeometricMorphism
