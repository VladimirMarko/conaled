import SquareKit.Internal.Cubical.SmoothPatchSize
import SquareKit.Internal.Cubical.SmoothUnitInputs
import SquareKit.Internal.Cubical.SmoothFilledUniverse
import SquareKit.Internal.Cubical.SmoothSumComposition

/-! Relative size of a coherent patch, also when the cover varies. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.SmallFibers
open CategoryTheory IndexedTree
universe u v
variable {M W : Ordinary.{u}} {p : M ⟶ W}

theorem covers (W : Ordinary.{u}) : SmallFibers.{u, v} (Covered.forget W) := by
  intro X I w
  refine small_of_injective (f := fun x : {x : Covered W X I // x.val = w} => x.val.sieve) ?_
  intro x y h
  exact Subtype.ext (Covered.ext h (x.property.trans y.property.symm))

theorem retain (h : SmallFibers.{u, v} p) : SmallFibers.{u, v} (PatchInput.retain p) :=
  pull (induced (𝟙 W) h) (PatchInput.unit_square (𝟙 W) p)

theorem projection (h : SmallFibers.{u, v} p) : SmallFibers.{u, v} (PatchInput.projection p) :=
  comp (retain h) (covers W)
end SquareKit.Cubical.SmoothModes.SmallFibers
