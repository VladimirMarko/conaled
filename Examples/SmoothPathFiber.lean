import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothFiberContraction

/-! Test the witness on a path varying in the interval coordinate. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothPathFiber
open CategoryTheory SquareKit.Cubical SquareKit.Cubical.SmoothModes SectionSpace
open SmoothIndexedTree
universe u
variable {W : Ordinary.{u}} {S : Over W}

def generic (S : Over W) : S ⟶ fiber (𝟙 (cylinderOver S)) :=
  (fiberEquiv _ _).symm ⟨(endpoint S false,𝟙 _), rfl⟩

theorem generic_path (S : Over W) :
    under (generic S) ≫ path (𝟙 (cylinderOver S)) = 𝟙 _ := by
  rw [path, ← trace_pre]
  exact congrArg (fun z => z.val.2)
    ((fiberEquiv (𝟙 (cylinderOver S)) S).apply_symm_apply ⟨(endpoint S false,𝟙 _), rfl⟩)

theorem generic_suffix (S : Over W) :
    trace _ _ (under (generic S) ≫ suffix (𝟙 (cylinderOver S))) = connection S := by
  rw [trace_pre, suffix, Equiv.apply_symm_apply]
  have e : under (under (generic S)) ≫ connection _ = connection S ≫ under (generic S) := rfl
  rw [← Category.assoc, e, Category.assoc, generic_path, Category.comp_id]

theorem generic_read (s t : Chain.Weight one) :
    let S := Over.mk (𝟙 flags)
    let v := trace _ _ (under (generic S) ≫ suffix (𝟙 (cylinderOver S)))
    (atLabel v.left (X := zero) (I := one) ⟨⟨true,rfl,s⟩,rfl,t⟩).r = Cube.join s t := by
  dsimp only
  rw [generic_suffix]
  rfl
end Examples.SmoothPathFiber
