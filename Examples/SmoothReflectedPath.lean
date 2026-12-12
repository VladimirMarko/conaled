import SquareKit.Internal.Cubical.SmoothReflectedPath

/-! Evaluate the comparison on arbitrary parameterized paths, including
the constant path. Use the actual classified extension at the next level. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothReflectedPath
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Mixed Based
universe u
variable {X W P : Ordinary.{u+1}} {p : X ⟶ W} {y : W ⟶ X} (hy : y ≫ p = 𝟙 W)
    {F : Composition p} (hF : F.Lawful) (hp : SmallFibers.{u+1, u} p)

abbrev chosen := (reflect_display p ((family hy).small hp) ((family hy).lawful hF)).choose

theorem action (a : P ⟶ paths hy) :
    ∃ f : (chosen hy hF hp).space ⟶ paths (lifted hy),
      Nonempty (VerticalInverse (chosen hy hF hp).display (display (lifted hy)) f) ∧
      (family (lifted hy)).line (a ≫ (chosen hy hF hp).both ≫ f) =
        ((family hy).line a).post (includeLeaf p) ∧
      (family (lifted hy)).line (point hy (chosen hy hF hp) ≫ f) =
        Line.const (y ≫ includeLeaf p) := by
  obtain ⟨f, _, c, j, v⟩ := comparison hy hF (chosen hy hF hp)
  refine ⟨f, v, ?_, ?_⟩
  · rw [Vertical.Along.line_pre, j]
    rfl
  · rw [c, center_line]

end Examples.SmoothReflectedPath
