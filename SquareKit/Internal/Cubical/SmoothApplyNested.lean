import SquareKit.Internal.Cubical.SmoothSectionCurry

/-! Evaluate a second block of dependent arguments at the result of the first. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits
universe u
variable {W A B C M X : Ordinary.{u}} (a : A ⟶ W) (b : B ⟶ A) (c : C ⟶ B) (r : M ⟶ C)

theorem applyThree_over (s : Sections (telescope a b c r)) (x : X ⟶ C) :
    applyThree a b c r s x ≫ r = x := by
  obtain ⟨z, rfl⟩ := (curryThree a b c r).surjective s
  rw [apply_three, Category.assoc, z.property, Category.comp_id]

def applyThreeAt {f : X ⟶ _} (x : X ⟶ C)
    (h : f ≫ telescope a b c r = ((x ≫ c) ≫ b) ≫ a) : X ⟶ M :=
  applyAt c r x (applyAt_over b _ (x ≫ c) (applyAt_over a _ ((x ≫ c) ≫ b) h))

theorem applyThreeAt_curry {f : X ⟶ _} (x : X ⟶ C)
    (h : f ≫ telescope a b c r = ((x ≫ c) ≫ b) ≫ a) (z : Sections r)
    (e : f = (((x ≫ c) ≫ b) ≫ a) ≫ (curryThree a b c r z).val) :
    applyThreeAt a b c r x h = x ≫ z.val := by
  subst f
  exact apply_three a b c r z x

variable {D E F : Ordinary.{u}} (d : D ⟶ C) (e : E ⟶ D) (f : F ⟶ E) (q : M ⟶ F)

def applySix (s : Sections (telescope a b c (telescope d e f q))) (x : X ⟶ F) :=
  applyThreeAt d e f q x (applyThree_over a b c (telescope d e f q) s (((x ≫ f) ≫ e) ≫ d))

theorem applySix_curry (z : Sections q) (x : X ⟶ F) :
    applySix a b c d e f q (curryThree a b c _ (curryThree d e f q z)) x = x ≫ z.val :=
  applyThreeAt_curry d e f q x _ z (apply_three a b c _ (curryThree d e f q z) _)

variable (m : M ⟶ D)

def applyFour (s : Sections (telescope a b c (productMap d m))) (x : X ⟶ D) :=
  applyAt d m x (applyThree_over a b c (productMap d m) s (x ≫ d))

theorem applyFour_curry (z : Sections m) (x : X ⟶ D) :
    applyFour a b c d m (curryThree a b c _ (currySection d m z)) x = x ≫ z.val :=
  applyAt_curry d m x _ z ((apply_three a b c _ (currySection d m z) _).trans (Category.assoc _ _ _))

end SquareKit.Cubical.SmoothModes.SectionSpace
