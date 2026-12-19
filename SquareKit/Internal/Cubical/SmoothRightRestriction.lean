import SquareKit.Internal.Cubical.SmoothInversePull

/-! Restrict a new right inverse homotopy, retaining the chosen
forward map, inverse map and left homotopy on the smaller display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.VerticalInverse
open CategoryTheory Limits IndexedTree
universe u
variable {A B W X Y V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {a : X ⟶ A} {b : Y ⟶ B} {σ : V ⟶ W} {f : A ⟶ B} {g : X ⟶ Y}
    {v : VerticalInverse p q f} {w : VerticalInverse r s g}

structure WithRight (v : VerticalInverse p q f) where
  laws : VerticalInverse p q f
  inv : laws.inv = v.inv
  left : laws.left = v.left

theorem WithRight.pull (R : WithRight v) (h : v.Restricts w a b) (k : IsPullback b s q σ) :
    ∃ L : WithRight w, R.laws.Restricts L.laws a b := by
  have e : (w.inv ≫ g) ≫ b = b ≫ R.laws.inv ≫ f := by
    rw [Category.assoc, h.forward, ← Category.assoc, h.backward, Category.assoc, R.inv]
  obtain ⟨K, d, o, i, t⟩ := pull_line k R.laws.right_over R.laws.right_start R.laws.right_finish
    e (by rw [Category.assoc, w.over, w.inv_over])
  let U : VerticalInverse r s g :=
    { w with right := K, right_over := o, right_start := i, right_finish := t }
  exact ⟨⟨U, rfl, rfl⟩, h.forward, h.backward.trans (congrArg (b ≫ ·) R.inv.symm),
    h.left.trans (congrArg (Line.reindex · a) R.left.symm), d⟩

end SquareKit.Cubical.SmoothModes.VerticalInverse
