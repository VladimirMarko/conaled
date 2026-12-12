import SquareKit.Internal.Cubical.SmoothAlongPull
import SquareKit.Internal.Cubical.SmoothInversePull
import SquareKit.Internal.Cubical.SmoothReflectedPath

/-! Compare the trees of paths to paths in the trees, at two prescribed endpoints. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical.Along
open CategoryTheory Limits IndexedTree Mixed
universe u
variable {X W D : Ordinary.{u}} {p : X ⟶ W} {w : D ⟶ W}
    {a : Bool → (D ⟶ X)} (e : Along p w a)

include e in
theorem boxed : Along (baseMap p) w (fun i => a i ≫ includeLeaf p) :=
  ⟨fun i => by rw [Category.assoc, leaf_over, e.over]⟩

structure Comparison where
  forward : trees e.display ⟶ e.boxed.total
  inverse : VerticalInverse (baseMap e.display) e.boxed.display forward
  action : e.boxed.line (includeLeaf e.display ≫ forward) = (e.line (𝟙 _)).post (includeLeaf p)

section Sections
variable {X W : Ordinary.{u+1}} {p : X ⟶ W} {a : Bool → (W ⟶ X)} (e : Along p (𝟙 W) a)
    {F : Composition p} (hF : F.Lawful) (hp : SmallFibers.{u+1, u} p)

private theorem based_change :
    ∃ f : e.total ⟶ Based.paths (e.over true),
      IsPullback f e.display (Based.display (e.over true)) (a false) ∧
      (Based.family (e.over true)).line f = e.line (𝟙 _) := by
  exact e.change (Based.family (e.over true)) (IsPullback.of_horiz_isIso
    (show CommSq (𝟙 X) p p (𝟙 W) from ⟨by simp⟩)) (i := a false) (by
      intro i
      cases i
      · rfl
      · change _ = a false ≫ p ≫ a true
        rw [← Category.assoc, e.over, Category.id_comp, Category.comp_id])

include hF hp in
theorem compare_sections : Nonempty (Comparison e) := by
  have h := e.over true
  let d := (reflect_display p ((Based.family h).small hp) ((Based.family h).lawful hF)).choose
  obtain ⟨f, _, _, l, ⟨v⟩⟩ := Based.comparison h hF d
  obtain ⟨t, j, k⟩ := based_change e
  obtain ⟨s, b, c⟩ := based_change e.boxed
  have z := (mapTrees_pullback j).paste_horiz d.unit_square
  obtain ⟨g, r, o⟩ := VerticalInverse.restrict_exists z b v
  refine ⟨⟨g, r, ?_⟩⟩
  have u := congrArg (includeLeaf e.display ≫ ·) o.forward
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, mapTrees_leaf, Category.assoc,
    Category.assoc t] at u
  have v' := congrArg (Based.family (Based.lifted h) |>.line) u
  change (Based.family (Based.lifted h)).line ((includeLeaf e.display ≫ g) ≫ s) =
    (Based.family (Based.lifted h)).line (t ≫ d.both ≫ f) at v'
  rw [Vertical.Along.line_pre _ s, c, Vertical.Along.line_pre _ _ t, l] at v'
  exact v'.trans (congrArg (fun L => Line.post L (includeLeaf p)) k)
end Sections
end SquareKit.Cubical.SmoothModes.Vertical.Along
