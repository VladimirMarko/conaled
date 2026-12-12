import SquareKit.Internal.Cubical.SmoothExtensionChange

/-! Restrict both maps and both comparison paths, preserving the action on leaves. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding
universe u
variable {Y X W B A V : Ordinary.{u+1}} {q : Y ⟶ X} {p : X ⟶ W} {b : B ⟶ A} {a : A ⟶ V}
    {m : A ⟶ X} {n : B ⟶ Y} {s : V ⟶ W}
    (d : Extension (includeLeaf p) (baseMap q))
    (h : IsPullback m a p s) (k : IsPullback n b q m)


abbrev left := mapTrees (k.paste_vert h).w
theorem relabel_change :
    left h k ≫ relabel p q = relabel a b ≫ mapTrees h.w := by
  unfold left relabel
  rw [← mapTrees_comp, ← mapTrees_comp]
  have e : n ≫ q = b ≫ m := k.w
  have z : s ≫ 𝟙 W = 𝟙 V ≫ s := by simp
  congr 1

theorem total_square :
    IsPullback (d.change h k) ((d.pre h k).display ≫ baseMap a) (d.display ≫ baseMap p) s :=
  (d.change_square h k).paste_vert (mapTrees_pullback h)

abbrev Compared (d : Extension (includeLeaf p) (baseMap q)) (f : trees (q ≫ p) ⟶ d.space) :=
  VerticalInverse (baseMap (q ≫ p)) (d.display ≫ baseMap p) f

variable {f : trees (q ≫ p) ⟶ d.space} (v : d.Compared f)
    (l : includeLeaf (q ≫ p) ≫ f = d.both) (r : f ≫ d.display = relabel p q)
include l r in
theorem comparison_pre :
    ∃ (g : trees (b ≫ a) ⟶ (d.pre h k).space) (w : (d.pre h k).Compared g),
      v.Restricts w (left h k) (d.change h k) ∧
      includeLeaf (b ≫ a) ≫ g = (d.pre h k).both ∧ g ≫ (d.pre h k).display = relabel a b := by
  obtain ⟨g, w, u⟩ := VerticalInverse.restrict_exists (mapTrees_pullback (k.paste_vert h))
    (d.total_square h k) v
  refine ⟨g, w, u, ?_, ?_⟩
  · apply (d.total_square h k).hom_ext
    · rw [Category.assoc, u.forward, ← Category.assoc, mapTrees_leaf, Category.assoc, l, both_change]
    · rw [Category.assoc, w.over, leaf_over, ← Category.assoc, both_over, Category.assoc, leaf_over]
  · apply (mapTrees_pullback h).hom_ext
    · rw [Category.assoc, ← (d.change_square h k).w, ← Category.assoc, u.forward, Category.assoc, r]
      exact relabel_change h k
    · rw [Category.assoc, w.over, relabel, mapTrees_base, Category.comp_id]
end SquareKit.Cubical.SmoothModes.Mixed.Extension
