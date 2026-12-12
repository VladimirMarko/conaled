import SquareKit.Internal.Cubical.SmoothPathPair

/-! Reindex a comparison chosen at a parameter object. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical.Along
open CategoryTheory Limits IndexedTree
universe u
variable {M N W V D E : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {x : D ⟶ W} {y : E ⟶ V} {a : Bool → (D ⟶ M)} {b : Bool → (E ⟶ N)}
    {d : Along p x a} {e : Along q y b}
    {m : M ⟶ N} {σ : W ⟶ V} {i : D ⟶ E} (h : IsPullback m p q σ)
    (k : ∀ j, a j ≫ m = i ≫ b j)

structure Change (d : Along p x a) (e : Along q y b) (m : M ⟶ N) (i : D ⟶ E) where
  map : d.total ⟶ e.total
  square : IsPullback map d.display e.display i
  action : e.line map = (d.line (𝟙 _)).post m

include h k in
theorem changes (d : Along p x a) (e : Along q y b) :
    Nonempty (Change d e m i) ∧ Nonempty (Change d.boxed e.boxed (mapTrees h.w) i) := by
  obtain ⟨f, r, t⟩ := d.change e h k
  obtain ⟨g, s, u⟩ := d.boxed.change e.boxed (mapTrees_pullback h) (i := i) (by
    intro j
    rw [Category.assoc, mapTrees_leaf, ← Category.assoc, k, Category.assoc])
  exact ⟨⟨⟨f, r, t⟩⟩, ⟨⟨g, s, u⟩⟩⟩

variable (l : Change d e m i) (r : Change d.boxed e.boxed (mapTrees h.w) i)

theorem Change.line_map {P : Ordinary.{u}} (l : Change d e m i) (z : P ⟶ d.total) :
    e.line (z ≫ l.map) = (d.line z).post m := by
  rw [line_pre, l.action]
  rfl

include h in
theorem Comparison.restrict_exists (c : Comparison e) :
    ∃ g : Comparison d, c.inverse.Restricts g.inverse (mapTrees l.square.w) r.map := by
  obtain ⟨f, v, o⟩ := VerticalInverse.restrict_exists (mapTrees_pullback l.square) r.square c.inverse
  refine ⟨⟨f, v, ?_⟩, o⟩
  have t : e.boxed.line ((includeLeaf d.display ≫ f) ≫ r.map) =
      e.boxed.line (l.map ≫ includeLeaf e.display ≫ c.forward) := by
    rw [Category.assoc, o.forward, ← Category.assoc, mapTrees_leaf, Category.assoc]
  rw [r.line_map, line_pre _ _ l.map, c.action] at t
  have a' : (d.boxed.line (includeLeaf d.display ≫ f)).post (mapTrees h.w) =
      ((d.line (𝟙 _)).post (includeLeaf p)).post (mapTrees h.w) := by
    rw [t]
    change (e.line l.map).post (includeLeaf q) = (d.line (𝟙 _)).post (includeLeaf p ≫ mapTrees h.w)
    rw [l.action, mapTrees_leaf]
    rfl
  apply Line.ext
  intro X I z j
  apply Types.ext_of_isPullback (((mapTrees_pullback h).app X).app I)
  · exact congrArg (fun L => Line.val L z j) a'
  · have w := d.boxed.line_above (includeLeaf d.display ≫ f) z j
    rw [Category.assoc, ← Category.assoc f, v.over, ← Category.assoc, leaf_over] at w
    exact w.trans (((congrArg (fun u => atLabel u ((d.line (𝟙 _)).val z j))
      (leaf_over p)).trans (d.line_above (𝟙 _) z j)).symm)

end SquareKit.Cubical.SmoothModes.Vertical.Along
