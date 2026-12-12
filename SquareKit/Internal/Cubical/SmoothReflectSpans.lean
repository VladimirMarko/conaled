import SquareKit.Internal.Cubical.SmoothReflectTotal

/-! Homotopy pullbacks in a slice. The projection to the pair of reflected
objects is fixed, and the comparison acts on the full connecting path. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Span
open CategoryTheory Limits Vertical ProductReflection
open IndexedTree hiding display
universe u
variable {X Y A W : Ordinary.{u}} {p : X ⟶ W} {q : Y ⟶ W} {r : A ⟶ W}
    {f : X ⟶ A} {g : Y ⟶ A} (h : f ≫ r = p) (k : g ≫ r = q)

include h k in
theorem ends : Along r (display p q) (fun j => if j then pullback.snd p q ≫ g else
    pullback.fst p q ≫ f) := by
  constructor
  intro j
  cases j
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k).trans pullback.condition.symm)

def reflectLeg := mapTrees (h.trans (Category.comp_id _).symm)

theorem reflect_over : reflectLeg h ≫ baseMap r = baseMap p :=
  (mapTrees_base _).trans (Category.comp_id _)

abbrev reflected := ends (reflect_over h) (reflect_over k)
abbrev total := (ends h k).display ≫ display p q

def projections :=
  mapTrees (show (ends h k).display ≫ display p q = total h k ≫ 𝟙 _ from
    (Category.comp_id _).symm) ≫ compare p q

theorem equivalence {F : Composition p} {G : Composition q} {R : Composition r}
    (hF : F.Lawful) (hG : G.Lawful) (hR : R.Lawful) :
    ∃ m : trees (total h k) ⟶ (reflected h k).total,
      Nonempty (VerticalInverse (baseMap (total h k))
        (total (reflect_over h) (reflect_over k)) m) ∧
      m ≫ (reflected h k).display = projections h k ∧
      (reflected h k).line (includeLeaf (total h k) ≫ m) =
        ((ends h k).line (𝟙 _)).post (includeLeaf r) := by
  have l : pair p q ≫ display (baseMap p) (baseMap q) = display p q := by
    simp [display, ← Category.assoc]
    rw [Category.assoc, leaf_over]
  refine (ends h k).reflect_total (reflected h k) l ?_ hR
    (Composition.total_lawful (Composition.pull_lawful hG (IsPullback.of_hasPullback p q).flip) hF)
    (operations (LocalOperations.trees hF) (LocalOperations.trees hG))
    (pair_lifting hF hG) _ ?_ ?_
  · intro j
    cases j <;> simp [reflectLeg, ← Category.assoc] <;> rw [Category.assoc, Category.assoc, mapTrees_leaf]
  · unfold projections
    rw [Category.assoc, compare_over, mapTrees_base, Category.comp_id]
  · unfold projections
    rw [← Category.assoc, mapTrees_leaf, Category.assoc, compare_leaf]
end SquareKit.Cubical.SmoothModes.Span
