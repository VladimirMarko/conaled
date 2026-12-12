import SquareKit.Internal.Cubical.SmoothReflectEnds

/-! The comparison for total path spaces can cover a prescribed change of parameter.
The inverse laws are over the original context. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Vertical
universe u

def VerticalInverse.total {A B W D : Ordinary.{u}} {p : A ⟶ D} {q : B ⟶ D} {f : A ⟶ B}
    (v : VerticalInverse p q f) (w : D ⟶ W) : VerticalInverse (p ≫ w) (q ≫ w) f :=
  ⟨by rw [← Category.assoc, v.over], v.inv, by rw [← Category.assoc, v.inv_over],
    v.left, fun x z => congrArg (atLabel w) (v.left_over x z), v.left_start, v.left_finish,
    v.right, fun x z => congrArg (atLabel w) (v.right_over x z), v.right_start, v.right_finish⟩

variable {A W D E : Ordinary.{u}} {p : A ⟶ W} {w : D ⟶ W} {y : E ⟶ W}
    {a : Bool → (D ⟶ A)} {b : Bool → (E ⟶ trees p)} {i : D ⟶ E}
    (d : Along p w a) (t : Along (baseMap p) y b)
    (hi : i ≫ y = w) (ha : ∀ j, a j ≫ includeLeaf p = i ≫ b j)

include hi ha in
theorem Vertical.Along.reflect_total {F : Composition p} {G : Composition w}
    (hF : F.Lawful) (hG : G.Lawful) (Q : LocalOperations y) (I : LocalLifting i)
    (r : trees (d.display ≫ w) ⟶ E) (hr : r ≫ y = baseMap (d.display ≫ w))
    (l : includeLeaf (d.display ≫ w) ≫ r = d.display ≫ i) :
    ∃ f : trees (d.display ≫ w) ⟶ t.total,
      Nonempty (VerticalInverse (baseMap (d.display ≫ w)) (t.display ≫ y) f) ∧
      f ≫ t.display = r ∧
      t.line (includeLeaf (d.display ≫ w) ≫ f) = (d.line (𝟙 _)).post (includeLeaf p) := by
  obtain ⟨c⟩ := reflected_exists
    (Composition.pull_lawful hF (IsPullback.of_hasPullback p w)) d.section_right
  obtain ⟨j, h, u⟩ := d.reflected_square t hi ha c
  let T := (LocalOperations.trees hF).paths t
  let P := LocalOperations.trees (Composition.total_lawful (d.lawful hF) hG)
  have e : (includeLeaf d.display ≫ c.forward ≫ j) ≫ t.display =
      includeLeaf (d.display ≫ w) ≫ r := by
    rw [l, Category.assoc, Category.assoc, h.w, ← Category.assoc c.forward, c.inverse.over,
      ← Category.assoc, leaf_over]
  obtain ⟨f, m, n⟩ := LocalLifting.lift (LocalLifting.leaf _) T.patch T.lawful _ _ e
  refine ⟨f, ?_, n, by rw [m, u]⟩
  have z : j ≫ t.display ≫ y = proj _ (leafEnds _ d.sectionAt) ≫ w := by
    rw [← Category.assoc, h.w, Category.assoc, hi]
  exact LocalLifting.bridge (LocalLifting.leaf _) (LocalLifting.leaf _)
    (LocalLifting.base_change I h T.lawful) (c.inverse.total w) P (Q.sum T)
    z (by rw [← Category.assoc, n, hr]) m
end SquareKit.Cubical.SmoothModes
