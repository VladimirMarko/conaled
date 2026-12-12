import SquareKit.Internal.Cubical.SmoothInversePull

/-! Uniqueness and pasting for the restriction of a fixed inverse. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.VerticalInverse.Restricts
open CategoryTheory Limits IndexedTree
universe u
variable {A B W X Y V C D U : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {a : X ⟶ A} {b : Y ⟶ B} {σ : V ⟶ W} (h : IsPullback a r p σ) (k : IsPullback b s q σ)
    {f : A ⟶ B} {g : X ⟶ Y} {v : VerticalInverse p q f} {w : VerticalInverse r s g}
    {p' : C ⟶ U} {q' : D ⟶ U} {f' : C ⟶ D} {u : VerticalInverse p' q' f'}
    {c : C ⟶ X} {d : D ⟶ Y}

theorem identity (v : VerticalInverse p q f) : v.Restricts v (𝟙 A) (𝟙 B) :=
  ⟨by simp, by simp, rfl, rfl⟩

theorem paste (l : v.Restricts w a b) (m : w.Restricts u c d) :
    v.Restricts u (c ≫ a) (d ≫ b) where
  forward := by rw [← Category.assoc, m.forward, Category.assoc, l.forward, Category.assoc]
  backward := by rw [← Category.assoc, m.backward, Category.assoc, l.backward, Category.assoc]
  left := (congrArg (fun L => Line.post L a) m.left).trans
    (congrArg (fun L => Line.reindex L c) l.left)
  right := (congrArg (fun L => Line.post L b) m.right).trans
    (congrArg (fun L => Line.reindex L d) l.right)

include h in
theorem line_unique {L K : Line X X} (e : L.post a = K.post a)
    (l : L.Above r (Line.const r)) (t : K.Above r (Line.const r)) : L = K := by
  apply Line.ext
  intro Z I x j
  exact Types.ext_of_isPullback ((h.app Z).app I)
    (congrArg (fun J => Line.val J x j) e) ((l x j).trans (t x j).symm)

include h k in
theorem unique {g' : X ⟶ Y} {w' : VerticalInverse r s g'}
    (l : v.Restricts w a b) (m : v.Restricts w' a b) : g = g' ∧ HEq w w' := by
  have fwd := k.hom_ext (l.forward.trans m.forward.symm) (w.over.trans w'.over.symm)
  subst g'
  have back := h.hom_ext (l.backward.trans m.backward.symm) (w.inv_over.trans w'.inv_over.symm)
  have left := line_unique h (l.left.trans m.left.symm) w.left_over w'.left_over
  have right := line_unique k (l.right.trans m.right.symm) w.right_over w'.right_over
  cases w
  cases w'
  dsimp at back left right
  cases back
  cases left
  cases right
  exact ⟨rfl, HEq.rfl⟩
end SquareKit.Cubical.SmoothModes.VerticalInverse.Restricts
