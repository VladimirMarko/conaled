import SquareKit.Internal.Cubical.SmoothReadSquare
import SquareKit.Internal.Cubical.SmoothVerticalAlong

/-! The internal display of a center and a path from it to every element. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ContractionSpace
open CategoryTheory Limits IndexedTree SectionSpace
universe u
section
variable {M W : Ordinary.{u}} (p : M ⟶ W)

abbrev first := pullback.fst p p
abbrev second := pullback.snd p p
abbrev ends : Bool → (pullback p p ⟶ M) := Bool.rec (first p) (second p)
theorem family : Vertical.Along p (second p ≫ p) (ends p) where
  over i := by cases i; exact pullback.condition; rfl

abbrev display := SectionSpace.display (first p) (𝟙 _) (family p).display
abbrev total := (space (first p) (𝟙 _) (family p).display).left
abbrev projection := display p ≫ p

end

variable {M N W V : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {g : M ⟶ N} {i : W ⟶ V} (e : IsPullback g p q i)
    {c : W ⟶ M} (hc : c ≫ p = 𝟙 _)

def relativePair (e : IsPullback g p q i) (hc : c ≫ p = 𝟙 _) :=
  pullback.lift (p ≫ c ≫ g) g (show (p ≫ c ≫ g) ≫ q = g ≫ q by
    rw [Category.assoc, Category.assoc, e.w, ← Category.assoc c, hc, Category.id_comp])

include e hc in
theorem relative_square : IsPullback p (relativePair e hc) (c ≫ g) (first q) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback q q)
  rw [pullback.lift_snd, Category.assoc, e.w, ← Category.assoc, hc, Category.id_comp]
  exact e.flip

include e hc in
theorem relative (K : Line M M) (k : K.Above p (Line.const p))
    (s : K.atEnd false = p ≫ c) (t : K.atEnd true = 𝟙 _) :
    ∃ (z : W ⟶ total q) (h : z ≫ display q = c ≫ g),
      z ≫ projection q = i ∧
      (family q).line (atSquare (relative_square e hc) z h) = K.post g := by
  have a : relativePair e hc ≫ second q = g := pullback.lift_snd _ _ _
  have b : relativePair e hc ≫ first q = p ≫ c ≫ g := pullback.lift_fst _ _ _
  obtain ⟨v, l, u⟩ := (family q).line_exists (relativePair e hc) (K.post g)
    (by
      rw [← Category.assoc, a, e.w]
      intro X I x j
      exact (congrArg (fun f => atLabel f (K.val x j)) e.w).trans
        (congrArg (atLabel i) (k x j)))
    (by
      intro j
      change K.atEnd j ≫ g = _
      cases j
      · rw [s, Category.assoc]; exact b.symm
      · rw [t, Category.id_comp]; exact a.symm)
  obtain ⟨z, h, r⟩ := atSquare_exists (relative_square e hc) (i := 𝟙 _) v (l.trans (Category.comp_id _).symm)
  exact ⟨z, h,
    by rw [projection, ← Category.assoc, h, Category.assoc, e.w, ← Category.assoc, hc, Category.id_comp],
    by rw [r, u]⟩
end SquareKit.Cubical.SmoothModes.ContractionSpace
