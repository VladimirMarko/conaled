import SquareKit.Internal.Cubical.SmoothVerticalAlong

/-! Present a homotopy fiber as a dependent sum with a vertical path witness. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.DisplayedFiber
open CategoryTheory Limits IndexedTree
universe u
variable {W T A P : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A} (h : e ≫ a = t)

abbrev ends (t : T ⟶ W) (a : A ⟶ W) (e : T ⟶ A) : Bool → (pullback t a ⟶ A) :=
  Bool.rec (pullback.fst t a ≫ e) (pullback.snd t a)

include h in
theorem family : Vertical.Along a (pullback.snd t a ≫ a) (ends t a e) where
  over i := by
    cases i
    · change (pullback.fst t a ≫ e) ≫ a = _
      rw [Category.assoc, h, pullback.condition]
    · rfl
abbrev total := (family h).total
abbrev source := (family h).display ≫ pullback.fst t a
abbrev target := (family h).display ≫ pullback.snd t a
abbrev witness := (family h).line (𝟙 _)

theorem start : (witness h).atEnd false = source h ≫ e := by
  rw [witness, Vertical.Along.line_end, Category.id_comp, source, Category.assoc]
theorem finish : (witness h).atEnd true = target h :=
  ((family h).line_end _ true).trans (congrArg (· ≫ pullback.snd t a) (Category.id_comp _))

theorem ext {z w : P ⟶ total h} (l : z ≫ source h = w ≫ source h)
    (r : z ≫ target h = w ≫ target h) (k : (family h).line z = (family h).line w) : z = w :=
  (family h).line_ext (pullback.hom_ext (by rw [Category.assoc, Category.assoc]; exact l)
    (by rw [Category.assoc, Category.assoc]; exact r)) k

theorem realize (x : P ⟶ T) (b : P ⟶ A) (K : Line P A)
    (u : K.Above a (Line.const (b ≫ a))) (s : K.atEnd false = x ≫ e) (r : K.atEnd true = b) :
    ∃ z : P ⟶ total h, z ≫ source h = x ∧ z ≫ target h = b ∧ (family h).line z = K := by
  have w : x ≫ t = b ≫ a := by
    rw [← h, ← Category.assoc, ← s]
    exact Line.Above.atEnd u false
  let m := pullback.lift x b w
  have l : m ≫ pullback.fst _ _ = x := pullback.lift_fst _ _ _
  have j : m ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  obtain ⟨z, k, d⟩ := (family h).line_exists m K (by rw [← Category.assoc, j]; exact u) (by
    intro i
    cases i
    · change _ = m ≫ pullback.fst _ _ ≫ e
      rw [← Category.assoc, l, s]
    · exact r.trans j.symm)
  exact ⟨z, by rw [source, ← Category.assoc, k, l], by rw [target, ← Category.assoc, k, j], d⟩
end SquareKit.Cubical.SmoothModes.DisplayedFiber
