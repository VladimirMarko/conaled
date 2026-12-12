import SquareKit.Internal.Cubical.SmoothReadSquare
import SquareKit.Internal.Cubical.SmoothGenericBox

/-! The context of a first code and a second code depending on its argument. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstructorSpace
open CategoryTheory Limits IndexedTree SectionSpace
universe u
variable {E U D V A B W : Ordinary.{u}} (p : E ⟶ U) (q : D ⟶ V)

abbrev context (V : Ordinary.{u}) := (space p (toUnit E) (toUnit V)).left
abbrev index (V : Ordinary.{u}) := display p (toUnit E) (toUnit V)
abbrev first (V : Ordinary.{u}) := pullback.fst (index p V) p
abbrev input (V : Ordinary.{u}) := pullback.snd (index p V) p
def next (V : Ordinary.{u}) := atSquare (IsPullback.of_hasPullback (index p V) p)
  (q := toUnit V) (i := toUnit E) (𝟙 _) (Category.id_comp _)
abbrev second := pullback.snd q (next p V)
abbrev output := pullback.fst q (next p V)

theorem left (V : Ordinary.{u}) : IsPullback (input p V) (first p V) p (index p V) :=
  (IsPullback.of_hasPullback _ _).flip
theorem right : IsPullback (output p q) (second p q) q (next p V) :=
  IsPullback.of_hasPullback _ _

variable {p q} {a : A ⟶ W} {b : B ⟶ A} {m : A ⟶ E} {n : B ⟶ D} {i : W ⟶ U} {j : A ⟶ V}
    (l : IsPullback m a p i) (r : IsPullback n b q j)

include l r in
theorem classify :
    ∃ (w : W ⟶ context p V) (f : A ⟶ pullback (index p V) p) (g : B ⟶ pullback q (next p V)),
      w ≫ index p V = i ∧ IsPullback f a (first p V) w ∧ f ≫ input p V = m ∧
      f ≫ next p V = j ∧ IsPullback g b (second p q) f ∧ g ≫ output p q = n := by
  obtain ⟨w, h, k⟩ := atSquare_exists l.flip (i := toUnit E) (q := toUnit V) j rfl
  let f := (left p V).lift m (a ≫ w) (by rw [Category.assoc, h, l.w])
  have x : f ≫ input p V = m := IsPullback.lift_fst _ _ _ _
  have y : f ≫ first p V = a ≫ w := IsPullback.lift_snd _ _ _ _
  have t : f ≫ next p V = j := by
    have o := atSquare_pre (IsPullback.of_hasPullback (index p V) p) l.flip w f h y x
      (i := toUnit E) (q := toUnit V) (𝟙 _) (Category.id_comp _)
    simp only [Category.comp_id, k] at o
    exact o.symm
  let g := (right p q).lift n (b ≫ f) (by rw [Category.assoc, t, r.w])
  have d : g ≫ output p q = n := IsPullback.lift_fst _ _ _ _
  have c : g ≫ second p q = b ≫ f := IsPullback.lift_snd _ _ _ _
  refine ⟨w, f, g, h, IsPullback.of_right ?_ y (left p V), x, t, IsPullback.of_right ?_ c (right p q), d⟩
  · rw [x, h]; exact l
  · rw [d, t]; exact r
end SquareKit.Cubical.SmoothModes.ConstructorSpace
