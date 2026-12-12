import SquareKit.Internal.Cubical.SmoothReadSquare

/-! Pull the domain and codomain to the object of functions and compare
evaluation there with the classified map on any parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.FunctionGraph
open CategoryTheory Limits IndexedTree SectionSpace
universe u
variable {W T A : Ordinary.{u}} (t : T ⟶ W) (a : A ⟶ W)

abbrev functions := (space t t a).left
abbrev base := display t t a
abbrev domain := pullback.fst (base t a) t
abbrev rangeMap := pullback.fst (base t a) a
abbrev arg := pullback.snd (base t a) t
abbrev output := pullback.snd (base t a) a

def value := atSquare (IsPullback.of_hasPullback (base t a) t) (i := t) (q := a)
  (𝟙 _) (Category.id_comp _)

theorem value_over : value t a ≫ a = arg t a ≫ t := atSquare_over _ _ _

def universal := pullback.lift (domain t a) (value t a)
  (show domain t a ≫ base t a = value t a ≫ a by rw [value_over]; exact pullback.condition)

theorem over : universal t a ≫ rangeMap t a = domain t a := pullback.lift_fst _ _ _
theorem result : universal t a ≫ output t a = value t a := pullback.lift_snd _ _ _

variable {t a} {e : T ⟶ A} (h : e ≫ a = t)
    {i : W ⟶ functions t a} (hi : i ≫ base t a = 𝟙 _)

def sectionOf (hi : i ≫ base t a = 𝟙 _) {B : Ordinary.{u}} (x : B ⟶ W) :=
  pullback.lift (x ≫ i) (𝟙 B)
    (show (x ≫ i) ≫ base t a = 𝟙 B ≫ x by rw [Category.assoc, hi, Category.comp_id, Category.id_comp])

include hi in
theorem square {B : Ordinary.{u}} (x : B ⟶ W) :
    IsPullback (sectionOf hi x) x (pullback.fst (base t a) x) i := by
  apply IsPullback.of_right _ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (base t a) x).flip
  rw [pullback.lift_snd, hi]
  exact IsPullback.of_id_fst

include h in
theorem classify :
    ∃ (i : W ⟶ functions t a) (hi : i ≫ base t a = 𝟙 _),
      e ≫ sectionOf hi a = sectionOf hi t ≫ universal t a := by
  obtain ⟨i, w, r⟩ := atSquare_exists (IsPullback.of_id_snd (f := t)) (i := t) (q := a) e
    (h.trans (Category.id_comp _).symm)
  refine ⟨i, w, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, (square w a).w, ← Category.assoc, h]
    change t ≫ i = sectionOf w t ≫ universal t a ≫ rangeMap t a
    rw [over]
    exact (square w t).w.symm
  · change _ = (sectionOf w t ≫ universal t a) ≫ output t a
    rw [Category.assoc, Category.assoc, result, sectionOf, pullback.lift_snd, Category.comp_id]
    have u := atSquare_pre (IsPullback.of_hasPullback (base t a) t) (IsPullback.of_id_snd (f := t))
      i (sectionOf w t) w (square w t).w (pullback.lift_snd _ _ _) (i := t) (q := a)
      (𝟙 _) (Category.id_comp _)
    simp only [Category.comp_id, r] at u
    exact u
end SquareKit.Cubical.SmoothModes.FunctionGraph
