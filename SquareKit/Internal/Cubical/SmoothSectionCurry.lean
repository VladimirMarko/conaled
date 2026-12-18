import SquareKit.Internal.Cubical.SmoothCurryTerm
import SquareKit.Internal.Cubical.SmoothReadSquare

/-! Curry consecutive dependent arguments, with recovery of whole sections. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits
universe u
variable {A B C M W X : Ordinary.{u}} (p : A ⟶ W) (q : M ⟶ A)

abbrev Sections (q : M ⟶ A) := {z : A ⟶ M // z ≫ q = 𝟙 _}
abbrev productMap := display p (𝟙 _) q

theorem variableSquare : IsPullback p (𝟙 A) (𝟙 W) p :=
  IsPullback.of_vert_isIso ⟨by simp⟩

def unapply (s : Sections (productMap p q)) : Sections q :=
  ⟨atSquare (variableSquare p) (i := 𝟙 _) (q := q) s.val s.property,
    (atSquare_over _ _ _).trans (Category.id_comp _)⟩

theorem unapply_abstract (z : Sections q) :
    unapply p q ⟨(abstractTerm p z.property).left, Over.w _⟩ = z := by
  apply Subtype.ext
  change (variableSquare p).isoPullback.hom ≫
    (read p (𝟙 _) q _ (abstractTerm p z.property)).val = z.val
  unfold abstractTerm
  rw [Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z.val) (variableSquare p).isoPullback_hom_snd).trans (Category.id_comp _))

theorem unapply_injective : Function.Injective (unapply p q) :=
  fun _ _ h => Subtype.ext (atSquare_ext (variableSquare p) (i := 𝟙 _) (q := q)
    _ _ (congrArg Subtype.val h))

def currySection : Sections q ≃ Sections (productMap p q) where
  toFun z := ⟨(abstractTerm p z.property).left, Over.w _⟩
  invFun := unapply p q
  left_inv := unapply_abstract p q
  right_inv _ := unapply_injective p q (unapply_abstract p q _)

def applySection (s : Sections (productMap p q)) (x : X ⟶ A) : X ⟶ M :=
  pullback.lift (x ≫ p ≫ s.val) x (by rw [Category.assoc, Category.assoc, s.property, Category.comp_id]) ≫
    evaluation p (𝟙 _) q

theorem apply_curry (z : Sections q) (x : X ⟶ A) :
    applySection p q (currySection p q z) x = x ≫ z.val := by
  obtain ⟨y, l, r, h⟩ := abstract_apply p z.property x
  exact (congrArg (· ≫ evaluation p (𝟙 _) q)
    (pullback.hom_ext ((pullback.lift_fst _ _ _).trans l.symm)
      ((pullback.lift_snd _ _ _).trans r.symm))).trans h

/-- The argument and function must have the same generalized base point. -/
def applyAt {s : X ⟶ (space p (𝟙 _) q).left} (x : X ⟶ A)
    (h : s ≫ productMap p q = x ≫ p) : X ⟶ M :=
  pullback.lift s x h ≫ evaluation p (𝟙 _) q

theorem applyAt_over {s : X ⟶ (space p (𝟙 _) q).left} (x : X ⟶ A)
    (h : s ≫ productMap p q = x ≫ p) : applyAt p q x h ≫ q = x := by
  rw [applyAt, Category.assoc, evaluation_over, Category.comp_id, pullback.lift_snd]

theorem applyAt_curry {s : X ⟶ (space p (𝟙 _) q).left} (x : X ⟶ A)
    (h : s ≫ productMap p q = x ≫ p) (z : Sections q)
    (e : s = x ≫ p ≫ (currySection p q z).val) :
    applyAt p q x h = x ≫ z.val := by
  subst s
  exact apply_curry p q z x

section
variable (a : A ⟶ W) (b : B ⟶ A) (c : C ⟶ B) (r : M ⟶ C)

abbrev telescope := productMap a (productMap b (productMap c r))
def curryThree : Sections r ≃ Sections (telescope a b c r) :=
  (currySection c r).trans ((currySection b _).trans (currySection a _))

def applyThree (s : Sections (telescope a b c r)) (x : X ⟶ C) : X ⟶ M :=
  let i := x ≫ c
  let j := i ≫ b
  let f := applySection a (productMap b (productMap c r)) s j
  have h : f ≫ productMap b (productMap c r) = i ≫ b :=
    applyAt_over a _ j (s := j ≫ a ≫ s.val)
      (by erw [Category.assoc j, Category.assoc a, s.property, Category.comp_id])
  applyAt c r x (applyAt_over b _ i h)

theorem apply_three (z : Sections r) (x : X ⟶ C) :
    applyThree a b c r (curryThree a b c r z) x = x ≫ z.val := by
  apply applyAt_curry
  refine Eq.trans ?_ (Category.assoc x c _)
  apply applyAt_curry
  refine Eq.trans ?_ (Category.assoc (x ≫ c) b _)
  exact apply_curry a _ (currySection b _ (currySection c r z)) _

end
end SquareKit.Cubical.SmoothModes.SectionSpace
