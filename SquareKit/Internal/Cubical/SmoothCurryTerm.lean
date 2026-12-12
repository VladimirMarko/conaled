import SquareKit.Internal.Cubical.SmoothSectionApplication

/-! Abstract a section and evaluate at a variable argument over any parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits
universe u
variable {A B W V : Ordinary.{u}} (p : A ⟶ W) {q : B ⟶ A} {z : A ⟶ B} (h : z ≫ q = 𝟙 A)

def abstractTerm : Over.mk (𝟙 W) ⟶ space p (𝟙 _) q :=
  (read _ _ _ _).symm ⟨pullback.snd _ _ ≫ z, by rw [Category.assoc, h]⟩

theorem abstract_apply (x : V ⟶ A) :
    ∃ y : V ⟶ pullback (display p (𝟙 _) q) p,
      y ≫ pullback.fst _ _ = x ≫ p ≫ (abstractTerm p h).left ∧
      y ≫ pullback.snd _ _ = x ∧ y ≫ evaluation p (𝟙 _) q = x ≫ z := by
  let S := Over.mk (𝟙 W)
  let r := abstractTerm p h
  let m := (Over.pullback p).map r
  let i := pullback.lift (x ≫ p) x (show (x ≫ p) ≫ S.hom = x ≫ p from Category.comp_id _)
  refine ⟨i ≫ m.left, ?_, ?_, ?_⟩
  · rw [Category.assoc, show m.left ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      ← Category.assoc, pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, show m.left ≫ pullback.snd _ _ = _ from Over.w m]
    exact pullback.lift_snd _ _ _
  · have e := read_pre (𝟙 (space p (𝟙 _) q)) r
    rw [Category.comp_id r] at e
    rw [Category.assoc]
    change i ≫ ((Over.pullback p).map r).left ≫ (read p (𝟙 _) q _ (𝟙 (space p (𝟙 _) q))).val = _
    rw [← e]
    unfold r abstractTerm
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (pullback.lift_snd _ _ _))
end SquareKit.Cubical.SmoothModes.SectionSpace
