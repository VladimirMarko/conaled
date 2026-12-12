import SquareKit.Internal.Cubical.SmoothDisplayCode
import SquareKit.Internal.Cubical.SmoothLocalLifting

/-! Extend the name of a display along a local lifting map, then decode it. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.LocalCode
open CategoryTheory Limits IndexedTree Mixed.Decoding
universe u
variable {A X W E D T : Ordinary.{u}} {i : X ⟶ W} {p : A ⟶ X} {q : E ⟶ D} {b : D ⟶ T}
    {P : LocalOperations p} {Q : LocalOperations q} (c : LocalCode P Q)
    (U : LocalOperations b) (I : LocalLifting i) (t : W ⟶ T)

include I U in
theorem extend (e : c.code ≫ b = i ≫ t) :
    ∃ (B : Ordinary.{u}) (r : B ⟶ W) (R : LocalOperations r) (a : LocalCode R Q)
      (l : A ⟶ B) (s : IsPullback l p r i),
      i ≫ a.code = c.code ∧ l ≫ a.map = c.map ∧
      Composition.pull R.lawful s = P.comp ∧ R.patch.pull s = P.patch := by
  obtain ⟨f, h, _⟩ := I.lift U.patch U.lawful c.code t e
  let d := IsPullback.of_hasPullback q f
  have k : IsPullback c.map p q (i ≫ f) := h.symm ▸ c.square
  let l := d.lift c.map (p ≫ i) (k.w.trans (Category.assoc _ _ _).symm)
  have s : IsPullback l p (pullback.snd q f) i := k.of_right' d
  have m : l ≫ pullback.fst q f = c.map := d.lift_fst _ _ _
  refine ⟨_, _, Q.pull d, ⟨⟨f, _, d, rfl⟩, rfl⟩, l, s, h, m, ?_, ?_⟩
  · exact (Composition.pull_paste Q.lawful d s).trans
      ((comp_pull_eq _ _ Q.lawful m h).trans c.recover)
  · exact (Q.patch.pull_paste d s).trans ((patch_pull_eq _ _ Q.patch m h).trans c.patches)
end SquareKit.Cubical.SmoothModes.LocalCode
