import SquareKit.Internal.Cubical.SmoothSectionApplication

/-! The dependent product of two reindexed displays is cartesian by
the slice Beck–Chevalley isomorphism. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits
universe u
variable {A B M N W V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V} {r : M ⟶ A} {s : N ⟶ B}
    {a : A ⟶ B} {b : M ⟶ N} {i : W ⟶ V}
    (l : IsPullback a p q i) (h : IsPullback b r s a)

def reindexed :
    space p (𝟙 A) r ≅ (Over.pullback i).obj (space q (𝟙 B) s) :=
  let d : Over.mk r ≅ (Over.pullback a).obj (Over.mk s) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  (productOver p).mapIso ((Over.pullbackId.app (Over.mk r)) ≪≫ d ≪≫
    (Over.pullback a).mapIso (Over.pullbackId.app (Over.mk s)).symm) ≪≫
    ((productBaseChange q l.flip).app ((Over.pullback (𝟙 B)).obj (Over.mk s))).symm

abbrev compare := (reindexed l h).hom.left ≫ pullback.fst (display q (𝟙 B) s) i

theorem product_square :
    IsPullback (compare l h) (display p (𝟙 A) r) (display q (𝟙 B) s) i := by
  have w : (reindexed l h).hom.left ≫ pullback.snd (display q (𝟙 B) s) i = display p (𝟙 A) r :=
    Over.w (reindexed l h).hom
  exact IsPullback.of_iso_pullback ⟨by rw [compare, Category.assoc, pullback.condition, ← Category.assoc, w]⟩
    ((Over.forget W).mapIso (reindexed l h)) rfl w
end SquareKit.Cubical.SmoothModes.SectionSpace
