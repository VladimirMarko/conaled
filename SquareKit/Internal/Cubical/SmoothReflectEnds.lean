import SquareKit.Internal.Cubical.SmoothReflectProducts
import SquareKit.Internal.Cubical.SmoothPathLower
import SquareKit.Internal.Cubical.SmoothPathSquare

/-! Compare paths after changing the parameter along a localization map. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Vertical
universe u
variable {A W D E : Ordinary.{u}} {p : A ⟶ W} {w : D ⟶ W} {y : E ⟶ W}
    {a : Bool → (D ⟶ A)} {b : Bool → (E ⟶ trees p)} {i : D ⟶ E}
    (d : Along p w a) (t : Along (baseMap p) y b)
    (hi : i ≫ y = w) (ha : ∀ j, a j ≫ includeLeaf p = i ≫ b j)

include hi ha in
theorem Vertical.Along.reflected_square (c : Reflected (pullback.snd p w) d.sectionAt) :
    ∃ j : paths (baseMap (pullback.snd p w)) (leafEnds _ d.sectionAt) ⟶ t.total,
      IsPullback j (proj _ (leafEnds _ d.sectionAt)) t.display i ∧
      t.line (includeLeaf d.display ≫ c.forward ≫ j) = (d.line (𝟙 _)).post (includeLeaf p) := by
  let h := IsPullback.of_hasPullback p w
  let m := mapTrees h.w
  let n := baseMap (pullback.snd p w)
  have u : m ≫ baseMap p = (n ≫ i) ≫ y := by rw [Category.assoc, hi]; exact mapTrees_base _
  let r := pullback.lift m (n ≫ i) u
  have l : IsPullback r n (pullback.snd (baseMap p) y) i := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [show r ≫ _ = m from pullback.lift_fst _ _ _, hi]
    exact mapTrees_pullback h
  have k (j) : leafEnds _ d.sectionAt j ≫ r = i ≫ t.sectionAt j := by
    apply pullback.hom_ext
    · simp only [leafEnds, r, Category.assoc, pullback.lift_fst]
      rw [show includeLeaf _ ≫ m = _ from mapTrees_leaf h.w]
      simp [Along.sectionAt, ha]
    · simp only [leafEnds, r, n, Category.assoc, pullback.lift_snd, t.section_right]
      rw [← Category.assoc (includeLeaf _), leaf_over, ← Category.assoc, d.section_right,
        Category.id_comp, Category.comp_id]
  have o (j) : leafEnds _ d.sectionAt j ≫ n = 𝟙 D := by
    simp [leafEnds, n, leaf_over, d.section_right]
  refine ⟨_, pathMap_square l k o t.section_right, ?_⟩
  rw [← Category.assoc]
  unfold Along.line
  rw [pathMap_eval, c.action]
  change (eval (𝟙 d.total)).post (includeLeaf _ ≫ r ≫ pullback.fst _ _) = _
  rw [show r ≫ _ = m from pullback.lift_fst _ _ _, show includeLeaf _ ≫ m = _ from mapTrees_leaf h.w]
  rfl
end SquareKit.Cubical.SmoothModes
