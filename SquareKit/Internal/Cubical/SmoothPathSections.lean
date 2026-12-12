import SquareKit.Internal.Cubical.SmoothPathMap
import SquareKit.Internal.Cubical.SmoothPathPair

/-! For sections use paths in the original display, eliminating the pullback along identity. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Limits IndexedTree
universe u
variable {M W : Ordinary.{u}} {p : M ⟶ W} {a : Bool → (W ⟶ M)}
    (e : Along p (𝟙 W) a)

theorem Along.sections :
    ∃ f : paths p a ⟶ e.total, IsPullback f (proj p a) e.display (𝟙 W) ∧
      e.line f = eval (𝟙 _) := by
  have h : IsPullback (𝟙 M) p p (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have l : h.isoPullback.hom ≫ pullback.snd p (𝟙 W) = p ≫ 𝟙 W := by simp
  have k (j) : a j ≫ h.isoPullback.hom = 𝟙 W ≫ e.sectionAt j := by
    apply pullback.hom_ext <;> simp [sectionAt, e.over]
  refine ⟨_, pathMap_iso h.isoPullback l k, ?_⟩
  change (eval (𝟙 _ ≫ pathMap l k)).post (pullback.fst p (𝟙 W)) = _
  rw [pathMap_eval]
  change (eval (𝟙 (paths p a))).post (h.isoPullback.hom ≫ pullback.fst p (𝟙 W)) = _
  rw [IsPullback.isoPullback_hom_fst]
  rfl

abbrev leafEnds (p : M ⟶ W) (a : Bool → (W ⟶ M)) := fun i => a i ≫ includeLeaf p

structure Reflected (p : M ⟶ W) (a : Bool → (W ⟶ M)) where
  forward : trees (proj p a) ⟶ paths (baseMap p) (leafEnds p a)
  inverse : VerticalInverse (baseMap (proj p a)) (proj (baseMap p) (leafEnds p a)) forward
  action : eval (includeLeaf (proj p a) ≫ forward) = (eval (𝟙 _)).post (includeLeaf p)

theorem Along.Comparison.sections {e : Along p (𝟙 W) a} (c : e.Comparison) :
    Nonempty (Reflected p a) := by
  obtain ⟨f, h, k⟩ := e.sections
  obtain ⟨g, l, t⟩ := e.boxed.sections
  obtain ⟨r, v, o⟩ := VerticalInverse.restrict_exists (mapTrees_pullback h) l c.inverse
  refine ⟨⟨r, v, ?_⟩⟩
  have u : e.boxed.line ((includeLeaf (proj p a) ≫ r) ≫ g) =
      e.boxed.line (f ≫ includeLeaf e.display ≫ c.forward) := by
    rw [Category.assoc, o.forward, ← Category.assoc, mapTrees_leaf, Category.assoc]
  rw [Along.line_pre _ g, t, Along.line_pre _ _ f, c.action] at u
  exact u.trans (congrArg (fun L => Line.post L (includeLeaf p)) k)

end SquareKit.Cubical.SmoothModes.Vertical
