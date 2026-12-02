import SquareKit.SheafGroupoidBundleLocal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The total of a reindexed bundle is its actual pullback over the base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {H : Operations J} [H.Laws] {X Y : Sheaf J (Type (max u v))}

omit [H.Laws] in
theorem baseMap_isPullback (r : Y ⟶ X) :
    IsPullback (baseMap (G := H) r) (SheafRelation.fst Y H.objects)
      (SheafRelation.fst X H.objects) r := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rfl)
    (fun s => SheafRelation.lift s.snd (s.fst ≫ SheafRelation.snd X H.objects)) ?_ ?_ ?_)
  · intro s
    ext U z
    apply Prod.ext
    · exact (congrArg (fun f => f.hom.app U z) s.condition).symm
    · rfl
  · intro s
    rfl
  · intro s l hl hr
    ext U z
    apply Prod.ext
    · exact congrArg (fun f => f.hom.app U z) hr
    · exact congrArg (fun f => (f.hom.app U z).2) hl

variable (P : Principal H X) (r : Y ⟶ X)

theorem Map.totalMap_projection {P Q : Principal H X} (f : Map P Q) :
    f.totalMap ≫ projection Q = projection P := by
  change f.totalMap ≫ (SplitSheaf.p Q.family ≫ SheafRelation.fst X H.objects) = _
  rw [← Category.assoc, SplitSheaf.totalMap_projection]
  rfl

abbrev reindexTotalMap : total (reindex P r) ⟶ total P :=
  SplitSheaf.lift P.family (baseMap r)

@[simp] theorem reindexTotalMap_projection :
    reindexTotalMap P r ≫ projection P = projection (reindex P r) ≫ r := rfl

/-- The square is universal against arbitrary sheaf test objects. -/
theorem reindex_isPullback :
    IsPullback (reindexTotalMap P r) (projection (reindex P r)) (projection P) r :=
  (SplitSheaf.extension_pullback P.family (baseMap r)).paste_vert (baseMap_isPullback r)

end SquareKit.SheafGroupoid.Bundle
