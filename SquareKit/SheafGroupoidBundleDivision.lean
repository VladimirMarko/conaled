import SquareKit.SheafGroupoidBundleActionTotal

/-! Principality identifies the action domain with the actual equal-base pullback. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {H : Operations J} [H.Laws] {X : Sheaf J (Type (max u v))} (P : Principal H X)

/-- The action pairing is cartesian at every stage, by the derived local bundle isomorphism. -/
theorem actionTotal_isPullback :
    IsPullback (actionTotal P) (projection (ActionDomain P)) (projection P) (projection P) := by
  refine (reindex_isPullback P (projection P)).of_iso'
    (asIso (localMap P).totalMap) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [asIso_hom, Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [asIso_hom, Iso.refl_hom, Category.comp_id]
    exact Map.totalMap_projection _
  · simp
  · simp

end SquareKit.SheafGroupoid.Bundle
