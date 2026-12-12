import SquareKit.Internal.Cubical.SmoothPathSections
import SquareKit.Internal.Cubical.SmoothPathRaise
import SquareKit.Internal.Cubical.SmoothPathMap

/-! Restrict the raised comparison to the actual raised objects before lowering. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v
variable {M N W : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ W} {a : Bool → (W ⟶ M)}

def VerticalInverse.lower {f : raise.{u, v}.obj M ⟶ raise.obj N}
    (r : VerticalInverse (raise.map p) (raise.map q) f) :
    VerticalInverse p q (lowerMap f) where
  over := congrArg lowerMap r.over
  inv := lowerMap r.inv
  inv_over := congrArg lowerMap r.inv_over
  left := r.left.lower
  left_over x j := congrArg ULift.down (r.left_over (ULift.up x) j)
  left_start := congrArg lowerMap r.left_start
  left_finish := congrArg lowerMap r.left_finish
  right := r.right.lower
  right_over x j := congrArg ULift.down (r.right_over (ULift.up x) j)
  right_start := congrArg lowerMap r.right_start
  right_finish := congrArg lowerMap r.right_finish

namespace Vertical

theorem Reflected.lower_exists (r : Reflected (raise.{u, v}.map p) (raisedEnds a)) :
    Nonempty (Reflected p a) := by
  let t := treeIso.{u, v} (proj p a)
  have z : IsPullback t.hom (raise.map (baseMap (proj p a))) (baseMap (raise.map (proj p a))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(treeIso_base _).trans (Category.comp_id _).symm⟩
  have h := z.paste_horiz (mapTrees_pullback (raised_square p a))
  let e := treeIso.{u, v} p
  have b : e.hom ≫ baseMap (raise.map p) = raise.map (baseMap p) ≫ 𝟙 _ := (Category.comp_id _).symm
  have k (j) : raisedEnds (leafEnds p a) j ≫ e.hom = 𝟙 _ ≫ leafEnds (raise.map p) (raisedEnds a) j := rfl
  have l := (raised_square (baseMap p) (leafEnds p a)).paste_horiz (pathMap_iso e b k)
  obtain ⟨g, w, o⟩ := VerticalInverse.restrict_exists h l r.inverse
  refine ⟨⟨lowerMap g, w.lower, ?_⟩⟩
  have m : (raise.map (includeLeaf (proj p a)) ≫ g) ≫
      ((pathIso (baseMap p) (leafEnds p a)).hom ≫ pathMap b k) =
      (pathIso p a).hom ≫ includeLeaf (proj (raise.map p) (raisedEnds a)) ≫ r.forward := by
    rw [Category.assoc, o.forward, ← Category.assoc, ← Category.assoc,
      treeIso_leaf, mapTrees_leaf, Category.assoc]
  have j := congrArg eval m
  rw [← Category.assoc _ _ (pathMap b k), pathMap_eval, eval_reindex _ (pathIso p a).hom, r.action] at j
  have n := congrArg (fun L => Line.post L e.inv) j
  change (eval ((raise.map (includeLeaf (proj p a)) ≫ g) ≫
    (pathIso (baseMap p) (leafEnds p a)).hom)).post (e.hom ≫ e.inv) = _ at n
  rw [Iso.hom_inv_id] at n
  exact congrArg Line.lower n

theorem reflected_exists {F : Composition p} (hF : F.Lawful) (ha : ∀ j, a j ≫ p = 𝟙 W) :
    Nonempty (Reflected p a) := by
  have e : Along (raise.{u, u+1}.map p) (𝟙 _) (raisedEnds.{u, u+1} a) :=
    ⟨fun j => congrArg raise.{u, u+1}.map (ha j)⟩
  have h : SmallFibers.{u+1, u} (raise.{u, u+1}.map p) := by
    intro X I w
    change Small.{u} {z : ULift.{u+1} (Value M X I) // ULift.up (atLabel p z.down) = w}
    infer_instance
  obtain ⟨c⟩ := e.compare_sections (Composition.up_lawful.{u, u+1} hF) h
  obtain ⟨r⟩ := c.sections
  exact r.lower_exists

end Vertical
end SquareKit.Cubical.SmoothModes
