import SquareKit.SheafGroupoidBundlePullback
import SquareKit.SheafGroupoidRegularPullback

/-! The total-space action, its unit, and the two actual iterated-action maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {H : Operations J} [H.Laws] {X : Sheaf J (Type (max u v))} (P : Principal H X)

abbrev ActionDomain := regular H (localObject P)

def actionTotal : total (ActionDomain P) ⟶ total P :=
  (localMap P).totalMap ≫ reindexTotalMap P (projection P)

theorem actionTotal_anchor : actionTotal P ≫ anchor P = anchor (ActionDomain P) := rfl

theorem actionTotal_projection : actionTotal P ≫ projection P =
    projection (ActionDomain P) ≫ projection P := by
  rw [actionTotal, Category.assoc, reindexTotalMap_projection, ← Category.assoc, Map.totalMap_projection]

/-- Act on the point by the first arrow while retaining the second arrow. -/
def afterFirst : total (ActionDomain (ActionDomain P)) ⟶ total (ActionDomain P) :=
  ⟨{ app V := ↾fun z => ⟨((actionTotal P).hom.app V z.1.1,z.1.2),z.2⟩
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro z
       apply Sigma.ext
       · apply Prod.ext
         · change (actionTotal P).hom.app V ((total (ActionDomain P)).obj.map f z.1.1) =
             (total P).obj.map f ((actionTotal P).hom.app U z.1.1)
           exact NatTrans.naturality_apply (actionTotal P).hom f z.1.1
         · rfl
       · rfl }⟩

/-- Act in the regular bundle, composing the two actual arrows. -/
abbrev composeArrows : total (ActionDomain (ActionDomain P)) ⟶ total (ActionDomain P) :=
  actionTotal (ActionDomain P)

theorem actionTotal_assoc : composeArrows P ≫ actionTotal P = afterFirst P ≫ actionTotal P := by
  ext V z
  rcases z with ⟨⟨⟨⟨⟨⟨x,b⟩,p⟩,a⟩,g⟩,c⟩,h⟩
  let xp := X.obj.elementsMk V x
  let pp := (total P).obj.elementsMk V ⟨(x,b),p⟩
  let gg := (total (ActionDomain P)).obj.elementsMk V ⟨(pp.val,a),g⟩
  let ga := regularFiberEquiv H (localObject P) pp ⟨a⟩ g
  let ha := regularFiberEquiv H (localObject (ActionDomain P)) gg ⟨c⟩ h
  change (⟨(x,c), P.act xp
    ((regularFiberEquiv H (localObject P) pp ⟨c⟩)
      ((regularFiberEquiv H (localObject P) pp ⟨c⟩).symm (ha ≫ ga))) p⟩ : (total P).obj.obj V) =
    ⟨(x,c), P.act xp ha (P.act xp ga p)⟩
  apply congrArg (fun t => (⟨(x,c),t⟩ : (total P).obj.obj V))
  simpa only [Equiv.apply_symm_apply] using P.act_comp xp ha ga p

end SquareKit.SheafGroupoid.Bundle
