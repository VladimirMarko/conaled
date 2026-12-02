import SquareKit.SheafGroupoidBundleLocal
/-! The regular bundle total space is the actual pullback of the target map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Opposite
namespace SquareKit.SheafGroupoid.Bundle
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G : Operations J) [G.Laws] {X : Sheaf J (Type (max u v))}
variable (m : G.Object X)

def regularLift {Y : Sheaf J (Type (max u v))} (a : Y ⟶ X) (b : Y ⟶ G.arrows)
    (h : a ≫ m.map = b ≫ G.target) : Y ⟶ total (regular G m) :=
  ⟨{ app U := ↾fun y => ⟨(a.hom.app U y, G.source.hom.app U (b.hom.app U y)),
        ⟨b.hom.app U y, Prod.ext rfl (congrArg (fun f : Y ⟶ G.objects => f.hom.app U y) h).symm⟩⟩
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro y
       have ha := NatTrans.naturality_apply a.hom f y
       have hb := NatTrans.naturality_apply b.hom f y
       have hs := NatTrans.naturality_apply G.source.hom f (b.hom.app U y)
       apply Sigma.ext
       · exact Prod.ext ha ((congrArg (G.source.hom.app V) hb).trans hs)
       · apply (Subtype.heq_iff_coe_eq (by
           intro z
           change (G.source.hom.app V z, G.target.hom.app V z) =
             (G.source.hom.app V (b.hom.app V (Y.obj.map f y)),
               m.map.hom.app V (a.hom.app V (Y.obj.map f y))) ↔
             (G.source.hom.app V z, G.target.hom.app V z) =
             (G.objects.obj.map f (G.source.hom.app U (b.hom.app U y)),
               m.map.hom.app V (X.obj.map f (a.hom.app U y)))
           rw [ha, hb, hs])).mpr
         exact hb }⟩

@[simp] theorem regularLift_projection {Y : Sheaf J (Type (max u v))}
    (a : Y ⟶ X) (b : Y ⟶ G.arrows) (h : a ≫ m.map = b ≫ G.target) :
    regularLift G m a b h ≫ projection (regular G m) = a := rfl
@[simp] theorem regularLift_arrow {Y : Sheaf J (Type (max u v))}
    (a : Y ⟶ X) (b : Y ⟶ G.arrows) (h : a ≫ m.map = b ≫ G.target) :
    regularLift G m a b h ≫ regularArrowProjection G m = b := rfl

theorem regular_square : projection (regular G m) ≫ m.map =
    regularArrowProjection G m ≫ G.target := by
  ext U z
  exact (congrArg Prod.snd z.2.property).symm

theorem regularLift_unique {Y : Sheaf J (Type (max u v))}
    (a : Y ⟶ X) (b : Y ⟶ G.arrows) (h : a ≫ m.map = b ≫ G.target)
    (l : Y ⟶ total (regular G m))
    (ha : l ≫ projection (regular G m) = a)
    (hb : l ≫ regularArrowProjection G m = b) : l = regularLift G m a b h := by
  ext U y
  have ha' := congrArg (fun f : Y ⟶ X => f.hom.app U y) ha
  have hb' := congrArg (fun f : Y ⟶ G.arrows => f.hom.app U y) hb
  let z := l.hom.app U y
  change z.1.1 = a.hom.app U y at ha'
  change z.2.val = b.hom.app U y at hb'
  have hs : z.1.2 = G.source.hom.app U (b.hom.app U y) :=
    (congrArg Prod.fst z.2.property).symm.trans (congrArg (G.source.hom.app U) hb')
  apply Sigma.ext (Prod.ext ha' hs)
  exact (Subtype.heq_iff_coe_eq (by
    intro r
    change (G.source.hom.app U r, G.target.hom.app U r) =
      (z.1.2, m.map.hom.app U z.1.1) ↔ _
    rw [ha', hs]; rfl)).mpr hb'

theorem regular_isPullback : IsPullback (projection (regular G m))
    (regularArrowProjection G m) m.map G.target :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (regular_square G m)
    (fun s => regularLift G m s.fst s.snd s.condition)
    (fun _ => rfl) (fun _ => rfl)
    (fun s l ha hb => regularLift_unique G m s.fst s.snd s.condition l ha hb))
end SquareKit.SheafGroupoid.Bundle
