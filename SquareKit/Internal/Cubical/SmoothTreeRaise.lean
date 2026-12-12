import SquareKit.Internal.Cubical.SmoothTreeHcomp
import SquareKit.Internal.Cubical.SmoothTreeChange

/-! Raising the labels and base preserves the entire tree object
by an explicit isomorphism natural at smooth and cube arrows. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u v
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W : Ordinary.{u}}

def raise : Ordinary.{u} ⥤ Ordinary.{max u v} :=
  (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{v,u})

def raiseUp (A : Ordinary.{u}) : Projection A (raise.{u,v}.obj A) where
  get x := ULift.up x
  natural _ _ _ := rfl

def lower (A : Ordinary.{u}) : Projection (raise.{u,v}.obj A) A where
  get x := x.down
  natural _ _ _ := rfl

def Projection.tree {B V : Ordinary.{v}} {π : A ⟶ W} {τ : B ⟶ V}
    (α : Projection A B) (σ : Projection W V)
    (e : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : Value A X I),
      atLabel τ (α.get a) = σ.get (atLabel π a)) :
    Projection (trees π) (trees τ) where
  get t := ⟨σ.get t.base, t.tree.relabel α.get, Good.relabel α σ e t.good⟩
  natural t f k := by
    rw [Total.move_eq t f k, Total.move_eq]
    exact Total.ext (σ.natural t.base f k) (Raw.relabel_act α t.tree f k)

def treeUp (π : A ⟶ W) : Projection (trees π) (trees (raise.{u,v}.map π)) :=
  Projection.tree (raiseUp A) (raiseUp W) (fun _ => rfl)

def treeDown (π : A ⟶ W) : Projection (trees (raise.{u,v}.map π)) (trees π) :=
  Projection.tree (lower A) (lower W) (fun _ => rfl)

def treeIso (π : A ⟶ W) : raise.{u,v}.obj (trees π) ≅ trees (raise.{u,v}.map π) where
  hom := transformation (P := raise.obj (trees π)) (W := trees (raise.map π))
    (fun t => (treeUp π).get t.down) (fun t f k => ((treeUp π).natural t.down f k).symm)
  inv := transformation (P := trees (raise.map π)) (W := raise.obj (trees π))
    (fun t => ULift.up ((treeDown π).get t))
    (fun t f k => congrArg ULift.up ((treeDown π).natural t f k).symm)
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    apply congrArg ULift.up
    refine Total.ext rfl ?_
    exact (Raw.relabel_comp (B := raise.{u,v}.obj A) (C := A) t.down.tree
      (raiseUp A).get (lower A).get).symm.trans (Raw.map_id _)
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    refine Total.ext rfl ?_
    exact (Raw.relabel_comp (B := A) (C := raise.{u,v}.obj A) t.tree
      (lower A).get (raiseUp A).get).symm.trans (Raw.map_id _)

theorem treeIso_leaf (π : A ⟶ W) :
    raise.{u,v}.map (includeLeaf π) ≫ (treeIso π).hom = includeLeaf (raise.map π) := rfl

theorem treeIso_base (π : A ⟶ W) :
    (treeIso.{u,v} π).hom ≫ baseMap (raise.map π) = raise.map (baseMap π) := rfl

theorem treeIso_leaf_inv (π : A ⟶ W) :
    includeLeaf (raise.{u,v}.map π) ≫ (treeIso π).inv = raise.map (includeLeaf π) := rfl

end SquareKit.Cubical.SmoothModes
