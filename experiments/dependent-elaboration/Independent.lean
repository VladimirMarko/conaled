import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! A Mathlib-only control for matching a component against a different
component before the wanted one. The transformations are parameters. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
namespace ComponentControl
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {P Q : Pseudofunctor A B} {a b : P ⟶ Q}

def atPoint (m : a ≅ b) (x : A) : a.app x ≅ b.app x where
  hom := m.hom.as.app x
  inv := m.inv.as.app x
  hom_inv_id := congrArg (fun t => t.as.app x) m.hom_inv_id
  inv_hom_id := congrArg (fun t => t.as.app x) m.inv_hom_id

theorem throughShift (m : a ≅ b) (s : b ≅ b) (x : A)
    (h : atPoint s x = Iso.refl _) :
    atPoint m x ≪≫ atPoint s x = atPoint m x := by
  erw [h]
  exact Iso.trans_refl _

end ComponentControl
#print axioms ComponentControl.throughShift
