import SquareKit.Internal.Cubical.SmoothModes

/-! Mixed restriction of elements and a constructor for maps of smooth cubical presheaves. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

namespace IndexedTree
variable {A W : Ordinary.{u}}

abbrev Value (W : Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) := (W.obj X).obj I
def move (w : Value W X I) (f : X ⟶ Y) (k : I ⟶ J) : Value W Y J :=
  (W.obj Y).map k ((W.map f).app I w)

theorem move_move (w : Value W X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    move (move w f k) g l = move w (f ≫ g) (k ≫ l) := by
  unfold move
  rw [W.map_comp, NatTrans.comp_app, (W.obj Z).map_comp, types_comp_apply, types_comp_apply,
    NatTrans.naturality_apply]

theorem move_id (w : Value W X I) : move w (𝟙 X) (𝟙 I) = w := by
  unfold move
  rw [W.map_id, (W.obj X).map_id]
  rfl

end IndexedTree
open IndexedTree
variable {P W : Ordinary.{u}}

def transformation (v : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value P X I → Value W X I)
    (h : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I)
      (f : X ⟶ Y) (k : I ⟶ J), move (v x) f k = v (move x f k)) : P ⟶ W where
  app X := {
    app I := TypeCat.ofHom v
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro x
      have e := h x (𝟙 X) k
      unfold move at e
      rw [P.map_id, W.map_id] at e
      exact e.symm }
  naturality X Y f := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have e := h x f (𝟙 I)
    unfold move at e
    rw [(P.obj Y).map_id, (W.obj Y).map_id] at e
    exact e.symm

end SquareKit.Cubical.SmoothModes
