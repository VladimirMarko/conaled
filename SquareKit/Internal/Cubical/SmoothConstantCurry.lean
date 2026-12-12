import SquareKit.Internal.Cubical.SmoothConstantCube
import SquareKit.Internal.Cubical.SmoothSectionApplication
import SquareKit.SheafFunction

/-! Compute the transpose of a mixed section by testing it at every smooth arrow. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Opposite SmoothPresentationSite IndexedTree SectionSpace
open SheafFunction SheafRelation
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B : Obj}

abbrev exp (A B : Obj) := space (toUnit (lift A)) (toUnit (lift A)) (toUnit (lift B))

def useAt (s : Value (exp A B).left X I) (a : A.obj.obj X) : B.obj.obj X :=
  app s a rfl

theorem useAt_move (s : Value (exp A B).left X I) (a : A.obj.obj X) (f : X ⟶ Y) (k : I ⟶ J) :
    B.obj.map f (useAt s a) = useAt (move s f k) (A.obj.map f a) :=
  app_move s a rfl f k rfl rfl rfl

abbrev rep (X : Siteᵒᵖ) := SmoothOpenSite.topology.yoneda.obj X.unop

def action (s : Value (exp A B).left X I) : product A (rep X) ⟶ B :=
  ⟨{ app Y := TypeCat.ofHom fun z => useAt (move s z.2.op (𝟙 I)) z.1
     naturality Y Z f := by
       apply ConcreteCategory.hom_ext
       intro z
       have e := useAt_move (move s z.2.op (𝟙 I)) z.1 f (𝟙 I)
       rw [move_move, Category.id_comp] at e
       exact e.symm }⟩

theorem action_move (s : Value (exp A B).left X I) (f : X ⟶ Y) (k : I ⟶ J) :
    action (move s f k) = parameterMap A (SmoothOpenSite.topology.yoneda.map f.unop) ≫ action s := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Z
  apply ConcreteCategory.hom_ext
  intro z
  have e := useAt_move (move s (f ≫ z.2.op) (𝟙 I)) z.1 (𝟙 Z) k
  rw [A.obj.map_id, B.obj.map_id, move_move, Category.id_comp, Category.comp_id] at e
  change useAt (move (move s f k) z.2.op (𝟙 J)) z.1 = _
  rw [move_move, Category.comp_id]
  exact e.symm

def readAt (s : Value (exp A B).left X I) : (exponential A B).obj.obj X :=
  yonedaEquiv (curry (action s)).hom

def toSheaf (A B : Obj) : (exp A B).left ⟶ lift (exponential A B) :=
  transformation readAt (by
    intro X Y I J s f k
    unfold readAt
    rw [action_move, curry_parameter]
    exact yonedaEquiv_naturality (curry (action s)).hom f.unop)

theorem beta (s : Value (exp A B).left X I) (a : A.obj.obj X) :
    (SheafFunction.evaluation A B).hom.app X (a, readAt s) = useAt s a := by
  have h := evaluation_curry_apply (action s) X a (𝟙 X.unop)
  change _ = useAt (move s (𝟙 X.unop).op (𝟙 I)) a at h
  rw [show (𝟙 X.unop).op = 𝟙 X from rfl, move_id] at h
  exact h
end SquareKit.Cubical.SmoothModes.ConstantCube
