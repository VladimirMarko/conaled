import SquareKit.Internal.Cubical.SmoothConstantExponential

/-! Compare the mixed section adjunction with sheaf currying.
The mixed pullback has parameter first, the sheaf product argument first. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SectionSpace
open SheafRelation
variable {A B P Q : Obj} (f : product A P ⟶ B)

abbrev body :=
  (product_square A P).flip.isoPullback.inv ≫ embed.map f.hom

def transpose : Over.mk (toUnit (lift P)) ⟶ exp A B :=
  (read _ _ _ _).symm ⟨body f, rfl⟩

theorem read_transpose :
    (read _ _ _ _ (transpose f)).val = body f := by
  rw [transpose, Equiv.apply_symm_apply]

def transported : Over.mk (toUnit (lift P)) ⟶ exp A B :=
  Over.homMk (curry f) rfl

theorem read_transported :
    (read _ _ _ _ (transported f)).val = body f := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  let x := atLabel (pullback.fst (toUnit (lift P)) (toUnit (lift A))) z
  let a := atLabel (pullback.snd (toUnit (lift P)) (toUnit (lift A))) z
  refine (read_app (transported f) z rfl).trans ?_
  refine (apply_curry f x a).trans ?_
  let i := (product_square A P).flip
  apply congrArg (f.hom.app X)
  apply Prod.ext
  · exact (congrArg (fun m => atLabel m z) i.isoPullback_inv_snd).symm
  · exact (congrArg (fun m => atLabel m z) i.isoPullback_inv_fst).symm

theorem transpose_eq : transpose f = transported f := by
  apply (read _ _ _ _).injective
  exact Subtype.ext ((read_transpose f).trans (read_transported f).symm)

theorem transpose_curry : (transpose f).left = curry f :=
  congrArg (fun t => t.left) (transpose_eq f)

theorem transpose_read :
    (transpose f).left ≫ (comparison A B).hom = embed.map (SheafFunction.curry f).hom := by
  rw [transpose_curry, curry, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem transpose_pre (g : Q ⟶ P) :
    (transpose (SheafFunction.parameterMap A g ≫ f)).left = embed.map g.hom ≫ (transpose f).left := by
  rw [transpose_curry, transpose_curry, curry, SheafFunction.curry_parameter]
  exact (congrArg (· ≫ (comparison A B).inv)
    (embed.map_comp g.hom (SheafFunction.curry f).hom)).trans (Category.assoc _ _ _)

theorem transpose_uncurry (h : P ⟶ SheafFunction.exponential A B) :
    (transpose (SheafFunction.uncurry h)).left =
      embed.map h.hom ≫ (comparison A B).inv := by
  rw [transpose_curry, curry, SheafFunction.eta]

theorem transpose_evaluation (A B : Obj) :
    (transpose (SheafFunction.evaluation A B)).left = (comparison A B).inv := rfl

end SquareKit.Cubical.SmoothModes.ConstantCube
