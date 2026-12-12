import SquareKit.Internal.Cubical.SmoothConstantCurry

/-! The mixed section display represents exactly the ordinary sheaf exponential. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SectionSpace
open SheafFunction SheafRelation
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (A B : Obj)

abbrev functions := lift (exponential A B)

theorem product_square (A B : Obj) :
    IsPullback (embed.map (fst A B).hom) (embed.map (snd A B).hom) (toUnit (lift A)) (toUnit (lift B)) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Limits.Types.isPullback_iff]
  exact ⟨rfl, fun _ _ h => Prod.ext h.1 h.2, fun a b _ => ⟨(a, b), rfl, rfl⟩⟩

def applyAt : pullback (toUnit (functions A B)) (toUnit (lift A)) ⟶ lift B :=
  (product_square A (exponential A B)).flip.isoPullback.inv ≫ embed.map (SheafFunction.evaluation A B).hom

def write : Over.mk (toUnit (functions A B)) ⟶ exp A B :=
  (read _ _ _ _).symm ⟨applyAt A B, rfl⟩

variable {A B}
theorem write_use (s : Value (functions A B) X I) (a : A.obj.obj X) :
    useAt (atLabel (write A B).left s) a = (SheafFunction.evaluation A B).hom.app X (a, s) := by
  have h := read_app_pair (write A B) s a rfl rfl
  rw [write, Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  let e := IsPullback.of_hasPullback (toUnit (functions A B)) (toUnit (lift A))
  let z := Patching.pair e s a rfl
  let i := (product_square A (exponential A B)).flip
  apply congrArg ((SheafFunction.evaluation A B).hom.app X)
  apply Prod.ext
  · exact (congrArg (fun m => atLabel m z) i.isoPullback_inv_snd).trans (Patching.pair_right e s a rfl)
  · exact (congrArg (fun m => atLabel m z) i.isoPullback_inv_fst).trans (Patching.pair_left e s a rfl)

theorem read_write (s : Value (functions A B) X I) :
    readAt (atLabel (write A B).left s) = s := by
  let t : rep X ⟶ exponential A B := ⟨yonedaEquiv.symm s⟩
  have h : action (atLabel (write A B).left s) = uncurry t := by
    rw [uncurry_evaluation]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro z
    change useAt (move (atLabel (write A B).left s) z.2.op (𝟙 I)) z.1 = _
    rw [← label_move, write_use]
    rfl
  rw [readAt, h, eta]
  exact yonedaEquiv.apply_symm_apply _

def comparison (A B : Obj) : (exp A B).left ≅ functions A B where
  hom := toSheaf A B
  inv := (write A B).left
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro s
    refine app_ext (atLabel (write A B).left (atLabel (toSheaf A B) s)) s rfl ?_
    intro Y J f k a h d
    change useAt (move (atLabel (write A B).left (atLabel (toSheaf A B) s)) f k) a =
      useAt (move s f k) a
    rw [← label_move, ← label_move]
    exact (write_use (atLabel (toSheaf A B) (move s f k)) a).trans (beta (move s f k) a)
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact read_write x

variable {P : Obj}
def curry (f : product A P ⟶ B) : lift P ⟶ (exp A B).left :=
  embed.map (SheafFunction.curry f).hom ≫ (comparison A B).inv

theorem apply_curry (f : product A P ⟶ B) {X : Siteᵒᵖ} {I : Cubeᵒᵖ}
    (x : Value (lift P) X I) (a : A.obj.obj X) :
    useAt (atLabel (curry f) x) a = f.hom.app X (a, x) :=
  (write_use (atLabel (embed.map (SheafFunction.curry f).hom) x) a).trans
    (SheafFunction.evaluation_curry_apply f X a x)

end SquareKit.Cubical.SmoothModes.ConstantCube
