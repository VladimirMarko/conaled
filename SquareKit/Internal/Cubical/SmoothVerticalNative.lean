import SquareKit.Internal.Cubical.CartesianPaths
import SquareKit.Internal.Cubical.SmoothVerticalPath
import SquareKit.Internal.Cubical.HomotopyEquivalences

/-! Identify the fiber of the vertical path projection with the
native homogeneous path family at each smooth stage. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W : Ordinary.{u}} {q : A ⟶ W} {a : Bool → (W ⟶ A)}
  (ha : ∀ b, a b ≫ q = 𝟙 W)

theorem move_cube (x : Value A X I) (k : I ⟶ J) :
    move x (𝟙 X) k = (A.obj X).map k x := by
  unfold move
  rw [A.map_id]
  rfl

def sectionAt (ha : ∀ b, a b ≫ q = 𝟙 W) (X : Siteᵒᵖ) (b : Bool) :
    Term (fiberAt q X) where
  val x := ⟨atLabel (a b) x.val, congrArg (fun f => atLabel f x.val) (ha b)⟩
  property {x y} f := by
    apply Subtype.ext
    exact (NatTrans.naturality_apply ((a b).app X) f.hom x.val).symm.trans
      (congrArg (atLabel (a b)) f.map_val)

abbrev nativePath (ha : ∀ b, a b ≫ q = 𝟙 W) (X : Siteᵒᵖ) :=
  homogeneousPath (fiberAt q X) (sectionAt ha X false) (sectionAt ha X true)

variable {x y : (W.obj X).Elements}

def restrictPath (t : (fiberAt (proj q a) X).obj x) (f : x ⟶ y) : Path q a X y.obj :=
  ((paths q a).obj X).map f.hom t.val

theorem restrictPath_base (t : (fiberAt (proj q a) X).obj x) (f : x ⟶ y) :
    (restrictPath t f).base = y.val :=
  ((fiberAt (proj q a) X).map f t).property

def toNative (ha : ∀ b, a b ≫ q = 𝟙 W) (t : (fiberAt (proj q a) X).obj x) :
    (nativePath ha X).obj x :=
  ⟨{
    val := fun {y} f r => ⟨(restrictPath t f).eval r.down,
      ((restrictPath t f).eval_over _).trans (restrictPath_base t f)⟩
    naturality := fun {y z} f g r => by
      apply Subtype.ext
      have e := (restrictPath t f).eval_move r.down (𝟙 X) g.hom
      rw [move_cube, move_cube (A := paths q a) (restrictPath t f) g.hom] at e
      refine e.trans ?_
      exact congrArg (fun d : Path q a X z.obj => d.eval (Cube.comp g.hom.unop r.down))
        (ConcreteCategory.congr_hom (((paths q a).obj X).map_comp f.hom g.hom).symm t.val)
    }, fun f => by
      constructor
      · exact Subtype.ext (((restrictPath t f).boundary false).trans
          (congrArg (atLabel (a false)) (restrictPath_base t f)))
      · exact Subtype.ext (((restrictPath t f).boundary true).trans
          (congrArg (atLabel (a true)) (restrictPath_base t f)))⟩

def toNativeMap (ha : ∀ b, a b ≫ q = 𝟙 W) (X : Siteᵒᵖ) :
    fiberAt (proj q a) X ⟶ nativePath ha X where
  app _ := TypeCat.ofHom (toNative ha)
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    apply PiElement.ext
    intro z g r
    apply Subtype.ext
    exact congrArg (fun d : Path q a X z.obj => d.eval r.down)
      (ConcreteCategory.congr_hom (((paths q a).obj X).map_comp f.hom g.hom).symm t.val)

def atFresh (t : (nativePath ha X).obj x) : Value A X (next x.obj) :=
  (intervalEvaluate t.val).val

theorem atFresh_over (t : (nativePath ha X).obj x) :
    atLabel q (atFresh ha t) = move x.val (𝟙 X) (dropOpp x.obj) := by
  rw [move_cube]
  exact (intervalEvaluate t.val).property

theorem atFresh_read (t : (nativePath ha X).obj x) (f : x ⟶ y) (r : Chain.Weight y.obj) :
    (A.obj X).map (intervalArgument f ⟨r⟩).hom (atFresh ha t) = (t.val.val f ⟨r⟩).val := by
  exact congrArg (fun p => (p.val f ⟨r⟩).val) (intervalReconstruct_evaluate t.val)

def fromNative (t : (nativePath ha X).obj x) : (fiberAt (proj q a) X).obj x :=
  ⟨⟨x.val, atFresh ha t, atFresh_over ha t, fun b => by
    rw [move_cube]
    refine (atFresh_read ha t (𝟙 x) (Cube.endpoint _ b)).trans ?_
    cases b
    · exact congrArg Subtype.val (t.property (𝟙 x)).1
    · exact congrArg Subtype.val (t.property (𝟙 x)).2⟩, rfl⟩

theorem fromNative_toNative (t : (fiberAt (proj q a) X).obj x) :
    fromNative ha (toNative ha t) = t := by
  apply Subtype.ext
  refine Path.ext t.property.symm ?_
  have e := recover_body (q := q) (a := a) t.val
  rw [move_cube (A := paths q a) t.val _] at e
  exact e

theorem toNative_fromNative (t : (nativePath ha X).obj x) :
    toNative ha (fromNative ha t) = t := by
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  apply Subtype.ext
  refine Eq.trans ?_ (atFresh_read ha t f r.down)
  change (restrictPath (fromNative ha t) f).eval r.down = _
  have e : restrictPath (fromNative ha t) f = (fromNative ha t).val.act (𝟙 X) f.hom :=
    (move_cube (A := paths q a) _ _).symm.trans (Path.move_eq _ _ _)
  rw [e, Path.eval]
  simp only [Path.act, move_move, Category.id_comp]
  rw [move_cube]
  have h : step f.hom ≫ specializeOpp y.obj r.down = (intervalArgument f ⟨r.down⟩).hom := by
    apply Quiver.Hom.unop_inj
    change Cube.graph r.down ≫ Cube.extensionMap f.hom.unop = Cube.pair f.hom.unop r.down
    apply Cube.pair_ext
    · rw [Category.assoc, Cube.extensionMap_drop, ← Category.assoc, Cube.graph_drop,
        Category.id_comp, Cube.pair_drop_cat]
    · simp
  rw [h]
  rfl

def nativeIso (ha : ∀ b, a b ≫ q = 𝟙 W) (X : Siteᵒᵖ) :
    fiberAt (proj q a) X ≅ nativePath ha X :=
  NatIso.ofComponents (fun x => (Equiv.toIso {
    toFun := toNative ha (x := x)
    invFun := fromNative ha
    left_inv := fromNative_toNative ha
    right_inv := toNative_fromNative ha
  })) (fun f => (toNativeMap ha X).naturality f)

theorem nativeIso_smooth (f : X ⟶ Y) (t : (nativePath ha X).obj x) (g : x ⟶ y)
    (s : Chain.Weight y.obj) :
    let u := (StageBox.fiberMap (proj q a) f).app x ((nativeIso ha X).inv.app x t)
    let p := (nativeIso ha Y).hom.app ((W.map f).mapElements.obj x) u
    (p.val.val ((W.map f).mapElements.map g) ⟨s⟩).val =
      StageBox.send (W := A) f (t.val.val g ⟨s⟩).val := by
  intro u p
  let b := (nativeIso ha X).inv.app x t
  have e := (restrictPath b g).eval_move s f (𝟙 y.obj)
  have h : Cube.comp (𝟙 y.obj).unop s = s := @Category.id_comp Cube _ y.obj.unop ⟨1⟩ s
  rw [h] at e
  have r : (restrictPath b g).eval s = (t.val.val g ⟨s⟩).val := by
    let read : (nativePath ha X).obj x → Value A X y.obj := fun v => (v.val.val g ⟨s⟩).val
    exact congrArg read (toNative_fromNative ha t)
  rw [r] at e
  have m : restrictPath (x := (W.map f).mapElements.obj x) (q := q) (a := a) u
      ((W.map f).mapElements.map g) = move (W := paths q a) (restrictPath b g) f (𝟙 y.obj) := by
    unfold move
    rw [((paths q a).obj Y).map_id]
    exact NatTrans.naturality_apply ((paths q a).map f) g.hom b.val |>.symm
  refine (congrArg (fun z : Path q a Y y.obj => z.eval s) m).trans (e.symm.trans ?_)
  unfold move
  rw [(A.obj Y).map_id]
  rfl

end SquareKit.Cubical.SmoothModes.Vertical
