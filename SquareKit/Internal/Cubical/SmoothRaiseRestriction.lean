import Mathlib.CategoryTheory.ShrinkYoneda
import SquareKit.Internal.Cubical.SmoothMixedCodes
import SquareKit.Internal.Cubical.SmoothTreeSize
import SquareKit.Internal.Cubical.SmoothTreeRaise

/-! Restrict a single choice of small representatives to each raised probe. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SplitPresheaf
universe u v
variable {P Q : Ordinary.{u}} {A W : Ordinary.{max u v}}
    {p : A ⟶ W} (hp : SmallFibers.{max u v, u} p) (s : raise.{u, v}.obj P ⟶ W)

def elements (P : Ordinary.{u}) : (flat.obj P).Elements ⥤ (flat.obj (raise.{u, v}.obj P)).Elements where
  obj x := (flat.obj (raise.obj P)).elementsMk x.obj ⟨x.val⟩
  map f := Functor.Elements.homMk f.hom (congrArg ULift.up f.map_val)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bounded (hp : SmallFibers.{max u v, u} p) : FunctorToTypes.Small.{u} (fiber p) :=
  fun x => @hp (op x.obj.unop.1) (op x.obj.unop.2) x.val

def family (hp : SmallFibers.{max u v, u} p) (s : raise.{u, v}.obj P ⟶ W) : Ty (flat.obj P) :=
  letI := bounded hp
  elements P ⋙ (flat.map s).mapElements ⋙ FunctorToTypes.shrink.{u} (fiber p)

abbrev total := presentation.functor.obj (extension (family hp s))
theorem move_flat {F : Base.{u}} {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    (x : Value (presentation.functor.obj F) X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move x f k = F.map (Quiver.Hom.op (f.unop, k.unop)) x := by
  let g : op (X.unop, I.unop) ⟶ op (Y.unop, I.unop) := Quiver.Hom.op (f.unop, 𝟙 _)
  let t : op (Y.unop, I.unop) ⟶ op (Y.unop, J.unop) := Quiver.Hom.op (𝟙 _, k.unop)
  have a : g ≫ t = Quiver.Hom.op (f.unop, k.unop) := by
    apply Quiver.Hom.unop_inj
    change (𝟙 _ ≫ f.unop, k.unop ≫ 𝟙 _) = _
    simp
  rw [← a, F.map_comp]
  rfl

def plain (P : Ordinary.{u}) : presentation.functor.obj (flat.obj P) ≅ P where
  hom := transformation (fun x => x) (fun x f k => (move_flat (F := flat.obj P) x f k).symm)
  inv := transformation (fun x => x) (fun x f k => move_flat (F := flat.obj P) x f k)
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev proj : total hp s ⟶ P := display (family hp s) ≫ (plain P).hom

def read {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (z : Value P X I) :
    {a : Value A X I // atLabel p a = atLabel s ⟨z⟩} ≃
      (family hp s).obj ((flat.obj P).elementsMk (op (X.unop, I.unop)) z) :=
  letI := bounded hp
  equivShrink.{u} ((fiber p).obj ((flat.obj W).elementsMk (op (X.unop, I.unop)) (atLabel s ⟨z⟩)))

def front : raise.obj (total hp s) ⟶ A :=
  transformation (fun x => ((read hp s x.down.1).symm x.down.2).val) (by
    intro X Y I J x f k
    let D := extension (family hp s)
    have m : (move x f k).down = D.map (Quiver.Hom.op (f.unop, k.unop)) x.down :=
      move_flat (F := D) x.down f k
    refine Eq.trans ?_ (congrArg (fun y : Value (total hp s) Y J =>
      ((read hp s y.1).symm y.2).val) m.symm)
    symm
    exact congrArg Subtype.val ((read hp s (X := Y) (I := J)
      (D.map (Quiver.Hom.op (f.unop, k.unop) : op (X.unop, I.unop) ⟶ op (Y.unop, J.unop)) x.down).1)
        |>.symm_apply_apply _))

theorem square : IsPullback (front hp s) (raise.map (proj hp s)) p s := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨ConcreteCategory.hom_ext _ _ (fun x =>
    ((read hp s (X := X) (I := I) x.down.1).symm x.down.2).property), ?_, ?_⟩
  · rintro ⟨⟨x, a⟩⟩ ⟨⟨y, b⟩⟩ h
    have t : x = y := congrArg ULift.down h.2
    subst y
    exact congrArg (fun z => ULift.up (Sigma.mk x z)) ((read hp s (X := X) (I := I) x).symm.injective
      (Subtype.ext h.1))
  · intro a z h
    let r := read hp s (X := X) (I := I) z.down
    exact ⟨⟨⟨z.down, r ⟨a, h⟩⟩⟩, congrArg Subtype.val (r.symm_apply_apply ⟨a, h⟩), rfl⟩
end SquareKit.Cubical.SmoothModes.Mixed.Wide
