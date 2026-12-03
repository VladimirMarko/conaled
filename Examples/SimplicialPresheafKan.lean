import SquareKit.SimplicialPresheafKanCoherence
/-! A genuinely nonrepresentable coproduct and its transport through ordinary Lan. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open SquareKit.SimplicialPresheaf
universe a b v
namespace Examples.SimplicialPresheafKan
variable {C : Type a} [Category.{b} C]
def boolPSh : PSh.{a,b,v} (C := C) :=
  (Functor.const Cᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{max a b v} Bool))
def constantBool (F : PSh.{a,b,v} (C := C)) (b : Bool) : F ⟶ boolPSh.{a,b,v} where
  app X := { app n := ↾fun _ ↦ ULift.up b }
lemma coproduct_not_representable [HasInitial C] (X Y : C) :
    IsEmpty (SquareKit.SimplicialPresheaf.repr.{a,b,v} X ⨿ SquareKit.SimplicialPresheaf.repr X ≅
      SquareKit.SimplicialPresheaf.repr Y) := by
  constructor
  intro e
  let Z := ⊥_ C
  let n := op (SimplexCategory.mk 0)
  let p : ((SquareKit.SimplicialPresheaf.repr.{a,b,v} X).obj (op Z)).obj n :=
    ULift.up (initial.to X)
  let f := (coprod.inl : SquareKit.SimplicialPresheaf.repr.{a,b,v} X ⟶
    SquareKit.SimplicialPresheaf.repr X ⨿ SquareKit.SimplicialPresheaf.repr X)
  let g := (coprod.inr : SquareKit.SimplicialPresheaf.repr.{a,b,v} X ⟶
    SquareKit.SimplicialPresheaf.repr X ⨿ SquareKit.SimplicialPresheaf.repr X)
  have he : ((e.hom.app (op Z)).app n) (((f.app (op Z)).app n) p) =
      ((e.hom.app (op Z)).app n) (((g.app (op Z)).app n) p) := by
    apply ULift.ext
    exact initial.hom_ext _ _
  have h := congrArg (fun z ↦ ((e.inv.app (op Z)).app n) z) he
  have hh : ((f.app (op Z)).app n) p = ((g.app (op Z)).app n) p := by
    simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, e.hom_inv_id, Category.comp_id,
      NatTrans.id_app, ConcreteCategory.id_apply] using h
  let k := coprod.desc (constantBool (SquareKit.SimplicialPresheaf.repr.{a,b,v} X) false)
    (constantBool (SquareKit.SimplicialPresheaf.repr.{a,b,v} X) true)
  have hhh := congrArg (fun z ↦ ((k.app (op Z)).app n) z) hh
  have : (ULift.up false : ULift.{max a b v} Bool) = ULift.up true := by
    simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, f, g, k,
      constantBool, boolPSh] at hhh
  exact Bool.false_ne_true (congrArg ULift.down this)
section Transport
open SquareKit.SimplicialPresheaf.Kan
variable {D : Type a} [Category.{b} D] (L : C ⥤ D)
/-- The nonrepresentable coproduct is sent to the corresponding two copies at the new index. -/
def transportedDouble (X : C) :
    (left.{a,b,v} L).obj (SquareKit.SimplicialPresheaf.repr X ⨿ SquareKit.SimplicialPresheaf.repr X) ≅
      SquareKit.SimplicialPresheaf.repr (L.obj X) ⨿ SquareKit.SimplicialPresheaf.repr (L.obj X) :=
  coprodIso L _ _ ≪≫ coprod.mapIso (reprIso L X) (reprIso L X)

/-- Transport remains genuinely nonrepresentable, for every functor between such index categories. -/
theorem transportedDouble_not_representable [HasInitial D] (X : C) (Y : D) :
    IsEmpty ((left.{a,b,v} L).obj (SquareKit.SimplicialPresheaf.repr X ⨿ SquareKit.SimplicialPresheaf.repr X) ≅
      SquareKit.SimplicialPresheaf.repr Y) :=
  ⟨fun e ↦ (coproduct_not_representable (L.obj X) Y).false ((transportedDouble L X).symm ≪≫ e)⟩

/-- Arbitrary maps out of the transported coproduct are determined by its two transported injections. -/
example {F G : PSh.{a,b,v} (C := C)} {H : PSh.{a,b,v} (C := D)}
    (f g : (left L).obj (F ⨿ G) ⟶ H)
    (hl : (left L).map coprod.inl ≫ f = (left L).map coprod.inl ≫ g)
    (hr : (left L).map coprod.inr ≫ f = (left L).map coprod.inr ≫ g) : f = g :=
  coprod_hom_ext L f g hl hr
end Transport
/-- A nonidentity index functor on the full category of types exercises the construction. -/
example (Y : Type) :
    IsEmpty ((Kan.left.{1,0,v} ((Functor.const (Type)).obj Bool)).obj
      (SquareKit.SimplicialPresheaf.repr PUnit ⨿ SquareKit.SimplicialPresheaf.repr PUnit) ≅
        SquareKit.SimplicialPresheaf.repr Y) :=
  transportedDouble_not_representable ((Functor.const (Type)).obj Bool) PUnit Y
end Examples.SimplicialPresheafKan
