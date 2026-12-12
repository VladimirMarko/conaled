import SquareKit.Internal.Cubical.Interval
import SquareKit.Internal.Cubical.CubeProductFunctor
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Adjoining a fresh coordinate is exponentiation by the represented interval. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.Presheaf.Tiny
open CategoryTheory Opposite Cube
universe u
variable {X Y : Context.{u}}

def times : Context.{u} ⥤ Context.{u} where
  obj X := total (interval X)
  map {_ Y} f := liftSub (interval Y) f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev shift := (Functor.whiskeringLeft Cubeᵒᵖ Cubeᵒᵖ (Type u)).obj extension.op

abbrev forget (I : Cubeᵒᵖ) := (show extend I.unop ⟶ I.unop from drop I.unop).op

def curry (f : total (interval X) ⟶ Y) : X ⟶ shift.obj Y where
  app I := TypeCat.ofHom fun x => f.app (op (extend I.unop))
    ⟨X.map (forget I) x, ULift.up (fresh I.unop)⟩
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := f.naturality_apply (extensionMap k.unop).op
      ⟨X.map (forget I) x, ULift.up (fresh I.unop)⟩
    refine Eq.trans ?_ e
    refine congrArg (f.app (op (extend J.unop))) ?_
    apply Sigma.ext
    · exact (X.map_comp_apply k (forget J) x).symm.trans
        ((congrArg (fun t => X.map t x) (show k ≫ forget J =
          forget I ≫ (extensionMap k.unop).op from Quiver.Hom.unop_inj (extensionMap_drop k.unop).symm)).trans
        (X.map_comp_apply _ _ x))
    · apply heq_of_eq
      exact congrArg ULift.up (extensionMap_fresh k.unop).symm

def uncurry (g : X ⟶ shift.obj Y) : total (interval X) ⟶ Y where
  app I := TypeCat.ofHom fun x => Y.map (graph x.2.down).op (g.app I x.1)
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    change Y.map (graph (k.unop ≫ x.2.down)).op (g.app J (X.map k x.1)) =
      Y.map k (Y.map (graph x.2.down).op (g.app I x.1))
    rw [g.naturality_apply]
    change Y.map _ (Y.map (extensionMap k.unop).op _) = _
    refine (Y.map_comp_apply (extensionMap k.unop).op (graph (k.unop ≫ x.2.down)).op
      (g.app I x.1)).symm.trans ?_
    exact (congrArg (fun t => Y.map t.op (g.app I x.1)) (graph_naturality k.unop x.2.down)).trans
      (Y.map_comp_apply (graph x.2.down).op k _)

theorem uncurry_curry (f : total (interval X) ⟶ Y) : uncurry (curry f) = f := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x, ⟨r⟩⟩ := x
  have h : forget I ≫ (graph r).op = 𝟙 I := Quiver.Hom.unop_inj (graph_drop r)
  refine (f.naturality_apply (graph r).op ⟨X.map (forget I) x, ULift.up (fresh I.unop)⟩).symm.trans ?_
  apply congrArg (f.app I)
  apply Sigma.ext
  · exact (X.map_comp_apply (forget I) (graph r).op x).symm.trans (by rw [h, X.map_id])
  · exact heq_of_eq (congrArg ULift.up (graph_fresh r))

theorem curry_uncurry (g : X ⟶ shift.obj Y) : curry (uncurry g) = g := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let j := graph (fresh I.unop)
  have h : (extensionMap (drop I.unop)).op ≫ j.op = 𝟙 _ := by
    apply Quiver.Hom.unop_inj
    change j ≫ extensionMap (drop I.unop) = 𝟙 _
    apply pair_ext <;> simp [j]
    rw [← Category.assoc, graph_drop, Category.id_comp]
  refine (congrArg (Y.map j.op) (g.naturality_apply (forget I) x)).trans ?_
  exact (Y.map_comp_apply (extensionMap (drop I.unop)).op j.op (g.app I x)).symm.trans
    (by rw [h, Y.map_id])

def exponential : times.{u} ⊣ shift :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => ⟨curry, uncurry, uncurry_curry, curry_uncurry⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

def tiny := extension.op.ranAdjunction (Type u)
end SquareKit.Cubical.Presheaf.Tiny
