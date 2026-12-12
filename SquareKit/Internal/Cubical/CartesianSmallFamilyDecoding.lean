import SquareKit.Internal.PresheafFamilyClassification
import SquareKit.Internal.Cubical.CartesianSmallFamilyCodes

/-! Evaluation of a code at the identity cube. The decoding fibers remain in
Type u although their code context lives in Type (u+1). -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u

def representableGenericHom {I J : Cube} (f : J ⟶ I) :
    representableGeneric.{u} I ⟶
      (representableMap f).mapElements.obj (representableGeneric.{u} J) :=
  RepresentableClassification.representableGenericHom f

def CodeFiber {I : Cube} (A : SmallFamilyCode.{u} I) : Type u :=
  A.family.obj (representableGeneric I)

def decodeMap {x y : smallFamilyCodes.{u}.Elements} (f : x ⟶ y) : CodeFiber x.val → CodeFiber y.val :=
  fun a => cast (congrArg (fun A : SmallFamilyCode.{u} y.obj.unop => CodeFiber A) f.map_val)
    (x.val.family.map (representableGenericHom f.hom.unop) a)

/-- Forget selected filling data. Reindexing the underlying family is strict. -/
def underlyingFamily : localFamilySystem.{u}.dataFunctor ⟶
    RepresentableClassification.PresheafFamily.system.dataFunctor where
  app _ := TypeCat.ofHom LocalFamily.family
  naturality _ _ _ := rfl

open RepresentableClassification.PresheafFamily.Projection in
theorem decodeMap_id (x : smallFamilyCodes.{u}.Elements) (a : CodeFiber x.val) :
    decodeMap (𝟙 x) a = a :=
  ConcreteCategory.congr_hom ((decoder underlyingFamily).map_id x) a

open RepresentableClassification.PresheafFamily.Projection in
theorem decodeMap_comp {x y z : smallFamilyCodes.{u}.Elements} (f : x ⟶ y) (g : y ⟶ z)
    (a : CodeFiber x.val) : decodeMap (f ≫ g) a = decodeMap g (decodeMap f a) :=
  ConcreteCategory.congr_hom ((decoder underlyingFamily).map_comp f g) a

/-- The universal small decoding family uses small fibers over the larger code
context. It is an ordinary functor, without changing the native Family API. -/
def universalDecode : smallFamilyCodes.{u}.Elements ⥤ Type u where
  obj x := CodeFiber x.val
  map f := TypeCat.ofHom (decodeMap f)
  map_id x := by
    apply ConcreteCategory.hom_ext
    exact decodeMap_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact decodeMap_comp f g

/-- Both fibers and restrictions agree definitionally with ordinary decoding. -/
theorem universalDecode_eq :
    universalDecode.{u} =
      RepresentableClassification.PresheafFamily.Projection.decoder underlyingFamily := rfl

end SquareKit.Cubical.Cartesian
