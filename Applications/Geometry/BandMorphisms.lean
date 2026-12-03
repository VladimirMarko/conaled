import Applications.Geometry.BandStalk

/-! # Intrinsic morphisms of null-enriched spaces

Maps consist of native sheaf morphisms preserving section nullity. Their
native stalk maps preserve the independently constructed stalk relation.
Unit reflection then defines the category of locally banded spaces.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open PointedMonoidAlgebra Applications.Matroid.Coefficients
universe u
namespace BandSpace

/-- The actual band-valued sheafed space associated to an enrichment. -/
def Enrichment.sheafedSpace {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    SheafedSpace.{u+1,u,u} BandCat.{u} where
  carrier := X.carrier
  presheaf := E.presheaf
  IsSheaf := E.isSheaf

/-- Null preservation enriches an actual monoid sheafed-space map. -/
structure Map {X Y : PointedMonoidScheme.Space.{u}} (E : Enrichment X) (D : Enrichment Y) where
  hom : X ⟶ Y
  map_null (U : Opens Y) {s : Multiset (D.obj U)} : IsNull s →
    @IsNull (E.obj ((Opens.map hom.hom.base).obj U)) inferInstance
      (s.map (hom.hom.c.app (op U)))

namespace Map
variable {X Y Z : PointedMonoidScheme.Space.{u}}
variable {E : Enrichment X} {D : Enrichment Y} {K : Enrichment Z}

@[ext] theorem ext {f g : Map E D} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

/-- The comparison to native band sheafed-space morphisms includes varying bases. -/
def toBand (f : Map E D) : E.sheafedSpace ⟶ D.sheafedSpace :=
  InducedCategory.homMk {
    base := f.hom.hom.base
    c := {
      app U := { f.hom.hom.c.app U with map_null := f.map_null U.unop }
      naturality _U _V i := Hom.ext fun x =>
        congrArg (fun h => h x) (f.hom.hom.c.naturality i) } }

/-- Forgetting a native band map retains its component null preservation. -/
def ofBand (f : E.sheafedSpace ⟶ D.sheafedSpace) : Map E D where
  hom := InducedCategory.homMk {
    base := f.hom.base
    c := {
      app U := (f.hom.c.app U).toMonoidWithZeroHom
      naturality _U _V i := congrArg (fun h => h.toMonoidWithZeroHom) (f.hom.c.naturality i) } }
  map_null U {_s} h := (f.hom.c.app (op U)).map_null h

/-- Morphisms over arbitrary continuous base maps are recovered in both directions. -/
def bandEquiv : Map E D ≃ (E.sheafedSpace ⟶ D.sheafedSpace) where
  toFun := toBand
  invFun := ofBand
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identity preserves nullity on every open. -/
def id (E : Enrichment X) : Map E E := ofBand (𝟙 E.sheafedSpace)

/-- Composition is the native composition, enriched by component null preservation. -/
def comp (f : Map E D) (g : Map D K) : Map E K := ofBand (f.toBand ≫ g.toBand)

@[simp] theorem id_hom (E : Enrichment X) : (id E).hom = 𝟙 X := rfl
@[simp] theorem comp_hom (f : Map E D) (g : Map D K) : (comp f g).hom = f.hom ≫ g.hom := rfl
@[simp] theorem toBand_id (E : Enrichment X) : (id E).toBand = 𝟙 E.sheafedSpace := rfl
@[simp] theorem toBand_comp (f : Map E D) (g : Map D K) :
    (comp f g).toBand = f.toBand ≫ g.toBand := rfl

/-- Each component is a band Hom between the actual section objects. -/
def app (f : Map E D) (U : Opens Y) : Hom (D.obj U) (E.obj ((Opens.map f.hom.hom.base).obj U)) where
  __ := f.hom.hom.c.app (op U)
  map_null := f.map_null U

/-- Native stalk maps preserve the common-neighborhood null witnesses. -/
def stalkMap (f : Map E D) (x : X) : Hom (Stalk D (f.hom.hom.base x)) (Stalk E x) where
  __ := f.hom.hom.stalkMap x
  map_null := by
    rintro s ⟨U,hU,t,ht,rfl⟩
    refine ⟨(Opens.map f.hom.hom.base).obj U,hU,t.map (f.app U),(f.app U).map_null ht,?_⟩
    rw [Multiset.map_map,Multiset.map_map]
    congr 1
    funext a
    exact (PresheafedSpace.stalkMap_germ_apply f.hom.hom U x hU a).symm

@[simp] theorem stalkMap_germ (f : Map E D) (U : Opens Y) (x : X)
    (hx : f.hom.hom.base x ∈ U) (a : D.obj U) :
    f.stalkMap x (germ D U (f.hom.hom.base x) hx a) =
      germ E ((Opens.map f.hom.hom.base).obj U) x hx (f.app U a) :=
  PresheafedSpace.stalkMap_germ_apply f.hom.hom U x hx a

end Map

/-- A native monoid sheafed space equipped with its local band nullity. -/
structure Space where
  toMonoid : PointedMonoidScheme.Space.{u}
  enrichment : Enrichment toMonoid

/-- Intrinsic locally banded-space maps reflect units on actual native stalk maps. -/
structure Hom (X Y : Space.{u}) extends Map X.enrichment Y.enrichment where
  isLocal : PointedMonoidScheme.IsLocal hom

namespace Hom
@[ext] theorem ext {X Y : Space.{u}} {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  have hm : f.toMap = g.toMap := Map.ext h
  cases f; cases g; cases hm; rfl
end Hom

instance : Category Space.{u} where
  Hom := Hom
  id X := { Map.id X.enrichment with isLocal := PointedMonoidScheme.isLocal_id X.toMonoid }
  comp f g := { Map.comp f.toMap g.toMap with
    isLocal := PointedMonoidScheme.isLocal_comp f.isLocal g.isLocal }
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The native monoid forgetful functor is faithful, without reflecting isomorphisms. -/
def toMonoid : Space.{u} ⥤ PointedMonoidScheme.Space.{u} where
  obj X := X.toMonoid
  map f := f.hom

instance : toMonoid.Faithful where
  map_injective h := Hom.ext h

/-- Native band-valued sheafed spaces associated to locally banded spaces. -/
def toBand : Space.{u} ⥤ SheafedSpace.{u+1,u,u} BandCat.{u} where
  obj X := X.enrichment.sheafedSpace
  map f := f.toMap.toBand

instance : toBand.Faithful where
  map_injective {X Y} f g h := by
    apply Hom.ext
    exact congrArg Map.hom (Map.bandEquiv.injective h)

/-- An arbitrary native band sheafed space has the corresponding local enrichment. -/
def Space.ofBand (X : SheafedSpace.{u+1,u,u} BandCat.{u}) : Space.{u} where
  toMonoid := forgetSpace X.sheaf
  enrichment := ofSheaf X.sheaf

@[simp] theorem Space.toBand_ofBand (X : SheafedSpace.{u+1,u,u} BandCat.{u}) :
    toBand.obj (Space.ofBand X) = X := rfl

@[simp] theorem Space.ofBand_toBand (X : Space.{u}) :
    Space.ofBand (toBand.obj X) = X := rfl

/-- Unit reflection is imposed on the same intrinsic stalk map that preserves nullity. -/
instance {X Y : Space.{u}} (f : X ⟶ Y) (x : X.toMonoid) :
    IsLocalHom (f.toMap.stalkMap x).toMonoidWithZeroHom := f.isLocal x

end BandSpace
