import SquareKit.SmoothDualCover
import SquareKit.SmoothOpenOverlap
import SquareKit.SmoothOpenCoordinates
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! Reduction on split nil thickenings. Arrows are all smooth maps of the
underlying presentations. Neither the lift nor augmentation is part of an arrow. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.FormalOpen
open CategoryTheory Opposite SmoothAlgebra SmoothPresentationSite EuclideanOpen

/-- A split nil thickening of a principal Euclidean open. -/
structure Chart where
  base : Domain
  algebra : Code
  augment : algebra ⟶ code base
  lift : code base ⟶ algebra
  split : lift ≫ augment = 𝟙 _
  nil : ∀ a, IsNilpotent (a - smoothMap lift (smoothMap augment a))

abbrev Formal := InducedCategory Site (fun X : Chart => op X.algebra)

def ordinary : Domain ⥤ Formal where
  obj U := (show Chart from ⟨U, code U, 𝟙 _, 𝟙 _, Category.id_comp _, fun a => by
    change IsNilpotent (a - a)
    rw [sub_self]
    exact ⟨1, pow_one _⟩⟩)
  map f := InducedCategory.homMk (toSite.map f)
  map_id U := by apply InducedCategory.homEquiv.injective; exact toSite.map_id U
  map_comp f g := by apply InducedCategory.homEquiv.injective; exact toSite.map_comp f g

theorem nil_zero (U : Domain) {a : Carrier (code U)} (ha : IsNilpotent a) : a = 0 := by
  apply (Localization.toOpen_bijective U.defining).injective
  have e := ha.map (Localization.toOpen U.defining).toAlgHom
  change (Localization.toOpen U.defining).toAlgHom a =
    (Localization.toOpen U.defining).toAlgHom 0
  rw [map_zero]
  apply Subtype.ext
  funext x
  exact (e.map ((Pi.evalRingHom _ x).comp (functionAlgebra U).val.toRingHom)).eq_zero

theorem factor {U : Domain} (X : Chart) (f : X.algebra ⟶ code U) :
    X.augment ≫ X.lift ≫ f = f := by
  apply Hom.ext
  intro a
  have h := X.nil a
  have e := nil_zero U (h.map (smoothMap f).toAlgHom)
  rw [map_sub, sub_eq_zero] at e
  exact e.symm

abbrev underlying : Formal ⥤ Site := inducedFunctor (fun X : Chart => op X.algebra)

/-- Ordinary test charts kill the nil kernel. The inverse uses augmentation. -/
def homEquiv (U : Domain) (X : Formal) :
    (ordinary.obj U ⟶ X) ≃ (U ⟶ Chart.base X) where
  toFun f := toSiteFullyFaithful.preimage (Chart.lift X ≫ (underlying.map f).unop).op
  invFun g := InducedCategory.homMk (Chart.augment X ≫ (toSite.map g).unop).op
  left_inv f := by
    apply InducedCategory.homEquiv.injective
    change (Chart.augment X ≫ (toSite.map (toSiteFullyFaithful.preimage _)).unop).op =
      underlying.map f
    erw [toSiteFullyFaithful.map_preimage]
    exact congrArg Quiver.Hom.op (factor X (underlying.map f).unop)
  right_inv g := by
    change toSiteFullyFaithful.preimage
      (Chart.lift X ≫ Chart.augment X ≫ (toSite.map g).unop).op = g
    erw [← Category.assoc, Chart.split, Category.id_comp]
    exact toSiteFullyFaithful.preimage_map g

theorem natural (U V : Domain) (X : Formal) (f : U ⟶ V) (g : ordinary.obj V ⟶ X) :
    homEquiv U X (ordinary.map f ≫ g) = f ≫ homEquiv V X g := by
  apply toSiteFullyFaithful.map_injective
  rw [toSite.map_comp]
  simp only [homEquiv, Equiv.coe_fn_mk]
  erw [toSiteFullyFaithful.map_preimage, toSiteFullyFaithful.map_preimage]
  rfl

def reduction : Formal ⥤ Domain :=
  Adjunction.rightAdjointOfEquiv (F := ordinary) (G_obj := Chart.base) homEquiv natural

def adj : ordinary ⊣ reduction :=
  Adjunction.adjunctionOfEquivRight (F := ordinary) (G_obj := Chart.base) homEquiv natural

/-- Precomposition with reduction is right adjoint to restriction on presheaves. -/
def restrictAdj (D : Type*) [Category* D] :
    (Functor.whiskeringLeft _ _ D).obj ordinary.op ⊣
      (Functor.whiskeringLeft _ _ D).obj reduction.op :=
  adj.op.whiskerLeft D

def fullyFaithful : ordinary.FullyFaithful where
  preimage f := toSiteFullyFaithful.preimage (underlying.map f)
  map_preimage f := InducedCategory.homEquiv.injective
    (toSiteFullyFaithful.map_preimage (underlying.map f))
  preimage_map f := toSiteFullyFaithful.preimage_map f

theorem counit (X : Formal) : underlying.map (adj.counit.app X) = (Chart.augment X).op :=
  by
    change (Chart.augment X ≫ (toSite.map (𝟙 X.base)).unop).op = _
    erw [toSite.map_id]
    rfl

theorem reduction_map {X Y : Formal} (f : X ⟶ Y) :
    (toSite.map (reduction.map f)).unop =
      Chart.lift Y ≫ (underlying.map f).unop ≫ Chart.augment X := by
  change (toSite.map (toSiteFullyFaithful.preimage
    (Y.lift ≫ (underlying.map f).unop ≫ X.augment ≫ (toSite.map (𝟙 X.base)).unop).op)).unop = _
  erw [toSiteFullyFaithful.map_preimage, toSite.map_id]
  rfl

open SmoothOpenSite SmoothGeometricKL

/-- Use the existing dual presentation with its actual reduction and scalar inclusion. -/
abbrev dualChart (U : Domain) : Formal := show Chart from
  { base := U
    algebra := dual (code U)
    augment := dualZero _
    lift := inl _
    split := inl_dualZero _
    nil := dual_nilpotent_difference _ }

/-- A principal overlap still tests maps from all thickened charts. -/
theorem overlap_pullback (U : Domain) (g h : freeAlgebra U.dimension) :
    IsPullback (ordinary.map (overlapLeft U g h)) (ordinary.map (overlapRight U g h))
      (ordinary.map (subInclusion U g)) (ordinary.map (subInclusion U h)) := by
  apply IsPullback.of_map_of_faithful underlying
  exact overlap_site_pullback U g h

/-- All smooth maps into the ordinary line, including infinitesimal displacements. -/
def lineEquiv (X : Formal) :
    (X ⟶ ordinary.obj (full 1)) ≃ Carrier X.algebra where
  toFun f := fullHomEquiv 1 X.algebra (underlying.map f).unop 0
  invFun a := InducedCategory.homMk ((fullHomEquiv 1 X.algebra).symm (fun _ => a)).op
  left_inv f := by
    apply InducedCategory.homEquiv.injective
    apply Quiver.Hom.unop_inj
    apply (fullHomEquiv 1 X.algebra).injective
    exact (Equiv.apply_symm_apply _ _).trans (funext fun i =>
      congrArg (fullHomEquiv 1 X.algebra (underlying.map f).unop) (Subsingleton.elim 0 i))
  right_inv a := congrFun ((fullHomEquiv 1 X.algebra).apply_symm_apply (fun _ => a)) 0

theorem line_comp {X Y : Formal} (f : X ⟶ Y) (g : Y ⟶ ordinary.obj (full 1)) :
    lineEquiv X (f ≫ g) = smoothMap (underlying.map f).unop (lineEquiv Y g) := rfl

/-- The chosen section of the algebra augmentation gives an objectwise projection. -/
def projection (X : Formal) : X ⟶ ordinary.obj X.base :=
  InducedCategory.homMk X.lift.op

end SquareKit.FormalOpen
