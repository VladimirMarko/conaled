import SquareKit.HomwisePrestackification.Universal
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.Grp.Basic

/-! # One-object group presheaves as native inputs -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification.GroupPresheaf

open CategoryTheory Opposite Bicategory
open Pseudofunctor.LocallyDiscreteOpToCat
open StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

variable {C : Type} [Category.{0} C]

/-- The native one-object groupoid pseudofunctor of a group presheaf. -/
def input (G : Cᵒᵖ ⥤ GrpCat.{0}) : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat).toPseudofunctor'

instance (G : Cᵒᵖ ⥤ GrpCat.{0}) (X : C) : IsGroupoid ((input G).obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid (SingleObj (G.obj (op X))))

/-- The native slice hom presheaf is the restricted underlying group presheaf. -/
def homIso (G : Cᵒᵖ ⥤ GrpCat.{0}) {X : C} (M N : (input G).obj (.mk (op X))) :
    (input G).presheafHom M N ≅ (Over.forget X).op ⋙ G ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    ext g
    simp [input, Pseudofunctor.presheafHom, pullHom, Pseudofunctor.mapComp']
    simp only [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp]
    change 1 * (G.map f.unop.left.op).hom g = (G.map f.unop.left.op).hom g
    exact one_mul _)

instance input_isPrestack (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0})
    [h : Fact (Presheaf.IsSheaf J (G ⋙ forget GrpCat))] : (input G).IsPrestack J where
  isSheaf {X} M N :=
    (Presheaf.isSheaf_of_iso_iff (homIso G M N)).mpr
      ((Over.forget X).op_comp_isSheaf (J.over X) J ⟨G ⋙ forget GrpCat, h.out⟩)

variable {G H : Cᵒᵖ ⥤ GrpCat.{0}} (ν : G ⟶ H)

def mapComponent (X : C) : (input G).obj (.mk (op X)) ⥤ (input H).obj (.mk (op X)) :=
  (ν.app (op X)).hom.toFunctor

def mapComparison {X Y : C} (q : Y ⟶ X) :
    ((input G).map q.op.toLoc).toFunctor ⋙ mapComponent ν Y ≅
      mapComponent ν X ⋙ ((input H).map q.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    change 1 * (ν.app (op Y)).hom ((G.map q.op).hom f) =
      (H.map q.op).hom ((ν.app (op X)).hom f) * 1
    rw [one_mul, mul_one]
    exact congrArg (fun k => k.hom f) (ν.naturality q.op))

/-- A map of group presheaves retains its actual maps as a strong transformation. -/
def map : input G ⟶ input H where
  app X := (mapComponent ν X.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (mapComparison ν f.as.unop)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext M
    simp [mapComparison, mapComponent, input]
  naturality_comp f g := by
    ext M
    simp [mapComparison, mapComponent, input]
    erw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm

theorem map_slice {X : C} (M N : (input G).obj (.mk (op X))) :
    sliceMap (map ν) M N ≫
        (homIso H ((mapComponent ν X).obj M) ((mapComponent ν X).obj N)).hom =
      (homIso G M N).hom ≫ Functor.whiskerLeft (Over.forget X).op
        (Functor.whiskerRight ν (forget GrpCat)) := by
  ext A f
  change 1 * (ν.app (op A.unop.left)).hom f * 1 = (ν.app (op A.unop.left)).hom f
  rw [one_mul, mul_one]

variable (J : GrothendieckTopology C)
variable [Presheaf.IsLocallyInjective J (Functor.whiskerRight ν (forget GrpCat))]
variable [Presheaf.IsLocallySurjective J (Functor.whiskerRight ν (forget GrpCat))]

instance map_slice_locallyInjective {X : C} (M N : (input G).obj (.mk (op X))) :
    Presheaf.IsLocallyInjective (J.over X) (sliceMap (map ν) M N) := by
  let : Presheaf.IsLocallyInjective (J.over X)
      (Functor.whiskerLeft (Over.forget X).op (Functor.whiskerRight ν (forget GrpCat))) :=
    Presheaf.isLocallyInjective_whisker (J.over X) J (Over.forget X) _
  rw [← Presheaf.isLocallyInjective_comp_iff (J.over X) _ (homIso H _ _).hom]
  erw [map_slice ν M N]
  infer_instance

instance map_slice_locallySurjective {X : C} (M N : (input G).obj (.mk (op X))) :
    Presheaf.IsLocallySurjective (J.over X) (sliceMap (map ν) M N) := by
  let : Presheaf.IsLocallySurjective (J.over X)
      (Functor.whiskerLeft (Over.forget X).op (Functor.whiskerRight ν (forget GrpCat))) :=
    Presheaf.isLocallySurjective_whisker (J.over X) J (Over.forget X) _
  rw [← Presheaf.isLocallySurjective_comp_iff (J.over X) _ (homIso H _ _).hom]
  erw [map_slice ν M N]
  infer_instance

variable [Fact (Presheaf.IsSheaf J (H ⋙ forget GrpCat))]

/-- All labels and their composition are recovered by the actual extended map. -/
def completionFullyFaithful (X : C) : (extensionComponent J (map ν) X).FullyFaithful where
  preimage {M N} := (extensionHomEquiv J (map ν) M.obj N.obj).symm
  map_preimage f := (extensionHomEquiv J (map ν) _ _).apply_symm_apply f
  preimage_map f := (extensionHomEquiv J (map ν) _ _).symm_apply_apply f

def completionEquivalence (X : C) :
    Fiber J (input G) X ≌ (input H).obj (.mk (op X)) := by
  letI := (completionFullyFaithful ν J X).full
  letI := (completionFullyFaithful ν J X).faithful
  letI : (extensionComponent J (map ν) X).EssSurj :=
    ⟨fun M => ⟨ofObj J (input G) (SingleObj.star (G.obj (op X))),
      ⟨eqToIso (Quiver.SingleObj.ext (α := H.obj (op X)))⟩⟩⟩
  letI : (extensionComponent J (map ν) X).IsEquivalence := {}
  exact (extensionComponent J (map ν) X).asEquivalence

@[simp]
theorem completionEquivalence_unit {X : C} {M N : (input G).obj (.mk (op X))}
    (f : M ⟶ N) :
    (completionEquivalence ν J X).functor.map (unitHom J (input G) f) = (ν.app (op X)).hom f :=
  extendArrow_unit J (map ν) f

end SquareKit.HomwisePrestackification.GroupPresheaf
