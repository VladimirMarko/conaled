import SquareKit.HomwisePrestackification.Restriction
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The native corrected pseudofunctor and its unit
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open Internal
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})

/-- Homwise sheafification assembled as a native pseudofunctor. -/
def prestackify : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Fiber J F X.unop))
    (fun f => (restriction J F f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (restrictionIdIso J F X.unop))
    (fun f g => Cat.Hom.isoMk (restrictionCompIso J F f.unop g.unop))
    (by
      intro W X Y Z f g h
      ext M
      have he := congrArg (fun k => k.toNatTrans.app M.obj)
        (F.map₂_associator f.toLoc g.toLoc h.toLoc).symm
      simp only [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        eqToHom_refl, Category.id_comp] at he
      have hu := (unitFunctor J F Z.unop).congr_map he
      rw [eqToHom_map] at hu
      simpa [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.eqToHom_app, restrictionCompIso,
        inputComp, Pseudofunctor.mapComp'_eq_mapComp, unitFunctor_map,
        ← unitHom_comp] using! hu)
    (by
      intro X Y f
      ext M
      have he := congrArg (fun k => k.toNatTrans.app M.obj)
        (F.map₂_left_unitor f.toLoc).symm
      simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
        eqToHom_refl, Category.comp_id] at he
      have hu := (unitFunctor J F Y.unop).congr_map he
      rw [eqToHom_map] at hu
      simpa [Cat.Hom₂.comp_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.eqToHom_app, restrictionCompIso, restrictionIdIso,
        inputComp, inputId, Pseudofunctor.mapComp'_eq_mapComp, unitFunctor_map,
        ← unitHom_comp] using! hu)
    (by
      intro X Y f
      ext M
      have he := congrArg (fun k => k.toNatTrans.app M.obj)
        (F.map₂_right_unitor f.toLoc).symm
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
        eqToHom_refl, Category.comp_id] at he
      have hu := (unitFunctor J F Y.unop).congr_map he
      rw [eqToHom_map] at hu
      simpa [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
        Cat.rightUnitor_hom_app, Cat.eqToHom_app, restrictionCompIso, restrictionIdIso,
        inputComp, inputId, Pseudofunctor.mapComp'_eq_mapComp, unitFunctor_map,
        ← unitHom_comp] using! hu)

def unitComparison {X Y : C} (q : Y ⟶ X) :
    (F.map q.op.toLoc).toFunctor ⋙ unitFunctor J F Y ≅
      unitFunctor J F X ⋙ restriction J F q :=
  NatIso.ofComponents (fun M => Iso.refl (ofObj J F ((F.map q.op.toLoc).toFunctor.obj M)))
    (by
      intro M N f
      change unitHom J F ((F.map q.op.toLoc).toFunctor.map f) ≫ 𝟙 _ =
        𝟙 _ ≫ (restriction J F q).map (unitHom J F f)
      rw [Category.comp_id, Category.id_comp, restriction_unit])

/-- The object-preserving strong unit, with its native coherence. -/
def unit : F ⟶ prestackify J F where
  app X := (unitFunctor J F X.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (unitComparison J F f.as.unop)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext M
    simp [unitComparison, prestackify, restrictionIdIso, inputId]
    exact Category.id_comp (unitHom J F ((F.mapId X).hom.toNatTrans.app M))
  naturality_comp f g := by
    ext M
    simp [unitComparison, prestackify, restrictionCompIso, inputComp,
      Pseudofunctor.mapComp'_eq_mapComp]
    change 𝟙 _ ≫ unitHom J F ((F.mapComp f g).hom.toNatTrans.app M) =
      unitHom J F ((F.mapComp f g).hom.toNatTrans.app M) ≫ 𝟙 _ ≫
        (restriction J F g.as.unop).map (𝟙 (ofObj J F ((F.map f).toFunctor.obj M)))
    erw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp]
    exact (Category.comp_id (unitHom J F ((F.mapComp f g).hom.toNatTrans.app M))).symm

@[simp]
theorem unit_app_obj (X : C) (M : F.obj (.mk (op X))) :
    ((unit J F).app (.mk (op X))).toFunctor.obj M = ofObj J F M := rfl

@[simp]
theorem unit_app_map {X : C} {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    ((unit J F).app (.mk (op X))).toFunctor.map f = unitHom J F f := rfl

theorem prestackify_mapComp'_hom_app {X Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (c : Z ⟶ X) (hc : p ≫ q = c) (M : F.obj (.mk (op X))) :
    ((prestackify J F).mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
      (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).hom.toNatTrans.app
        (ofObj J F M) =
      unitHom J F ((F.mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
        (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).hom.toNatTrans.app M) := by
  subst c
  simp [Pseudofunctor.mapComp'_eq_mapComp, prestackify, restrictionCompIso, inputComp]
  rfl

theorem prestackify_mapComp'_inv_app {X Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (c : Z ⟶ X) (hc : p ≫ q = c) (M : F.obj (.mk (op X))) :
    ((prestackify J F).mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
      (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).inv.toNatTrans.app
        (ofObj J F M) =
      unitHom J F ((F.mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
        (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).inv.toNatTrans.app M) := by
  subst c
  simp [Pseudofunctor.mapComp'_eq_mapComp, prestackify, restrictionCompIso, inputComp]
  rfl

instance [∀ X : C, IsGroupoid (F.obj (.mk (op X)))] (X : C) :
    IsGroupoid ((prestackify J F).obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid (Fiber J F X))

end SquareKit.HomwisePrestackification
