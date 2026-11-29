import SquareKit.HomwisePrestackification.HomComparison

/-!
# Extension of arrows into a prestack

Uniqueness is used on maps of slice presheaves before terminal evaluation.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory MonoidalCategory
open Pseudofunctor.LocallyDiscreteOpToCat
open Internal StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable {F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}}
variable (α : F ⟶ T) [T.IsPrestack J]
variable {X : C} (M N P : F.obj (.mk (op X)))

/-- The unique extension of the native slice hom map into a prestack. -/
def liftHom : (homSheaf J F M N).obj ⟶
    T.presheafHom ((component α X).obj M) ((component α X).obj N) :=
  sheafifyLift (J.over X) (sliceMap α M N) (Pseudofunctor.IsPrestack.isSheaf J _ _)

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
@[reassoc]
theorem liftHom_unit :
    toSheafify (J.over X) (F.presheafHom M N) ≫ liftHom J α M N = sliceMap α M N :=
  toSheafify_sheafifyLift _ _ _

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem liftHom_unit_app (A : Over X) (f : (F.presheafHom M N).obj (op A)) :
    (liftHom J α M N).app (op A) (sectionUnit J F A f) = (sliceMap α M N).app (op A) f :=
  congr($(liftHom_unit J α M N).app (op A) f)

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem liftHom_id :
    sheafId J F M ≫ liftHom J α M M = rawId T ((component α X).obj M) := by
  rw [sheafId_unit, Category.assoc, liftHom_unit]
  ext A x
  exact mapHom_id α A.unop.hom M

theorem liftHom_comp :
    sheafComp J F M N P ≫ liftHom J α M P =
      (liftHom J α M N ⊗ₘ liftHom J α N P) ≫
        rawComp T ((component α X).obj M) ((component α X).obj N)
          ((component α X).obj P) := by
  apply local_hom_ext (J.over X)
    (toSheafify (J.over X) (F.presheafHom M N) ⊗ₘ
      toSheafify (J.over X) (F.presheafHom N P))
    (Pseudofunctor.IsPrestack.isSheaf J _ _)
  ext A ⟨f, g⟩
  change (liftHom J α M P).app A (sectionUnit J F A.unop f ≫ sectionUnit J F A.unop g) =
    (liftHom J α M N).app A (sectionUnit J F A.unop f) ≫
      (liftHom J α N P).app A (sectionUnit J F A.unop g)
  rw [← sectionUnit_comp, liftHom_unit_app, liftHom_unit_app, liftHom_unit_app]
  exact (mapHom_comp α A.unop.hom A.unop.hom A.unop.hom f g).symm

/-- Arrow extension includes the target's identity constraint. -/
def extendArrow {M N : F.obj (.mk (op X))} (f : ofObj J F M ⟶ ofObj J F N) :
    (component α X).obj M ⟶ (component α X).obj N :=
  T.presheafHomObjHomEquiv.symm ((liftHom J α M N).app (op (Over.mk (𝟙 X))) f)

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
@[simp]
theorem extendArrow_unit {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    extendArrow J α (unitHom J F f) = (component α X).map f := by
  apply T.presheafHomObjHomEquiv.injective
  change T.presheafHomObjHomEquiv (T.presheafHomObjHomEquiv.symm _) = _
  rw [Equiv.apply_symm_apply]
  exact (liftHom_unit_app J α M N (Over.mk (𝟙 X)) (F.presheafHomObjHomEquiv f)).trans
    (sliceMap_terminal α M N f)

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
@[simp]
theorem extendArrow_id (M : F.obj (.mk (op X))) :
    extendArrow J α (𝟙 (ofObj J F M)) = 𝟙 ((component α X).obj M) := by
  rw [← unitHom_id, extendArrow_unit, CategoryTheory.Functor.map_id]

@[simp]
theorem extendArrow_comp {M N P : F.obj (.mk (op X))}
    (f : ofObj J F M ⟶ ofObj J F N) (g : ofObj J F N ⟶ ofObj J F P) :
    extendArrow J α (f ≫ g) = extendArrow J α f ≫ extendArrow J α g := by
  apply T.presheafHomObjHomEquiv.injective
  change T.presheafHomObjHomEquiv (T.presheafHomObjHomEquiv.symm _) =
    T.presheafHomObjHomEquiv
      (T.presheafHomObjHomEquiv.symm _ ≫ T.presheafHomObjHomEquiv.symm _)
  have he : T.presheafHomObjHomEquiv (extendArrow J α f ≫ extendArrow J α g) =
      T.presheafHomObjHomEquiv (extendArrow J α f) ≫
        T.presheafHomObjHomEquiv (extendArrow J α g) :=
    Iso.homCongr_comp _ _ _ _ _
  erw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact congr($(liftHom_comp J α M N P).app (op (Over.mk (𝟙 X))) (f, g))

/-- The extended component functor retains the original object map. -/
def extensionComponent (X : C) : Fiber J F X ⥤ T.obj (.mk (op X)) where
  obj M := (component α X).obj M.obj
  map f := extendArrow J α f
  map_id M := extendArrow_id J α M.obj
  map_comp f g := extendArrow_comp J α f g

namespace Internal

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] [T.IsPrestack J] in
theorem sliceMap_restriction {Y : C} (q : Y ⟶ X) :
    Functor.whiskerLeft (Over.map q).op (sliceMap α M N) ≫
        (T.overMapCompPresheafHomIso ((component α X).obj M)
          ((component α X).obj N) q).hom ≫
        rawHomMap T ((comparison α q).hom.app M) ((comparison α q).inv.app N) =
      (F.overMapCompPresheafHomIso M N q).hom ≫
        sliceMap α ((F.map q.op.toLoc).toFunctor.obj M)
          ((F.map q.op.toLoc).toFunctor.obj N) := by
  ext A f
  change (rawHomMap T ((comparison α q).hom.app M) ((comparison α q).inv.app N)).app A
      ((T.overMapCompPresheafHomIso ((component α X).obj M)
        ((component α X).obj N) q).hom.app A
          ((sliceMap α M N).app (op ((Over.map q).obj A.unop)) f)) =
    (sliceMap α ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N)).app A
        ((F.overMapCompPresheafHomIso M N q).hom.app A f)
  rw [rawHomMap_app, rawRestriction_app, rawRestriction_app]
  change (T.map A.unop.hom.op.toLoc).toFunctor.map ((comparison α q).hom.app M) ≫
      ((inputComp T q A.unop.hom).inv.app ((component α X).obj M) ≫
        mapHom α (A.unop.hom ≫ q) (A.unop.hom ≫ q) f ≫
          (inputComp T q A.unop.hom).hom.app ((component α X).obj N)) ≫
      (T.map A.unop.hom.op.toLoc).toFunctor.map ((comparison α q).inv.app N) =
    mapHom α A.unop.hom A.unop.hom
      ((inputComp F q A.unop.hom).inv.app M ≫ f ≫
        (inputComp F q A.unop.hom).hom.app N)
  simp only [mapHom, comparison, component, inputComp, op_comp,
    Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp,
    Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
  rw [α.naturality_comp_inv_app, α.naturality_comp_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, ← reassoc_of% Cat.Hom₂.comp_app,
    ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Iso.hom_inv_id, Cat.Hom₂.id_app,
    Category.id_comp]
  simp [← Functor.map_comp, ← Cat.Hom₂.comp_app]

end Internal

theorem liftHom_restriction {Y : C} (q : Y ⟶ X) :
    Functor.whiskerLeft (Over.map q).op (liftHom J α M N) ≫
        (T.overMapCompPresheafHomIso ((component α X).obj M)
          ((component α X).obj N) q).hom ≫
        rawHomMap T ((comparison α q).hom.app M) ((comparison α q).inv.app N) =
      (restrictionIso J F M N q).hom ≫
        liftHom J α ((F.map q.op.toLoc).toFunctor.obj M)
          ((F.map q.op.toLoc).toFunctor.obj N) := by
  apply local_hom_ext (J.over Y)
    (Functor.whiskerLeft (Over.map q).op (toSheafify (J.over X) (F.presheafHom M N)))
    (Pseudofunctor.IsPrestack.isSheaf J _ _)
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, liftHom_unit]
  erw [restrictionIso_unit_assoc, liftHom_unit]
  exact sliceMap_restriction α M N q

namespace Internal

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] [T.IsPrestack J] in
theorem homEquiv_restrict (A : Over X) {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (F.presheafHom M N).map (toTerminal A).op (F.presheafHomObjHomEquiv f) =
      (F.map A.hom.op.toLoc).toFunctor.map f := by
  rw [homEquiv_eq_mapId]
  exact (congr($((rawSection F f).naturality (toTerminal A).op) PUnit.unit)).symm

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] [T.IsPrestack J] in
theorem rawRestriction_section {Y : C} (q : Y ⟶ X) (A : Over Y)
    {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (F.overMapCompPresheafHomIso M N q).hom.app (op A)
        ((F.map ((Over.map q).obj A).hom.op.toLoc).toFunctor.map f) =
      (F.map A.hom.op.toLoc).toFunctor.map ((F.map q.op.toLoc).toFunctor.map f) := by
  simp [Pseudofunctor.overMapCompPresheafHomIso]

end Internal

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem liftHom_global {M N : F.obj (.mk (op X))}
    (f : ofObj J F M ⟶ ofObj J F N) (A : Over X) :
    (liftHom J α M N).app (op A)
        ((homSheaf J F M N).obj.map (toTerminal A).op f) =
      (T.map A.hom.op.toLoc).toFunctor.map (extendArrow J α f) := by
  erw [NatTrans.naturality_apply]
  have he : (liftHom J α M N).app (op (Over.mk (𝟙 X))) f =
      T.presheafHomObjHomEquiv (extendArrow J α f) :=
    (T.presheafHomObjHomEquiv.apply_symm_apply _).symm
  rw [he, homEquiv_restrict]

theorem extendArrow_restriction {Y : C} (q : Y ⟶ X)
    {M N : F.obj (.mk (op X))} (f : ofObj J F M ⟶ ofObj J F N) :
    extendArrow J α ((restriction J F q).map f) =
      (comparison α q).hom.app M ≫ (T.map q.op.toLoc).toFunctor.map (extendArrow J α f) ≫
        (comparison α q).inv.app N := by
  apply T.presheafHomObjHomEquiv.injective
  change T.presheafHomObjHomEquiv (T.presheafHomObjHomEquiv.symm
    ((liftHom J α ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N)).app (op (Over.mk (𝟙 Y)))
        ((restriction J F q).map f))) = _
  rw [Equiv.apply_symm_apply]
  have h := congr($(liftHom_restriction J α M N q).app (op (Over.mk (𝟙 Y)))
    ((homSheaf J F M N).obj.map (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y)))).op f))
  change (rawHomMap T ((comparison α q).hom.app M) ((comparison α q).inv.app N)).app
      (op (Over.mk (𝟙 Y)))
      ((T.overMapCompPresheafHomIso ((component α X).obj M) ((component α X).obj N) q).hom.app
        (op (Over.mk (𝟙 Y)))
        ((liftHom J α M N).app (op ((Over.map q).obj (Over.mk (𝟙 Y))))
          ((homSheaf J F M N).obj.map
            (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y)))).op f))) = _ at h
  rw [liftHom_global, rawRestriction_section, rawHomMap_app] at h
  simpa only [homEquiv_eq_mapId, Functor.map_comp] using! h.symm

/-- The original restriction comparison is natural on every corrected arrow. -/
def extensionComparison {Y : C} (q : Y ⟶ X) :
    restriction J F q ⋙ extensionComponent J α Y ≅
      extensionComponent J α X ⋙ (T.map q.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun M => (comparison α q).app M.obj) (by
    intro M N f
    change extendArrow J α ((restriction J F q).map f) ≫ (comparison α q).hom.app N.obj =
      (comparison α q).hom.app M.obj ≫ (T.map q.op.toLoc).toFunctor.map (extendArrow J α f)
    rw [extendArrow_restriction]
    simp)

instance liftHom_isIso
    [Presheaf.IsLocallyInjective (J.over X) (sliceMap α M N)]
    [Presheaf.IsLocallySurjective (J.over X) (sliceMap α M N)] :
    IsIso (liftHom J α M N) := by
  have hi : Presheaf.IsLocallyInjective (J.over X) (liftHom J α M N) :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
      (J.over X) _ (liftHom_unit J α M N)
  have hs : Presheaf.IsLocallySurjective (J.over X) (liftHom J α M N) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac (J.over X) (liftHom_unit J α M N)
  let φ : homSheaf J F M N ⟶ T.sheafHom J ((component α X).obj M) ((component α X).obj N) :=
    ⟨liftHom J α M N⟩
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hi, hs⟩
  exact (sheafToPresheaf (J.over X) (Type r)).map_isIso φ

/-- A locally bijective comparison into a prestack recovers all corrected arrows. -/
def extensionHomEquiv
    [Presheaf.IsLocallyInjective (J.over X) (sliceMap α M N)]
    [Presheaf.IsLocallySurjective (J.over X) (sliceMap α M N)] :
    (ofObj J F M ⟶ ofObj J F N) ≃ ((component α X).obj M ⟶ (component α X).obj N) :=
  (((asIso (liftHom J α M N)).app (op (Over.mk (𝟙 X)))).toEquiv).trans
    T.presheafHomObjHomEquiv.symm

@[simp]
theorem extensionHomEquiv_apply
    [Presheaf.IsLocallyInjective (J.over X) (sliceMap α M N)]
    [Presheaf.IsLocallySurjective (J.over X) (sliceMap α M N)]
    (f : ofObj J F M ⟶ ofObj J F N) :
    extensionHomEquiv J α M N f = extendArrow J α f := rfl

end SquareKit.HomwisePrestackification
