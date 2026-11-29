import SquareKit.HomwisePrestackification.Pseudofunctor
import SquareKit.StackDescentTransformation

/-!
# The actual native hom sheaves and unit

The comparison in this file concerns `prestackify.presheafHom`, after
assembly of the native restriction and coherence data.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open Pseudofunctor.LocallyDiscreteOpToCat
open Internal StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C]

section Transformation

variable {F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}}
variable (α : F ⟶ T) {X : C} (M N : F.obj (.mk (op X)))

/-- The slice hom map induced by a full native strong transformation. -/
def sliceMap : F.presheafHom M N ⟶
    T.presheafHom ((component α X).obj M) ((component α X).obj N) where
  app A := ↾fun h => mapHom α A.unop.hom A.unop.hom h
  naturality A B p := by
    ext h
    exact mapHom_pullHom α A.unop.hom A.unop.hom h p.unop.left
      B.unop.hom B.unop.hom (Over.w p.unop) (Over.w p.unop)

theorem sliceMap_terminal (f : M ⟶ N) :
    (sliceMap α M N).app (op (Over.mk (𝟙 X))) (F.presheafHomObjHomEquiv f) =
      T.presheafHomObjHomEquiv ((component α X).map f) := by
  dsimp [sliceMap, mapHom, comparison, component, Pseudofunctor.presheafHomObjHomEquiv,
    Iso.homCongr]
  simp only [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
  rw [α.naturality_id_inv_app, α.naturality_id_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, ← reassoc_of% Cat.Hom₂.comp_app,
    ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.id_comp]
  simp

end Transformation

variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})
variable {X : C} (M N : F.obj (.mk (op X)))

namespace Internal

def overTerminalIso (A : Over X) :
    (Over.map A.hom).obj (Over.mk (𝟙 A.left)) ≅ A :=
  Over.isoMk (Iso.refl _) (by simp)

end Internal

/-- The component comparison with the homs of the assembled pseudofunctor. -/
def homComparisonApp (A : Over X) :
    (homSheaf J F M N).obj.obj (op A) ≅
      ((prestackify J F).presheafHom (ofObj J F M) (ofObj J F N)).obj (op A) :=
  (homSheaf J F M N).obj.mapIso (overTerminalIso A).op ≪≫
    (restrictionIso J F M N A.hom).app (op (Over.mk (𝟙 A.left)))

theorem homComparisonApp_unit (A : Over X) (f : (F.presheafHom M N).obj (op A)) :
    (homComparisonApp J F M N A).hom (sectionUnit J F A f) = unitHom J F f := by
  change (restrictionIso J F M N A.hom).hom.app (op (Over.mk (𝟙 A.left)))
    ((homSheaf J F M N).obj.map (overTerminalIso A).hom.op
      ((toSheafify (J.over X) (F.presheafHom M N)).app (op A) f)) = _
  erw [← NatTrans.naturality_apply]
  change (restrictionIso J F M N A.hom).hom.app (op (Over.mk (𝟙 A.left)))
      (sectionUnit J F ((Over.map A.hom).obj (Over.mk (𝟙 A.left)))
        ((F.presheafHom M N).map (overTerminalIso A).hom.op f)) = _
  rw [restrictionIso_unit_app, rawRestriction_app]
  change sectionUnit J F (Over.mk (𝟙 A.left))
      ((inputComp F A.hom (𝟙 A.left)).inv.app M ≫
        pullHom f (𝟙 A.left) (𝟙 A.left ≫ A.hom) (𝟙 A.left ≫ A.hom) rfl rfl ≫
        (inputComp F A.hom (𝟙 A.left)).hom.app N) =
    sectionUnit J F (Over.mk (𝟙 A.left)) (F.presheafHomObjHomEquiv f)
  rw [inputComp_pullHom F M N A.hom (𝟙 A.left) A.hom (Category.id_comp _) f]
  apply congrArg (sectionUnit J F (Over.mk (𝟙 A.left)))
  simp [Pseudofunctor.presheafHomObjHomEquiv, Pseudofunctor.mapComp'_comp_id_inv_app,
    Pseudofunctor.mapComp'_comp_id_hom_app]

theorem sliceMap_unit_app (A : Over X) (f : (F.presheafHom M N).obj (op A)) :
    (sliceMap (unit J F) M N).app (op A) f = unitHom J F f := by
  change 𝟙 (ofObj J F ((F.map A.hom.op.toLoc).toFunctor.obj M)) ≫
      unitHom J F f ≫ 𝟙 (ofObj J F ((F.map A.hom.op.toLoc).toFunctor.obj N)) =
    unitHom J F f
  rw [Category.id_comp, Category.comp_id]

namespace Internal

def overCompArrow {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    Over.mk (p ≫ q) ⟶ Over.mk q :=
  Over.homMk p rfl

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem overComparison_comp {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    (Over.map q).map (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z)))) ≫
        (overTerminalIso (Over.mk q)).hom =
      (Over.mapComp p q).inv.app (Over.mk (𝟙 Z)) ≫
        (overTerminalIso (Over.mk (p ≫ q))).hom ≫ overCompArrow q p := by
  ext
  simp [toTerminal, overTerminalIso, overCompArrow]

end Internal

theorem homComparisonApp_restriction {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (f : (homSheaf J F M N).obj.obj (op (Over.mk q))) :
    (restriction J F p).map
        (X := ofObj J F ((F.map q.op.toLoc).toFunctor.obj M))
        (Y := ofObj J F ((F.map q.op.toLoc).toFunctor.obj N))
        ((homComparisonApp J F M N (Over.mk q)).hom f) =
      unitHom J F ((inputComp F q p).inv.app M) ≫
        (homComparisonApp J F M N (Over.mk (p ≫ q))).hom
          ((homSheaf J F M N).obj.map (overCompArrow q p).op f) ≫
        unitHom J F ((inputComp F q p).hom.app N) := by
  rw [unitHom_eq_sectionFunctor, unitHom_eq_sectionFunctor]
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N) p).hom.app (op (Over.mk (𝟙 Z)))
      ((homSheaf J F ((F.map q.op.toLoc).toFunctor.obj M)
        ((F.map q.op.toLoc).toFunctor.obj N)).obj.map
          (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z)))).op
            ((restrictionIso J F M N q).hom.app (op (Over.mk (𝟙 Y)))
              ((homSheaf J F M N).obj.map (overTerminalIso (Over.mk q)).hom.op f))) =
    (sheafHomMap J F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N)).app
      (op (Over.mk (𝟙 Z)))
      ((restrictionIso J F M N (p ≫ q)).hom.app (op (Over.mk (𝟙 Z)))
        ((homSheaf J F M N).obj.map (overTerminalIso (Over.mk (p ≫ q))).hom.op
          ((homSheaf J F M N).obj.map (overCompArrow q p).op f)))
  rw [← NatTrans.naturality_apply]
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N) p).hom.app (op (Over.mk (𝟙 Z)))
      ((restrictionIso J F M N q).hom.app
        (op ((Over.map p).obj (Over.mk (𝟙 Z))))
        ((homSheaf J F M N).obj.map
          ((Over.map q).map (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z))))).op
          ((homSheaf J F M N).obj.map (overTerminalIso (Over.mk q)).hom.op f))) = _
  have hl := (homSheaf J F M N).obj.map_comp_apply
    (overTerminalIso (Over.mk q)).hom.op
    ((Over.map q).map (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z))))).op f
  erw [← hl]
  rw [← op_comp, overComparison_comp]
  have h := congr($(restrictionIso_coherence J F M N q p).app (op (Over.mk (𝟙 Z)))
    ((homSheaf J F M N).obj.map
      ((overTerminalIso (Over.mk (p ≫ q))).hom ≫ overCompArrow q p).op f))
  simpa only [reindexComp, Functor.whiskerRight_app, NatTrans.op_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
    op_comp, Functor.map_comp_apply] using! h

theorem homComparisonApp_pullHom {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (f : (homSheaf J F M N).obj.obj (op (Over.mk q))) :
    pullHom (F := prestackify J F) (M₁ := ofObj J F M) (M₂ := ofObj J F N)
        ((homComparisonApp J F M N (Over.mk q)).hom f) p (p ≫ q) (p ≫ q) rfl rfl =
      (homComparisonApp J F M N (Over.mk (p ≫ q))).hom
        ((homSheaf J F M N).obj.map (overCompArrow q p).op f) := by
  unfold pullHom
  erw [prestackify_mapComp'_hom_app J F q p (p ≫ q) rfl M,
    prestackify_mapComp'_inv_app J F q p (p ≫ q) rfl N]
  change unitHom J F ((inputComp F q p).hom.app M) ≫
      (restriction J F p).map
        (X := ofObj J F ((F.map q.op.toLoc).toFunctor.obj M))
        (Y := ofObj J F ((F.map q.op.toLoc).toFunctor.obj N))
        ((homComparisonApp J F M N (Over.mk q)).hom f) ≫
      unitHom J F ((inputComp F q p).inv.app N) = _
  rw [homComparisonApp_restriction]
  simp [Category.assoc, ← unitHom_comp_assoc, ← unitHom_comp]
  erw [unitHom_id]
  apply Category.comp_id

/-- The actual native hom presheaf is the sheafified input hom. -/
def homComparison :
    (homSheaf J F M N).obj ≅
      (prestackify J F).presheafHom (ofObj J F M) (ofObj J F N) :=
  NatIso.ofComponents (fun A => homComparisonApp J F M N A.unop) (by
    rintro ⟨A⟩ ⟨B⟩ a
    obtain ⟨Y, q, rfl⟩ := Over.mk_surjective A
    obtain ⟨Z, c, rfl⟩ := Over.mk_surjective B
    obtain ⟨p, hp, ha⟩ := Over.homMk_surjective a.unop
    change Z ⟶ Y at p
    change p ≫ q = c at hp
    subst c
    have ha' : a = (overCompArrow q p).op := by
      apply Quiver.Hom.unop_inj
      exact ha
    subst a
    ext f
    exact (homComparisonApp_pullHom J F M N q p f).symm)

theorem homComparison_unit :
    toSheafify (J.over X) (F.presheafHom M N) ≫ (homComparison J F M N).hom =
      sliceMap (unit J F) M N := by
  ext A f
  exact (homComparisonApp_unit J F M N A.unop f).trans
    (sliceMap_unit_app J F M N A.unop f).symm

instance : (prestackify J F).IsPrestack J where
  isSheaf {_X} M N :=
    (Presheaf.isSheaf_of_iso_iff (homComparison J F M.obj N.obj)).mp
      (homSheaf J F M.obj N.obj).property

instance : Presheaf.IsLocallyInjective (J.over X) (sliceMap (unit J F) M N) := by
  rw [← homComparison_unit]
  infer_instance

instance : Presheaf.IsLocallySurjective (J.over X) (sliceMap (unit J F) M N) := by
  rw [← homComparison_unit]
  infer_instance

end SquareKit.HomwisePrestackification
