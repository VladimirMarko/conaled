import SquareKit.HomwisePrestackification.Homs
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Restriction of corrected homs

The slice comparison is characterized by its equation with the original
sheafification unit. Its functor laws use local representatives on the
whole slice, including arrows that are not global unit images.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory MonoidalCategory
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})
variable {X : C} (M N P : F.obj (.mk (op X)))

open Internal

def restrictionIso {Y : C} (q : Y ⟶ X) :
    (Over.map q).op ⋙ (homSheaf J F M N).obj ≅
      (homSheaf J F ((F.map q.op.toLoc).toFunctor.obj M)
        ((F.map q.op.toLoc).toFunctor.obj N)).obj :=
  (comparisonIso (J.over Y) (J.over X) (Over.map q) (F.presheafHom M N)).symm ≪≫
    (sheafification (J.over Y) (Type r)).mapIso (F.overMapCompPresheafHomIso M N q)

@[reassoc]
theorem restrictionIso_unit {Y : C} (q : Y ⟶ X) :
    Functor.whiskerLeft (Over.map q).op (toSheafify (J.over X) (F.presheafHom M N)) ≫
        (restrictionIso J F M N q).hom =
      (F.overMapCompPresheafHomIso M N q).hom ≫
        toSheafify (J.over Y)
          (F.presheafHom ((F.map q.op.toLoc).toFunctor.obj M)
            ((F.map q.op.toLoc).toFunctor.obj N)) := by
  change Functor.whiskerLeft (Over.map q).op
      (toSheafify (J.over X) (F.presheafHom M N)) ≫
    ((comparisonIso (J.over Y) (J.over X) (Over.map q) (F.presheafHom M N)).inv ≫
      sheafifyMap (J.over Y) (F.overMapCompPresheafHomIso M N q).hom) = _
  rw [← Category.assoc, comparisonIso_inv_unit, ← toSheafify_naturality]

namespace Internal

instance reindexedUnit_locallySurjective {Y : C} (q : Y ⟶ X)
    (H : (Over X)ᵒᵖ ⥤ Type r) :
    Presheaf.IsLocallySurjective (J.over Y)
      (Functor.whiskerLeft (Over.map q).op (toSheafify (J.over X) H)) :=
  Presheaf.isLocallySurjective_whisker (J.over Y) (J.over X) (Over.map q)
    (toSheafify (J.over X) H)

@[simp]
theorem restrictionIso_unit_app {Y : C} (q : Y ⟶ X) (A : Over Y)
    (f : (F.presheafHom M N).obj (op ((Over.map q).obj A))) :
    (restrictionIso J F M N q).hom.app (op A)
        (sectionUnit J F ((Over.map q).obj A) f) =
      sectionUnit J F A ((F.overMapCompPresheafHomIso M N q).hom.app (op A) f) :=
  congr($(restrictionIso_unit J F M N q).app (op A) f)

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem rawRestriction_id {Y : C} (q : Y ⟶ X) (A : Over Y) :
    (F.overMapCompPresheafHomIso M M q).hom.app (op A) (𝟙 _) = 𝟙 _ := by
  simp [Pseudofunctor.overMapCompPresheafHomIso, ← Cat.Hom₂.comp_app]

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem rawRestriction_comp {Y : C} (q : Y ⟶ X) (A : Over Y)
    (f : (F.presheafHom M N).obj (op ((Over.map q).obj A)))
    (g : (F.presheafHom N P).obj (op ((Over.map q).obj A))) :
    (F.overMapCompPresheafHomIso M P q).hom.app (op A) (f ≫ g) =
      (F.overMapCompPresheafHomIso M N q).hom.app (op A) f ≫
        (F.overMapCompPresheafHomIso N P q).hom.app (op A) g := by
  simp [Pseudofunctor.overMapCompPresheafHomIso, Category.assoc,
    ← reassoc_of% Cat.Hom₂.comp_app]

theorem restrictionIso_comp {Y : C} (q : Y ⟶ X) :
    Functor.whiskerLeft (Over.map q).op (sheafComp J F M N P) ≫
        (restrictionIso J F M P q).hom =
      ((restrictionIso J F M N q).hom ⊗ₘ (restrictionIso J F N P q).hom) ≫
        sheafComp J F ((F.map q.op.toLoc).toFunctor.obj M)
          ((F.map q.op.toLoc).toFunctor.obj N) ((F.map q.op.toLoc).toFunctor.obj P) := by
  apply local_hom_ext (J.over Y)
    (Functor.whiskerLeft (Over.map q).op (toSheafify (J.over X) (F.presheafHom M N)) ⊗ₘ
      Functor.whiskerLeft (Over.map q).op (toSheafify (J.over X) (F.presheafHom N P)))
    (homSheaf J F _ _).property
  ext A ⟨f, g⟩
  change (restrictionIso J F M P q).hom.app A
      (sectionUnit J F ((Over.map q).obj A.unop) f ≫
        sectionUnit J F ((Over.map q).obj A.unop) g) =
    (sheafComp J F ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N) ((F.map q.op.toLoc).toFunctor.obj P)).app A
      ((restrictionIso J F M N q).hom.app A
          (sectionUnit J F ((Over.map q).obj A.unop) f),
        (restrictionIso J F N P q).hom.app A
          (sectionUnit J F ((Over.map q).obj A.unop) g))
  rw [← sectionUnit_comp, restrictionIso_unit_app, restrictionIso_unit_app,
    restrictionIso_unit_app]
  exact (congrArg (sectionUnit J F A.unop)
    (rawRestriction_comp F M N P q A.unop f g)).trans
      (sectionUnit_comp J F A.unop _ _)

def restrictionAt {Y : C} (q : Y ⟶ X) (A : Over Y) :
    Section J F ((Over.map q).obj A) ⥤ Section J F A where
  obj M := ⟨(F.map q.op.toLoc).toFunctor.obj M.obj⟩
  map {M N} f := (restrictionIso J F M.obj N.obj q).hom.app (op A) f
  map_id M := by
    rcases M with ⟨M⟩
    change (restrictionIso J F M M q).hom.app (op A)
      (𝟙 (sectionObj J F ((Over.map q).obj A) M)) =
      𝟙 (sectionObj J F A ((F.map q.op.toLoc).toFunctor.obj M))
    rw [← sectionUnit_id, restrictionIso_unit_app]
    exact (congrArg (sectionUnit J F A) (rawRestriction_id F M q A)).trans
      (sectionUnit_id J F A _)
  map_comp {M N P} f g :=
    congr($(restrictionIso_comp J F M.obj N.obj P.obj q).app (op A) (f, g))

@[simp]
theorem restrictionAt_sectionFunctor {Y : C} (q : Y ⟶ X) (A : Over Y)
    {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (restrictionAt J F q A).map ((sectionFunctor J F ((Over.map q).obj A)).map f) =
      (sectionFunctor J F A).map ((F.map q.op.toLoc).toFunctor.map f) := by
  change (restrictionIso J F M N q).hom.app (op A)
      (sectionUnit J F ((Over.map q).obj A) _) = sectionUnit J F A _
  rw [restrictionIso_unit_app]
  congr 1
  simp [Pseudofunctor.overMapCompPresheafHomIso]

def toTerminal (A : Over X) : A ⟶ Over.mk (𝟙 X) :=
  Over.homMk A.hom (by simp)

def reindexComp {Y Z : C} (p : Z ⟶ Y) (q : Y ⟶ X) (H : (Over X)ᵒᵖ ⥤ Type r) :
    (Over.map (p ≫ q)).op ⋙ H ⟶ (Over.map p).op ⋙ (Over.map q).op ⋙ H :=
  Functor.whiskerRight (NatTrans.op (Over.mapComp p q).inv) H

def reindexId (H : (Over X)ᵒᵖ ⥤ Type r) :
    H ⟶ (Over.map (𝟙 X)).op ⋙ H :=
  Functor.whiskerRight (NatTrans.op (Over.mapId X).hom) H

def inputComp {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    (F.map (p ≫ q).op.toLoc).toFunctor ≅
      (F.map q.op.toLoc).toFunctor ⋙ (F.map p.op.toLoc).toFunctor :=
  Cat.Hom.toNatIso (F.mapComp' q.op.toLoc p.op.toLoc (p ≫ q).op.toLoc)

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem rawRestriction_app {Y : C} (q : Y ⟶ X) (A : Over Y)
    (f : (F.presheafHom M N).obj (op ((Over.map q).obj A))) :
    (F.overMapCompPresheafHomIso M N q).hom.app (op A) f =
      (inputComp F q A.hom).inv.app M ≫ f ≫ (inputComp F q A.hom).hom.app N :=
  Category.assoc _ _ _

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem inputComp_pullHom {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (c : Z ⟶ X) (hc : p ≫ q = c)
    (f : (F.map c.op.toLoc).toFunctor.obj M ⟶ (F.map c.op.toLoc).toFunctor.obj N) :
    (inputComp F q p).inv.app M ≫
        pullHom f (𝟙 Z) (p ≫ q) (p ≫ q) (by simpa using hc.symm) (by simpa using hc.symm) ≫
        (inputComp F q p).hom.app N =
      (F.mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
        (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).inv.toNatTrans.app M ≫
        f ≫
      (F.mapComp' q.op.toLoc p.op.toLoc c.op.toLoc
        (by simpa [← Quiver.Hom.comp_toLoc, ← op_comp] using congrArg (fun h => h.op.toLoc) hc)).hom.toNatTrans.app N := by
  subst c
  rw [pullHom_id]
  rfl

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
set_option backward.defeqAttrib.useBackward true in
theorem rawRestriction_coherence {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    reindexComp p q (F.presheafHom M N) ≫
        Functor.whiskerLeft (Over.map p).op (F.overMapCompPresheafHomIso M N q).hom ≫
        (F.overMapCompPresheafHomIso ((F.map q.op.toLoc).toFunctor.obj M)
          ((F.map q.op.toLoc).toFunctor.obj N) p).hom =
      (F.overMapCompPresheafHomIso M N (p ≫ q)).hom ≫
        rawHomMap F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N) := by
  ext A f
  change (F.overMapCompPresheafHomIso ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N) p).hom.app A
      ((F.overMapCompPresheafHomIso M N q).hom.app ((Over.map p).op.obj A)
        ((reindexComp p q (F.presheafHom M N)).app A f)) =
    (rawHomMap F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N)).app A
      ((F.overMapCompPresheafHomIso M N (p ≫ q)).hom.app A f)
  rw [rawRestriction_app, rawRestriction_app, rawHomMap_app, rawRestriction_app]
  dsimp [reindexComp]
  rw [inputComp_pullHom F M N q (A.unop.hom ≫ p) (A.unop.hom ≫ p ≫ q)
    (Category.assoc _ _ _) f]
  dsimp only [inputComp, Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
  simp only [Category.assoc]
  rw [F.whiskerLeft_mapComp'_inv_comp_mapComp'₀₁₃_inv_app_assoc
    q.op.toLoc p.op.toLoc A.unop.hom.op.toLoc (p ≫ q).op.toLoc
    (A.unop.hom ≫ p).op.toLoc (A.unop.hom ≫ p ≫ q).op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc])]
  rw [F.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app
    q.op.toLoc p.op.toLoc A.unop.hom.op.toLoc (p ≫ q).op.toLoc
    (A.unop.hom ≫ p).op.toLoc (A.unop.hom ≫ p ≫ q).op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc])]

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem reindexComp_unit {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) (A : Over Z)
    (f : (F.presheafHom M N).obj (op ((Over.map (p ≫ q)).obj A))) :
    (reindexComp p q (homSheaf J F M N).obj).app (op A)
        (sectionUnit J F ((Over.map (p ≫ q)).obj A) f) =
      sectionUnit J F ((Over.map q).obj ((Over.map p).obj A))
        ((reindexComp p q (F.presheafHom M N)).app (op A) f) :=
  (congr($((toSheafify (J.over X) (F.presheafHom M N)).naturality
    ((Over.mapComp p q).inv.app A).op) f)).symm

theorem restrictionIso_coherence {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    reindexComp p q (homSheaf J F M N).obj ≫
        Functor.whiskerLeft (Over.map p).op (restrictionIso J F M N q).hom ≫
        (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M)
          ((F.map q.op.toLoc).toFunctor.obj N) p).hom =
      (restrictionIso J F M N (p ≫ q)).hom ≫
        sheafHomMap J F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N) := by
  apply local_hom_ext (J.over Z)
    (Functor.whiskerLeft (Over.map (p ≫ q)).op
      (toSheafify (J.over X) (F.presheafHom M N))) (homSheaf J F _ _).property
  ext A f
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N) p).hom.app A
      ((restrictionIso J F M N q).hom.app ((Over.map p).op.obj A)
        ((reindexComp p q (homSheaf J F M N).obj).app A
          (sectionUnit J F ((Over.map (p ≫ q)).obj A.unop) f))) =
    (sheafHomMap J F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N)).app A
      ((restrictionIso J F M N (p ≫ q)).hom.app A
        (sectionUnit J F ((Over.map (p ≫ q)).obj A.unop) f))
  erw [reindexComp_unit, restrictionIso_unit_app, restrictionIso_unit_app,
    restrictionIso_unit_app, sheafHomMap_unit]
  apply congrArg (sectionUnit J F A.unop)
  exact (congr($(rawRestriction_coherence F M N q p).app A f)).trans
    (rawHomMap_app F ((inputComp F q p).inv.app M) ((inputComp F q p).hom.app N) A.unop
      ((F.overMapCompPresheafHomIso M N (p ≫ q)).hom.app A f))

def inputId (X : C) :
    (F.map (𝟙 X).op.toLoc).toFunctor ≅ 𝟭 (F.obj (.mk (op X))) :=
  Cat.Hom.toNatIso (F.mapId (.mk (op X)))

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem rawRestriction_identity :
    reindexId (F.presheafHom M N) ≫ (F.overMapCompPresheafHomIso M N (𝟙 X)).hom =
      rawHomMap F ((inputId F X).hom.app M) ((inputId F X).inv.app N) := by
  ext A f
  change (F.overMapCompPresheafHomIso M N (𝟙 X)).hom.app A
      ((reindexId (F.presheafHom M N)).app A f) =
    (rawHomMap F ((inputId F X).hom.app M) ((inputId F X).inv.app N)).app A f
  rw [rawRestriction_app, rawHomMap_app]
  dsimp [reindexId, Over.mapId]
  erw [inputComp_pullHom F M N (𝟙 X) A.unop.hom A.unop.hom (Category.comp_id _) f]
  simp [inputId, Pseudofunctor.mapComp'_id_comp_hom_app,
    Pseudofunctor.mapComp'_id_comp_inv_app]

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem reindexId_unit (A : Over X) (f : (F.presheafHom M N).obj (op A)) :
    (reindexId (homSheaf J F M N).obj).app (op A) (sectionUnit J F A f) =
      sectionUnit J F ((Over.map (𝟙 X)).obj A)
        ((reindexId (F.presheafHom M N)).app (op A) f) :=
  (congr($((toSheafify (J.over X) (F.presheafHom M N)).naturality
    ((Over.mapId X).hom.app A).op) f)).symm

theorem restrictionIso_identity :
    reindexId (homSheaf J F M N).obj ≫ (restrictionIso J F M N (𝟙 X)).hom =
      sheafHomMap J F ((inputId F X).hom.app M) ((inputId F X).inv.app N) := by
  apply local_hom_ext (J.over X) (toSheafify (J.over X) (F.presheafHom M N))
    (homSheaf J F _ _).property
  ext A f
  change (restrictionIso J F M N (𝟙 X)).hom.app A
      ((reindexId (homSheaf J F M N).obj).app A (sectionUnit J F A.unop f)) =
    (sheafHomMap J F ((inputId F X).hom.app M) ((inputId F X).inv.app N)).app A
      (sectionUnit J F A.unop f)
  rw [reindexId_unit, restrictionIso_unit_app, sheafHomMap_unit]
  apply congrArg (sectionUnit J F A.unop)
  exact (congr($(rawRestriction_identity F M N).app A f)).trans
    (rawHomMap_app F ((inputId F X).hom.app M) ((inputId F X).inv.app N) A.unop f)

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
@[simp]
theorem comp_toTerminal {A B : Over X} (a : A ⟶ B) :
    a ≫ toTerminal B = toTerminal A := by
  ext
  exact Over.w a

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem hom_restrict_trans (H : (Over X)ᵒᵖ ⥤ Type r) {A B : Over X} (a : A ⟶ B)
    (f : H.obj (op (Over.mk (𝟙 X)))) :
    H.map a.op (H.map (toTerminal B).op f) = H.map (toTerminal A).op f := by
  rw [← Functor.map_comp_apply, ← op_comp, comp_toTerminal]

omit [∀ X : C, HasSheafify (J.over X) (Type r)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
theorem reindexComp_restrict {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    (H : (Over X)ᵒᵖ ⥤ Type r) (A : Over Z) (f : H.obj (op (Over.mk (𝟙 X)))) :
    (reindexComp p q H).app (op A) (H.map (toTerminal ((Over.map (p ≫ q)).obj A)).op f) =
      H.map (toTerminal ((Over.map q).obj ((Over.map p).obj A))).op f :=
  hom_restrict_trans H ((Over.mapComp p q).inv.app A) f

end Internal

/-- The corrected restriction keeps the input action on objects. -/
def restriction {Y : C} (q : Y ⟶ X) : Fiber J F X ⥤ Fiber J F Y :=
  sectionMap J F (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y)))) ⋙
    restrictionAt J F q (Over.mk (𝟙 Y))

@[simp]
theorem restriction_obj {Y : C} (q : Y ⟶ X) (M : F.obj (.mk (op X))) :
    (restriction J F q).obj (ofObj J F M) =
      ofObj J F ((F.map q.op.toLoc).toFunctor.obj M) := rfl

@[simp]
theorem restriction_unit {Y : C} (q : Y ⟶ X)
    {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (restriction J F q).map (unitHom J F f) =
      unitHom J F ((F.map q.op.toLoc).toFunctor.map f) := by
  rw [unitHom_eq_sectionFunctor, unitHom_eq_sectionFunctor]
  change (restrictionAt J F q (Over.mk (𝟙 Y))).map
    ((sectionMap J F (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y))))).map _) = _
  rw [sectionMap_sectionFunctor, restrictionAt_sectionFunctor]

theorem restriction_id_map {M N : Fiber J F X} (f : M ⟶ N) :
    (restriction J F (𝟙 X)).map f =
      unitHom J F ((inputId F X).hom.app M.obj) ≫ f ≫
        unitHom J F ((inputId F X).inv.app N.obj) := by
  rw [unitHom_eq_sectionFunctor, unitHom_eq_sectionFunctor]
  change (restrictionIso J F M.obj N.obj (𝟙 X)).hom.app (op (Over.mk (𝟙 X)))
      ((homSheaf J F M.obj N.obj).obj.map
        (toTerminal ((Over.map (𝟙 X)).obj (Over.mk (𝟙 X)))).op f) =
    (sheafHomMap J F ((inputId F X).hom.app M.obj) ((inputId F X).inv.app N.obj)).app
      (op (Over.mk (𝟙 X))) f
  have he : (Over.mapId X).hom.app (Over.mk (𝟙 X)) =
      toTerminal ((Over.map (𝟙 X)).obj (Over.mk (𝟙 X))) := by
    ext
    simp [toTerminal, Over.mapId]
  rw [← he]
  exact congr($(restrictionIso_identity J F M.obj N.obj).app (op (Over.mk (𝟙 X))) f)

theorem restriction_comp_map {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y)
    {M N : Fiber J F X} (f : M ⟶ N) :
    (restriction J F p).map ((restriction J F q).map f) =
      unitHom J F ((inputComp F q p).inv.app M.obj) ≫
        (restriction J F (p ≫ q)).map f ≫
        unitHom J F ((inputComp F q p).hom.app N.obj) := by
  rw [unitHom_eq_sectionFunctor, unitHom_eq_sectionFunctor]
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M.obj)
      ((F.map q.op.toLoc).toFunctor.obj N.obj) p).hom.app (op (Over.mk (𝟙 Z)))
      ((homSheaf J F ((F.map q.op.toLoc).toFunctor.obj M.obj)
        ((F.map q.op.toLoc).toFunctor.obj N.obj)).obj.map
          (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z)))).op
            ((restrictionIso J F M.obj N.obj q).hom.app (op (Over.mk (𝟙 Y)))
              ((homSheaf J F M.obj N.obj).obj.map
                (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y)))).op f))) =
    (sheafHomMap J F ((inputComp F q p).inv.app M.obj) ((inputComp F q p).hom.app N.obj)).app
      (op (Over.mk (𝟙 Z)))
      ((restrictionIso J F M.obj N.obj (p ≫ q)).hom.app (op (Over.mk (𝟙 Z)))
        ((homSheaf J F M.obj N.obj).obj.map
          (toTerminal ((Over.map (p ≫ q)).obj (Over.mk (𝟙 Z)))).op f))
  rw [← NatTrans.naturality_apply]
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M.obj)
      ((F.map q.op.toLoc).toFunctor.obj N.obj) p).hom.app (op (Over.mk (𝟙 Z)))
      ((restrictionIso J F M.obj N.obj q).hom.app
        (op ((Over.map p).obj (Over.mk (𝟙 Z))))
        ((homSheaf J F M.obj N.obj).obj.map
          ((Over.map q).map (toTerminal ((Over.map p).obj (Over.mk (𝟙 Z))))).op
          ((homSheaf J F M.obj N.obj).obj.map
            (toTerminal ((Over.map q).obj (Over.mk (𝟙 Y)))).op f))) = _
  rw [hom_restrict_trans]
  have h := congr($(restrictionIso_coherence J F M.obj N.obj q p).app
    (op (Over.mk (𝟙 Z))) ((homSheaf J F M.obj N.obj).obj.map
      (toTerminal ((Over.map (p ≫ q)).obj (Over.mk (𝟙 Z)))).op f))
  change (restrictionIso J F ((F.map q.op.toLoc).toFunctor.obj M.obj)
      ((F.map q.op.toLoc).toFunctor.obj N.obj) p).hom.app (op (Over.mk (𝟙 Z)))
      ((restrictionIso J F M.obj N.obj q).hom.app
        (op ((Over.map p).obj (Over.mk (𝟙 Z))))
        ((reindexComp p q (homSheaf J F M.obj N.obj).obj).app (op (Over.mk (𝟙 Z)))
          ((homSheaf J F M.obj N.obj).obj.map
            (toTerminal ((Over.map (p ≫ q)).obj (Over.mk (𝟙 Z)))).op f))) = _ at h
  rw [reindexComp_restrict] at h
  exact h

def restrictionIdIso (X : C) : restriction J F (𝟙 X) ≅ 𝟭 (Fiber J F X) :=
  NatIso.ofComponents (fun M => (unitFunctor J F X).mapIso ((inputId F X).app M.obj)) (by
    intro M N f
    change (restriction J F (𝟙 X)).map f ≫ unitHom J F ((inputId F X).hom.app N.obj) =
      unitHom J F ((inputId F X).hom.app M.obj) ≫ f
    rw [restriction_id_map]
    simp only [Category.assoc, ← unitHom_comp]
    simp
    exact congrArg (fun h => unitHom J F ((inputId F X).hom.app M.obj) ≫ h)
      (Category.comp_id f))

def restrictionCompIso {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) :
    restriction J F (p ≫ q) ≅ restriction J F q ⋙ restriction J F p :=
  NatIso.ofComponents (fun M => (unitFunctor J F Z).mapIso ((inputComp F q p).app M.obj)) (by
    intro M N f
    change (restriction J F (p ≫ q)).map f ≫ unitHom J F ((inputComp F q p).hom.app N.obj) =
      unitHom J F ((inputComp F q p).hom.app M.obj) ≫
        (restriction J F p).map ((restriction J F q).map f)
    rw [restriction_comp_map]
    simp only [← Category.assoc, ← unitHom_comp]
    simp)

@[simp]
theorem restrictionIdIso_hom_app (X : C) (M : Fiber J F X) :
    (restrictionIdIso J F X).hom.app M = unitHom J F ((inputId F X).hom.app M.obj) := rfl

@[simp]
theorem restrictionIdIso_inv_app (X : C) (M : Fiber J F X) :
    (restrictionIdIso J F X).inv.app M = unitHom J F ((inputId F X).inv.app M.obj) := rfl

@[simp]
theorem restrictionCompIso_hom_app {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) (M : Fiber J F X) :
    (restrictionCompIso J F q p).hom.app M =
      unitHom J F ((inputComp F q p).hom.app M.obj) := rfl

@[simp]
theorem restrictionCompIso_inv_app {Y Z : C} (q : Y ⟶ X) (p : Z ⟶ Y) (M : Fiber J F X) :
    (restrictionCompIso J F q p).inv.app M =
      unitHom J F ((inputComp F q p).inv.app M.obj) := rfl

@[simp]
theorem restriction_obj_obj {Y : C} (q : Y ⟶ X) (M : Fiber J F X) :
    ((restriction J F q).obj M).obj = (F.map q.op.toLoc).toFunctor.obj M.obj := rfl

end SquareKit.HomwisePrestackification
