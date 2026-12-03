import SquareKit.SimplicialPresheafKan
/-! Identity, composition and index-functor coherence for ordinary Lan.
All comparison maps are determined by the Kan unit and its universal property. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open SquareKit.SimplicialPresheaf SquareKit.SimplicialPresheaf.Kan
universe a b v
namespace SquareKit.SimplicialPresheaf.Kan
variable {C D E : Type a} [Category.{b} C] [Category.{b} D] [Category.{b} E]
variable (L : C ⥤ D) (M : D ⥤ E)
/-- The composite Kan unit, obtained by successive extension. -/
def compUnit (F : PSh.{a,b,v} (C := C)) :
    F ⟶ (L ⋙ M).op ⋙ (left M).obj ((left L).obj F) :=
  unit L F ≫ Functor.whiskerLeft L.op (unit M ((left L).obj F))
instance (F : PSh.{a,b,v} (C := C)) :
    ((left M).obj ((left L).obj F)).IsLeftKanExtension (compUnit L M F) := by
  apply (Functor.isLeftKanExtension_iff_postcompose (α := unit L F)
    (L ⋙ M).op (Iso.refl _) (unit M ((left L).obj F)) (compUnit L M F) (by
      apply NatTrans.ext; funext X
      simp [compUnit])).mp
  infer_instance

/-- Comparison with successive extension, derived from uniqueness. -/
def compIsoObj (F : PSh.{a,b,v} (C := C)) :
    (left (L ⋙ M)).obj F ≅ (left M).obj ((left L).obj F) :=
  Functor.leftKanExtensionUnique _ (unit (L ⋙ M) F) _ (compUnit L M F)

@[reassoc (attr := simp)] lemma compIsoObj_fac (F : PSh.{a,b,v} (C := C)) :
    unit (L ⋙ M) F ≫ Functor.whiskerLeft (L ⋙ M).op (compIsoObj L M F).hom =
      compUnit L M F := by simp [compIsoObj]

@[reassoc (attr := simp)] lemma compIsoObj_fac_app (F : PSh.{a,b,v} (C := C)) (X : Cᵒᵖ) :
    (unit (L ⋙ M) F).app X ≫ (compIsoObj L M F).hom.app ((L ⋙ M).op.obj X) =
      (unit L F).app X ≫ (unit M ((left L).obj F)).app (L.op.obj X) :=
  congrArg (fun k ↦ k.app X) (compIsoObj_fac L M F)

/-- Composition comparison natural in every input presheaf. -/
def compIso : left.{a,b,v} (L ⋙ M) ≅ left L ⋙ left M :=
  NatIso.ofComponents (compIsoObj L M) (by
    intro F G α
    apply hom_ext (L ⋙ M)
    apply NatTrans.ext; funext X
    simp only [Functor.whiskerLeft_comp, Functor.whiskerLeft_app, NatTrans.comp_app,
      Functor.comp_map, unit_map_app_assoc.{a,b,v}, compIsoObj_fac_app.{a,b,v},
      compIsoObj_fac_app_assoc.{a,b,v}]
    change α.app X ≫ (unit L G).app X ≫ (unit M ((left L).obj G)).app (L.op.obj X) =
      (unit L F).app X ≫ (unit M ((left L).obj F)).app (L.op.obj X) ≫
        ((left M).map ((left L).map α)).app (M.op.obj (L.op.obj X))
    erw [unit_map_app.{a,b,v} M, unit_map_app_assoc.{a,b,v} L])

/-- The extension along the identity recovers its input. -/
def idIsoObj (F : PSh.{a,b,v} (C := C)) : (left (𝟭 C)).obj F ≅ F :=
  Functor.leftKanExtensionUnique _ (unit (𝟭 C) F) _ F.leftUnitor.inv

@[reassoc (attr := simp)] lemma idIsoObj_fac (F : PSh.{a,b,v} (C := C)) :
    unit (𝟭 C) F ≫ (idIsoObj F).hom = 𝟙 F := by
  apply NatTrans.ext; funext X
  simpa [idIsoObj] using Functor.descOfIsLeftKanExtension_fac_app
    ((left (𝟭 C)).obj F) (unit (𝟭 C) F) F F.leftUnitor.inv X

@[reassoc (attr := simp)] lemma idIsoObj_fac_app (F : PSh.{a,b,v} (C := C)) (X : Cᵒᵖ) :
    (unit (𝟭 C) F).app X ≫ (idIsoObj F).hom.app X = 𝟙 _ :=
  congrArg (fun k ↦ k.app X) (idIsoObj_fac F)

/-- Identity comparison natural in every input presheaf. -/
def idIso : left.{a,b,v} (𝟭 C) ≅ 𝟭 (PSh.{a,b,v} (C := C)) :=
  NatIso.ofComponents idIsoObj (by
    intro F G α
    apply hom_ext (𝟭 C)
    apply NatTrans.ext; funext X
    change (unit (𝟭 C) F).app X ≫ ((left (𝟭 C)).map α).app X ≫ (idIsoObj G).hom.app X =
      (unit (𝟭 C) F).app X ≫ (idIsoObj F).hom.app X ≫ α.app X
    erw [unit_map_app_assoc.{a,b,v} (𝟭 C) α X, idIsoObj_fac_app_assoc.{a,b,v}, idIsoObj_fac_app.{a,b,v},
      Category.comp_id])

variable {B : Type a} [Category.{b} B] (N : E ⥤ B)
@[reassoc] lemma comp_triple (F : PSh.{a,b,v} (C := C)) :
    (compIsoObj L (M ⋙ N) F).hom ≫ (compIsoObj M N ((left L).obj F)).hom =
    (compIsoObj (L ⋙ M) N F).hom ≫ (left N).map (compIsoObj L M F).hom := by
  apply hom_ext (L ⋙ M ⋙ N)
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [compIsoObj_fac_app_assoc.{a,b,v} L (M ⋙ N) F X]
  conv_lhs =>
    arg 2
    erw [compIsoObj_fac_app.{a,b,v} M N ((left L).obj F) (L.op.obj X)]
  erw [compIsoObj_fac_app_assoc.{a,b,v} (L ⋙ M) N F X]
  conv_rhs =>
    arg 2
    erw [unit_map_app.{a,b,v} N (compIsoObj L M F).hom ((L ⋙ M).op.obj X)]
  erw [compIsoObj_fac_app_assoc.{a,b,v} L M F X]
  rfl

lemma comp_unit_left (F : PSh.{a,b,v} (C := C)) :
    (compIsoObj (𝟭 C) L F).hom ≫ (left L).map (idIsoObj F).hom = 𝟙 _ := by
  apply hom_ext (𝟭 C ⋙ L)
  apply NatTrans.ext; funext X
  change (unit (𝟭 C ⋙ L) F).app X ≫
      (compIsoObj (𝟭 C) L F).hom.app (L.op.obj X) ≫
      ((left L).map (idIsoObj F).hom).app (L.op.obj X) = (unit L F).app X ≫ 𝟙 _
  erw [compIsoObj_fac_app_assoc.{a,b,v} (𝟭 C) L F X, unit_map_app.{a,b,v} L (idIsoObj F).hom X, idIsoObj_fac_app_assoc.{a,b,v},
    Category.comp_id]

lemma comp_unit_right (F : PSh.{a,b,v} (C := C)) :
    (compIsoObj L (𝟭 D) F).hom ≫ (idIsoObj ((left L).obj F)).hom = 𝟙 _ := by
  apply hom_ext (L ⋙ 𝟭 D)
  apply NatTrans.ext; funext X
  change (unit (L ⋙ 𝟭 D) F).app X ≫
      (compIsoObj L (𝟭 D) F).hom.app (L.op.obj X) ≫
      (idIsoObj ((left L).obj F)).hom.app (L.op.obj X) = (unit L F).app X ≫ 𝟙 _
  erw [compIsoObj_fac_app_assoc.{a,b,v} L (𝟭 D) F X, idIsoObj_fac_app.{a,b,v}]
  rfl

section Index
variable {C D : Type a} [Category.{b} C] [Category.{b} D]
variable {L L' L'' : C ⥤ D}
/-- A transformation of index functors induces a map of their left extensions. -/
def indexMap (α : L ⟶ L') (F : PSh.{a,b,v} (C := C)) :
    (left L).obj F ⟶ (left L').obj F :=
  desc L (unit L' F ≫ Functor.whiskerRight (NatTrans.op α) ((left L').obj F))
@[reassoc (attr := simp)] lemma indexMap_fac (α : L ⟶ L') (F : PSh.{a,b,v} (C := C)) (X : Cᵒᵖ) :
    (unit L F).app X ≫ (indexMap α F).app (L.op.obj X) =
      (unit L' F).app X ≫ ((left L').obj F).map ((α.app X.unop).op) := by
  exact unit_desc_app L _ X
lemma indexMap_id (F : PSh.{a,b,v} (C := C)) : indexMap (𝟙 L) F = 𝟙 _ := by
  apply hom_ext L
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [indexMap_fac]
  simp
@[reassoc] lemma indexMap_comp (α : L ⟶ L') (β : L' ⟶ L'') (F : PSh.{a,b,v} (C := C)) :
    indexMap (α ≫ β) F = indexMap α F ≫ indexMap β F := by
  apply hom_ext L
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, indexMap_fac, indexMap_fac_assoc,
    op_comp, Functor.map_comp]
  erw [(indexMap β F).naturality ((α.app X.unop).op)]
  erw [indexMap_fac_assoc.{a,b,v} β F X]
/-- An index isomorphism gives an extension isomorphism by functoriality. -/
def indexIso (e : L ≅ L') (F : PSh.{a,b,v} (C := C)) :
    (left L).obj F ≅ (left L').obj F where
  hom := indexMap e.hom F
  inv := indexMap e.inv F
  hom_inv_id := by rw [← indexMap_comp, e.hom_inv_id, indexMap_id]
  inv_hom_id := by rw [← indexMap_comp, e.inv_hom_id, indexMap_id]
@[reassoc] lemma indexMap_naturality (α : L ⟶ L') {F G : PSh.{a,b,v} (C := C)} (k : F ⟶ G) :
    (left L).map k ≫ indexMap α G = indexMap α F ≫ (left L').map k := by
  apply hom_ext L
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [unit_map_app_assoc.{a,b,v} L k X]
  conv_lhs =>
    arg 2
    erw [indexMap_fac.{a,b,v} α G X]
  erw [indexMap_fac_assoc.{a,b,v} α F X]
  erw [((left L').map k).naturality ((α.app X.unop).op)]
  erw [unit_map_app_assoc.{a,b,v} L' k X]
/-- Index-isomorphism transport is natural in the input presheaf. -/
def indexNatIso (e : L ≅ L') : left.{a,b,v} L ≅ left L' :=
  NatIso.ofComponents (indexIso e) (fun k ↦ indexMap_naturality e.hom k)
end Index
section Whisker
variable {C D E : Type a} [Category.{b} C] [Category.{b} D] [Category.{b} E]
variable {L L' : C ⥤ D} {M M' : D ⥤ E}
@[reassoc] lemma indexMap_whiskerRight (α : L ⟶ L') (M : D ⥤ E) (F : PSh.{a,b,v} (C := C)) :
    indexMap (Functor.whiskerRight α M) F ≫ (compIsoObj L' M F).hom =
      (compIsoObj L M F).hom ≫ (left M).map (indexMap α F) := by
  apply hom_ext (L ⋙ M)
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [indexMap_fac_assoc.{a,b,v} (Functor.whiskerRight α M) F X,
    compIsoObj_fac_app_assoc.{a,b,v} L M F X]
  erw [(compIsoObj L' M F).hom.naturality ((M.map (α.app X.unop)).op)]
  erw [compIsoObj_fac_app_assoc.{a,b,v} L' M F X]
  conv_rhs =>
    arg 2
    erw [unit_map_app.{a,b,v} M (indexMap α F) (L.op.obj X)]
  erw [indexMap_fac_assoc.{a,b,v} α F X]
  conv_lhs =>
    arg 2
    erw [← (unit M ((left L').obj F)).naturality ((α.app X.unop).op)]
  rfl
@[reassoc] lemma indexMap_whiskerLeft (L : C ⥤ D) (β : M ⟶ M') (F : PSh.{a,b,v} (C := C)) :
    indexMap (Functor.whiskerLeft L β) F ≫ (compIsoObj L M' F).hom =
      (compIsoObj L M F).hom ≫ indexMap β ((left L).obj F) := by
  apply hom_ext (L ⋙ M)
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [indexMap_fac_assoc.{a,b,v} (Functor.whiskerLeft L β) F X,
    compIsoObj_fac_app_assoc.{a,b,v} L M F X]
  erw [(compIsoObj L M' F).hom.naturality ((β.app (L.obj X.unop)).op)]
  erw [compIsoObj_fac_app_assoc.{a,b,v} L M' F X]
  conv_rhs =>
    arg 2
    erw [indexMap_fac.{a,b,v} β ((left L).obj F) (L.op.obj X)]
  rfl
end Whisker
end SquareKit.SimplicialPresheaf.Kan
