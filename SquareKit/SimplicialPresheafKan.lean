import SquareKit.SimplicialPresheaf
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
/-! Ordinary pointwise Kan extension for simplicial presheaves at independent object,
hom and coefficient universes. Existence, the adjunction, representable recovery
and coproduct transport are constructed from native colimits. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe a b v
namespace SquareKit.SimplicialPresheaf.Kan
variable {C D : Type a} [Category.{b} C] [Category.{b} D] (L : C ⥤ D)
open SquareKit.SimplicialPresheaf


/-- The actual costructured-arrow diagram computing the ordinary left Kan extension. -/
abbrev fiberDiagram (F : PSh.{a,b,v} (C := C)) (Y : Dᵒᵖ) :=
  CostructuredArrow.proj L.op Y ⋙ F

/-- The chosen value universe contains these colimits, without a caller Kan assumption. -/
theorem fiber_colimit_exists (F : PSh.{a,b,v} (C := C)) (Y : Dᵒᵖ) :
    HasColimit (fiberDiagram L F Y) := by infer_instance

/-- Restriction has the direction from presheaves on D to presheaves on C. -/
abbrev restrict : PSh.{a,b,v} (C := D) ⥤ PSh.{a,b,v} (C := C) :=
  (Functor.whiskeringLeft _ _ SSet).obj L.op

/-- Ordinary left Kan extension, constructed from the available pointwise colimits. -/
abbrev left : PSh.{a,b,v} (C := C) ⥤ PSh.{a,b,v} (C := D) := L.op.lan

/-- The native map-out universal property supplies the adjunction. -/
def adjunction : left.{a,b,v} L ⊣ restrict L := L.op.lanAdjunction _

/-- Evaluation of the constructed left adjoint is the actual pointwise colimit. -/
def pointwiseIso (F : PSh.{a,b,v} (C := C)) (Y : Dᵒᵖ) :
    ((left L).obj F).obj Y ≅ colimit (fiberDiagram L F Y) :=
  L.op.leftKanExtensionObjIsoColimit F Y

/-- The unit, exposed in uncurried presheaf form. -/
abbrev unit (F : PSh.{a,b,v} (C := C)) : F ⟶ L.op ⋙ (left L).obj F :=
  L.op.lanUnit.app F

/-- The actual colimit injection is the unit followed by the corresponding target map. -/
@[reassoc (attr := simp)] lemma pointwiseIso_ι (F : PSh.{a,b,v} (C := C)) (Y : Dᵒᵖ)
    (j : CostructuredArrow L.op Y) :
    colimit.ι (fiberDiagram L F Y) j ≫ (pointwiseIso L F Y).inv =
      (unit L F).app j.left ≫ ((left L).obj F).map j.hom :=
  Functor.ι_leftKanExtensionObjIsoColimit_inv L.op F Y j

/-- Extend a map out of F using the actual Kan universal property. -/
def desc {F : PSh.{a,b,v} (C := C)} {G : PSh.{a,b,v} (C := D)}
    (α : F ⟶ L.op ⋙ G) : (left L).obj F ⟶ G :=
  ((left L).obj F).descOfIsLeftKanExtension (unit L F) G α

@[reassoc (attr := simp)] lemma unit_desc {F : PSh.{a,b,v} (C := C)}
    {G : PSh.{a,b,v} (C := D)} (α : F ⟶ L.op ⋙ G) :
    unit L F ≫ Functor.whiskerLeft L.op (desc L α) = α :=
  Functor.descOfIsLeftKanExtension_fac _ _ _ _

lemma hom_ext {F : PSh.{a,b,v} (C := C)} {G : PSh.{a,b,v} (C := D)}
    (α β : (left L).obj F ⟶ G)
    (h : unit L F ≫ Functor.whiskerLeft L.op α =
      unit L F ≫ Functor.whiskerLeft L.op β) : α = β :=
  Functor.hom_ext_of_isLeftKanExtension _ _ _ _ h

/-- The lifted Yoneda map at the exact lift used by the public M0 representable. -/
def typeUnit (X : C) : uliftYoneda.{max a v}.obj X ⟶ L.op ⋙ uliftYoneda.{max a v}.obj (L.obj X) where
  app Y := ↾fun t ↦ ULift.up (L.map t.down)
  naturality X Y f := by ext t; simp [uliftYoneda]

instance (X : C) (Y : L.op.LeftExtension (uliftYoneda.{max a v}.obj X)) :
    Unique (Functor.LeftExtension.mk _ (typeUnit.{a,b,v} L X) ⟶ Y) where
  default := StructuredArrow.homMk
    (uliftYonedaEquiv.symm (uliftYonedaEquiv (F := L.op ⋙ Y.right) Y.hom)) (by
      ext Z ⟨f⟩
      simpa [uliftYonedaEquiv, uliftYoneda, typeUnit] using
        ConcreteCategory.congr_hom (CC := fun X ↦ X) (Y.hom.naturality f.op).symm (ULift.up (𝟙 _)))
  uniq φ := by
    ext1
    apply uliftYonedaEquiv.injective
    simp [← StructuredArrow.w φ, uliftYonedaEquiv, typeUnit]

instance (X : C) : (uliftYoneda.{max a v}.obj (L.obj X)).IsLeftKanExtension (typeUnit.{a,b,v} L X) :=
  ⟨⟨Limits.IsInitial.ofUnique _⟩⟩

/-- The representable unit after the constant-simplicial functor. -/
def reprUnit (X : C) : SquareKit.SimplicialPresheaf.repr.{a,b,v} X ⟶ L.op ⋙ SquareKit.SimplicialPresheaf.repr (L.obj X) :=
  Functor.whiskerRight (typeUnit L X) (Functor.const SimplexCategoryᵒᵖ) ≫
    (Functor.associator _ _ _).hom

instance (X : C) : (SquareKit.SimplicialPresheaf.repr.{a,b,v} (L.obj X)).IsLeftKanExtension (reprUnit L X) :=
  Functor.PreservesLeftKanExtension.preserves _ (typeUnit L X)

/-- Native Yoneda universality identifies the extension of every representable. -/
def reprIso (X : C) : L.op.lan.obj (SquareKit.SimplicialPresheaf.repr.{a,b,v} X) ≅ SquareKit.SimplicialPresheaf.repr (L.obj X) :=
  Functor.leftKanExtensionUnique _ (L.op.lanUnit.app _) _ (reprUnit L X)

@[reassoc (attr := simp)] lemma unit_desc_app {F : PSh.{a,b,v} (C := C)}
    {G : PSh.{a,b,v} (C := D)} (α : F ⟶ L.op ⋙ G) (X : Cᵒᵖ) :
    (unit L F).app X ≫ (desc L α).app (L.op.obj X) = α.app X :=
  Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _

@[reassoc (attr := simp)] lemma unit_map {F G : PSh.{a,b,v} (C := C)} (α : F ⟶ G) :
    unit L F ≫ Functor.whiskerLeft L.op ((left L).map α) = α ≫ unit L G :=
  (L.op.lanUnit.naturality α).symm

@[reassoc (attr := simp)] lemma unit_map_app {F G : PSh.{a,b,v} (C := C)}
    (α : F ⟶ G) (X : Cᵒᵖ) :
    (unit L F).app X ≫ ((left L).map α).app (L.op.obj X) = α.app X ≫ (unit L G).app X :=
  congrArg (fun k ↦ k.app X) (unit_map L α)

@[reassoc (attr := simp)] lemma reprIso_fac (X : C) :
    unit L (repr.{a,b,v} X) ≫ Functor.whiskerLeft L.op (reprIso L X).hom = reprUnit L X := by
  simp [reprIso]

@[reassoc (attr := simp)] lemma reprIso_fac_app (X : C) (Y : Cᵒᵖ) :
    (unit L (repr.{a,b,v} X)).app Y ≫ (reprIso L X).hom.app (L.op.obj Y) =
      (reprUnit L X).app Y := congrArg (fun k ↦ k.app Y) (reprIso_fac L X)

@[reassoc] lemma reprUnit_naturality {X Y : C} (f : X ⟶ Y) :
    reprMap.{a,b,v} f ≫ reprUnit L Y =
      reprUnit L X ≫ Functor.whiskerLeft L.op (reprMap (L.map f)) := by
  ext Z n t
  exact congrArg ULift.up (L.map_comp t.down f)

/-- Representable recovery is natural in every morphism of the full index category. -/
@[reassoc] lemma reprIso_naturality {X Y : C} (f : X ⟶ Y) :
    (left.{a,b,v} L).map (reprMap f) ≫ (reprIso L Y).hom =
      (reprIso L X).hom ≫ reprMap (L.map f) := by
  apply hom_ext L
  simp only [Functor.whiskerLeft_comp, unit_map_assoc, reprIso_fac_assoc,
    reprIso_fac, reprUnit_naturality]
/-- Colimit preservation follows from the constructed adjunction. -/
instance : PreservesColimitsOfSize.{0,0} (left.{a,b,v} L) :=
  (adjunction.{a,b,v} L).leftAdjoint_preservesColimits

/-- Transport of a coproduct, valid for arbitrary simplicial presheaves. -/
def coprodIso (F G : PSh.{a,b,v} (C := C)) :
    (left L).obj (F ⨿ G) ≅ (left L).obj F ⨿ (left L).obj G :=
  (PreservesColimitPair.iso (left L) F G).symm
@[reassoc (attr := simp)] lemma inl_coprodIso (F G : PSh.{a,b,v} (C := C)) :
    (left L).map (coprod.inl : F ⟶ F ⨿ G) ≫ (coprodIso L F G).hom = coprod.inl := by
  rw [← cancel_mono (coprodIso L F G).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp [coprodIso]
@[reassoc (attr := simp)] lemma inr_coprodIso (F G : PSh.{a,b,v} (C := C)) :
    (left L).map (coprod.inr : G ⟶ F ⨿ G) ≫ (coprodIso L F G).hom = coprod.inr := by
  rw [← cancel_mono (coprodIso L F G).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp [coprodIso]
/-- Extend two maps through the transported coproduct. -/
def coprodDesc {F G : PSh.{a,b,v} (C := C)} {H : PSh.{a,b,v} (C := D)}
    (f : (left L).obj F ⟶ H) (g : (left L).obj G ⟶ H) :
    (left L).obj (F ⨿ G) ⟶ H := (coprodIso L F G).hom ≫ coprod.desc f g
@[reassoc (attr := simp)] lemma coprodDesc_inl {F G : PSh.{a,b,v} (C := C)}
    {H : PSh.{a,b,v} (C := D)} (f : (left L).obj F ⟶ H) (g : (left L).obj G ⟶ H) :
    (left L).map coprod.inl ≫ coprodDesc L f g = f := by simp [coprodDesc]

@[reassoc (attr := simp)] lemma coprodDesc_inr {F G : PSh.{a,b,v} (C := C)}
    {H : PSh.{a,b,v} (C := D)} (f : (left L).obj F ⟶ H) (g : (left L).obj G ⟶ H) :
    (left L).map coprod.inr ≫ coprodDesc L f g = g := by simp [coprodDesc]

lemma coprod_hom_ext {F G : PSh.{a,b,v} (C := C)} {H : PSh.{a,b,v} (C := D)}
    (f g : (left L).obj (F ⨿ G) ⟶ H)
    (hl : (left L).map coprod.inl ≫ f = (left L).map coprod.inl ≫ g)
    (hr : (left L).map coprod.inr ≫ f = (left L).map coprod.inr ≫ g) : f = g := by
  apply (cancel_epi (coprodIso L F G).inv).mp
  apply coprod.hom_ext
  · simpa [coprodIso] using hl
  · simpa [coprodIso] using hr
end SquareKit.SimplicialPresheaf.Kan
