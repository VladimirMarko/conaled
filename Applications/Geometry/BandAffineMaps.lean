import Applications.Geometry.BandGluing

/-! # Maps from arbitrary band spaces to affine targets

Actual local stalk maps determine an affine-target morphism from its map on
global sections. Independently supplied global coefficient maps induce affine
chart maps, and those maps agree on arbitrary common source spaces.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open Applications.Matroid.Coefficients
universe u
namespace BandAffineMaps
variable {X : PointedMonoidScheme.Space.{u}} {A : Type u} [CommMonoidWithZero A]
def globalPull (F : X ⟶ sheafedSpace A) : A →*₀ X.presheaf.obj (op ⊤) :=
  (F.hom.c.app (op ⊤)).comp (sectionOf A ⊤)
def stalkFromLocalization (F : X ⟶ sheafedSpace A) (x : X) :
    (F.hom.base x).Localization →*₀ X.presheaf.stalk x :=
  (F.hom.stalkMap x).comp (stalkEquiv A (F.hom.base x)).symm.toMonoidWithZeroHom

theorem stalkFromLocalization_of (F : X ⟶ sheafedSpace A) (x : X) (a : A) :
    stalkFromLocalization F x (PointedMonoidLocalization.of (F.hom.base x).complement a) =
      X.presheaf.germ ⊤ x (by trivial) (globalPull F a) := by
  have hinv : (stalkEquiv A (F.hom.base x)).symm
      (PointedMonoidLocalization.of (F.hom.base x).complement a) =
      germ A ⊤ (F.hom.base x) (by trivial) (sectionOf A ⊤ a) := by
    apply (stalkEquiv A (F.hom.base x)).injective
    rw [MulEquiv.apply_symm_apply]
    exact (stalkEquiv_germ A ⊤ (F.hom.base x) (by trivial) (sectionOf A ⊤ a)).symm
  change F.hom.stalkMap x ((stalkEquiv A (F.hom.base x)).symm _) = _
  rw [hinv]
  exact PresheafedSpace.stalkMap_germ_apply F.hom ⊤ x (by trivial) (sectionOf A ⊤ a)

theorem local_stalkFromLocalization (F : X ⟶ sheafedSpace A)
    (hF : PointedMonoidScheme.IsLocal F) (x : X) : IsLocalHom (stalkFromLocalization F x) := by
  let := hF x
  constructor
  intro a ha
  have h := IsUnit.of_map (show Stalk A (F.hom.base x) →*₀ X.presheaf.stalk x from F.hom.stalkMap x)
    ((stalkEquiv A (F.hom.base x)).symm a) ha
  simpa using h.map (stalkEquiv A (F.hom.base x))

def basePrime (F : X ⟶ sheafedSpace A) (x : X) : Prime A := F.hom.base x

theorem base_mem_iff (F : X ⟶ sheafedSpace A) (hF : PointedMonoidScheme.IsLocal F) (x : X) (a : A) :
    a ∉ basePrime F x ↔ IsUnit (X.presheaf.germ ⊤ x (by trivial) (globalPull F a)) := by
  let := local_stalkFromLocalization F hF x
  rw [← isUnit_of_iff, ← stalkFromLocalization_of F x a]
  exact (isUnit_map_iff (stalkFromLocalization F x) _).symm
end BandAffineMaps
namespace BandAffineMaps
variable {X : PointedMonoidScheme.Space.{u}} {A : Type u} [CommMonoidWithZero A]
theorem base_eq_of_globalPull (F G : X ⟶ sheafedSpace A)
    (hF : PointedMonoidScheme.IsLocal F) (hG : PointedMonoidScheme.IsLocal G)
    (h : globalPull F = globalPull G) : F.hom.base = G.hom.base := by
  apply ConcreteCategory.hom_ext
  intro x
  change basePrime F x = basePrime G x
  apply (SetLike.coe_injective : Function.Injective (fun p : Prime A => (p : Set A)))
  ext a
  apply not_iff_not.mp
  change a ∉ basePrime F x ↔ a ∉ basePrime G x
  rw [base_mem_iff F hF, base_mem_iff G hG, h]

theorem hom_ext_globalPull (F G : X ⟶ sheafedSpace A)
    (hb : F.hom.base = G.hom.base) (hg : globalPull F = globalPull G) : F = G := by
  obtain ⟨f, fc⟩ := F
  obtain ⟨g, gc⟩ := G
  obtain rfl : f = g := hb
  apply SheafedSpace.hom_stalk_ext
    (InducedCategory.homMk ⟨f, fc⟩ : X ⟶ sheafedSpace A)
    (InducedCategory.homMk ⟨f, gc⟩ : X ⟶ sheafedSpace A) rfl
  intro x
  erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  have hloc : stalkFromLocalization (InducedCategory.homMk ⟨f, fc⟩) x =
      stalkFromLocalization (InducedCategory.homMk ⟨f, gc⟩) x := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    exact (stalkFromLocalization_of (InducedCategory.homMk ⟨f, fc⟩) x a).trans
      ((congrArg (fun k : A →*₀ X.presheaf.obj (op ⊤) => X.presheaf.germ ⊤ x (by trivial) (k a)) hg).trans
        (stalkFromLocalization_of (InducedCategory.homMk ⟨f, gc⟩) x a).symm)
  apply MonoidWithZeroHom.ext
  intro a
  have h := congrArg (fun k => k (stalkEquiv A (f x) a)) hloc
  change (PresheafedSpace.Hom.stalkMap ⟨f, fc⟩ x)
      ((stalkEquiv A (f x)).symm (stalkEquiv A (f x) a)) =
    (PresheafedSpace.Hom.stalkMap ⟨f, gc⟩ x)
      ((stalkEquiv A (f x)).symm (stalkEquiv A (f x) a)) at h
  erw [MulEquiv.symm_apply_apply] at h
  exact h

/-- Locality and global sections determine the full native map, without
requiring an affine source. -/
theorem local_hom_ext (F G : X ⟶ sheafedSpace A)
    (hF : PointedMonoidScheme.IsLocal F) (hG : PointedMonoidScheme.IsLocal G)
    (h : globalPull F = globalPull G) : F = G :=
  hom_ext_globalPull F G (base_eq_of_globalPull F G hF hG h) h
end BandAffineMaps
namespace BandAffineMaps
variable {X : BandSpace.Space.{u}} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
def bandGlobalPull (F : X ⟶ BandScheme.affine B) : Hom B (X.enrichment.obj ⊤) :=
  (F.toMap.app ⊤).comp (BandSheaf.constant ⊤)
/-- Null-enriched maps to an affine target are determined on global sections. -/
theorem band_hom_ext (F G : X ⟶ BandScheme.affine B)
    (h : bandGlobalPull F = bandGlobalPull G) : F = G := by
  apply BandSpace.Hom.ext
  apply local_hom_ext F.hom G.hom F.isLocal G.isLocal
  exact congrArg Hom.toMonoidWithZeroHom h
end BandAffineMaps
namespace BandAffineMaps
variable {X Y : BandSpace.Space.{u}} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
def globalSectionsFunctor : BandSpace.Space.{u}ᵒᵖ ⥤ BandCat.{u} where
  obj X := X.unop.enrichment.obj ⊤
  map f := f.unop.toMap.app ⊤
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

theorem bandGlobalPull_comp (f : X ⟶ Y) (g : Y ⟶ BandScheme.affine B) :
    bandGlobalPull (f ≫ g) = (f.toMap.app ⊤).comp (bandGlobalPull g) :=
  Hom.ext fun _ => rfl

theorem bandGlobalPull_specMap {C : Type u} [CommMonoidWithZero C] [NullRelation C] [Band C]
    (f : Hom B C) : bandGlobalPull (BandScheme.specMap f) = (BandSheaf.constant ⊤).comp f := by
  apply Hom.ext
  intro a
  exact sectionMap_sectionOf f.toMonoidWithZeroHom ⊤ a
end BandAffineMaps
namespace BandAffineMaps
variable {X : BandSpace.Space.{u}} {B C : Type u}
    [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C]
def chartMap (φ : Hom B (X.enrichment.obj ⊤)) (f : BandScheme.affine C ⟶ X) :
    BandScheme.affine C ⟶ BandScheme.affine B :=
  BandScheme.specMap ((BandScheme.globalIso C).hom.comp ((f.toMap.app ⊤).comp φ))
theorem chartMap_globalPull (φ : Hom B (X.enrichment.obj ⊤)) (f : BandScheme.affine C ⟶ X) :
    bandGlobalPull (chartMap φ f) = (f.toMap.app ⊤).comp φ := by
  rw [chartMap, bandGlobalPull_specMap]
  apply Hom.ext
  intro a
  change sectionOf C ⊤ ((BandScheme.globalIso C).hom ((f.toMap.app ⊤) (φ a))) = _
  rw [BandScheme.globalIso_apply]
  exact sectionOf_globalEquiv _

/-- The chart maps agree on every common source, before choosing an atlas
or assuming an overlap is affine. -/
theorem chartMap_compatible {D : Type u} [CommMonoidWithZero D] [NullRelation D] [Band D]
    {P : BandSpace.Space.{u}} (φ : Hom B (X.enrichment.obj ⊤))
    (f : BandScheme.affine C ⟶ X) (g : BandScheme.affine D ⟶ X)
    (h : P ⟶ BandScheme.affine C) (k : P ⟶ BandScheme.affine D) (w : h ≫ f = k ≫ g) :
    h ≫ chartMap φ f = k ≫ chartMap φ g := by
  apply band_hom_ext
  rw [bandGlobalPull_comp, bandGlobalPull_comp, chartMap_globalPull, chartMap_globalPull]
  apply Hom.ext
  intro a
  exact congrArg (fun m : P ⟶ X => (show P.enrichment.obj ⊤ from m.toMap.app ⊤ (φ a))) w
end BandAffineMaps

/-! Affine targets represent global band homomorphisms for every locally affine source. -/
namespace BandAffineMaps
open BandSpace
variable {X : Space.{u}} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    {ι : Type u} (C : ι → BandCat.{u}) (g : ∀ i, BandScheme.affine (C i) ⟶ X)
    [hg : ∀ i, IsOpenImmersion (g i)]
    (cover : ∀ x : X.toMonoid, ∃ i y, (g i).hom.hom.base y = x)
    (φ : Hom B (X.enrichment.obj ⊤))
include cover in
theorem chartImage_cover : iSup (fun i => openImage (g i)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, hy⟩ := cover x
  exact Opens.mem_iSup.mpr ⟨i, y, hy⟩
def chartImageMap (i : ι) : openRestrict X (openImage (g i)) ⟶ BandScheme.affine B :=
  (openImageIso (g i)).inv ≫ chartMap φ (g i)
theorem chartImageMap_compatible (i j : ι) :
    openRestrictionMap X (show openImage (g i) ⊓ openImage (g j) ≤ openImage (g i) from inf_le_left) ≫
      chartImageMap C g φ i =
    openRestrictionMap X (show openImage (g i) ⊓ openImage (g j) ≤ openImage (g j) from inf_le_right) ≫
      chartImageMap C g φ j := by
  unfold chartImageMap
  rw [← Category.assoc, ← Category.assoc]
  apply chartMap_compatible
  simp only [Category.assoc, openImageIso_inv_map, openRestrictionMap_fac]
def fromChartCover : X ⟶ BandScheme.affine B :=
  glueOpenCover (fun i => openImage (g i)) (chartImage_cover C g cover)
    (chartImageMap C g φ) (chartImageMap_compatible C g φ)
theorem fromChartCover_chart (i : ι) : g i ≫ fromChartCover C g cover φ = chartMap φ (g i) := by
  have e := glueOpenCover_fac (fun i => openImage (g i)) (chartImage_cover C g cover)
    (chartImageMap C g φ) (chartImageMap_compatible C g φ) i
  have e' := congrArg (fun m => (openImageIso (g i)).hom ≫ m) e
  change (openImageIso (g i)).hom ≫ (openInclusion X (openImage (g i)) ≫
    fromChartCover C g cover φ) = (openImageIso (g i)).hom ≫
      (openImageIso (g i)).inv ≫ chartMap φ (g i) at e'
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, openImageIso_hom_inclusion] at e'
  exact e'
end BandAffineMaps
namespace BandAffineMaps
open BandSpace
variable {X : Space.{u}} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    {ι : Type u} (C : ι → BandCat.{u}) (g : ∀ i, BandScheme.affine (C i) ⟶ X)
    [hg : ∀ i, IsOpenImmersion (g i)]
    (cover : ∀ x : X.toMonoid, ∃ i y, (g i).hom.hom.base y = x)
    (φ : Hom B (X.enrichment.obj ⊤))
theorem fromChartCover_globalPull : bandGlobalPull (fromChartCover C g cover φ) = φ := by
  let U i := (openImage (g i)).isOpenEmbedding.functor.obj ⊤
  have hU : (⊤ : Opens X.toMonoid) ≤ iSup U := by
    intro x _
    obtain ⟨i, y, hy⟩ := cover x
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    exact ⟨⟨x, ⟨y, hy⟩⟩, trivial, rfl⟩
  apply sectionHom_ext (T := BandCat.of B) U ⊤ (fun _ => le_top) hU
  intro i
  have he := congrArg bandGlobalPull (fromChartCover_chart C g cover φ i)
  rw [bandGlobalPull_comp, chartMap_globalPull] at he
  let k : (openRestrict X (openImage (g i))).enrichment.obj ⊤ ⟶
      (BandScheme.affine (C i)).enrichment.obj ⊤ := (openImageIso (g i)).hom.toMap.app ⊤
  have hi : IsIso k := by
    change IsIso (globalSectionsFunctor.map (openImageIso (g i)).hom.op)
    infer_instance
  apply (cancel_mono k).mp
  have hg' := congrArg (fun m : BandScheme.affine (C i) ⟶ X => (show X.enrichment.obj ⊤ ⟶ (BandScheme.affine (C i)).enrichment.obj ⊤ from m.toMap.app ⊤)) (openImageIso_hom_inclusion (g i))
  rw [Category.assoc, Category.assoc]
  rw [show X.enrichment.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op ≫ k =
    (show X.enrichment.obj ⊤ ⟶ (BandScheme.affine (C i)).enrichment.obj ⊤ from
      (g i).toMap.app ⊤) from hg']
  exact he
end BandAffineMaps
namespace BandAffineMaps
open BandSpace
variable {X : Space.{u}} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
theorem exists_of_global (hX : LocallyAffine X) (φ : Hom B (X.enrichment.obj ⊤)) :
    ∃ F : X ⟶ BandScheme.affine B, bandGlobalPull F = φ := by
  choose C g hg hc using hX
  let : ∀ x, IsOpenImmersion (g x) := hg
  have cover : ∀ x : X.toMonoid, ∃ i y, (g i).hom.hom.base y = x := by
    intro x
    obtain ⟨y, hy⟩ := hc x
    exact ⟨x, y, hy⟩
  exact ⟨fromChartCover C g cover φ, fromChartCover_globalPull C g cover φ⟩
def ofGlobal (hX : LocallyAffine X) (φ : Hom B (X.enrichment.obj ⊤)) : X ⟶ BandScheme.affine B :=
  (exists_of_global hX φ).choose
theorem ofGlobal_globalPull (hX : LocallyAffine X) (φ : Hom B (X.enrichment.obj ⊤)) :
    bandGlobalPull (ofGlobal hX φ) = φ := (exists_of_global hX φ).choose_spec

def affineTargetEquiv (hX : LocallyAffine X) :
    (X ⟶ BandScheme.affine B) ≃ Hom B (X.enrichment.obj ⊤) where
  toFun := bandGlobalPull
  invFun := ofGlobal hX
  left_inv _ := band_hom_ext _ _ (ofGlobal_globalPull hX _)
  right_inv := ofGlobal_globalPull hX

theorem ofGlobal_naturality {Y : Space.{u}} (hX : LocallyAffine X) (hY : LocallyAffine Y)
    (f : X ⟶ Y) (φ : Hom B (Y.enrichment.obj ⊤)) :
    f ≫ ofGlobal hY φ = ofGlobal hX ((f.toMap.app ⊤).comp φ) := by
  apply band_hom_ext
  rw [bandGlobalPull_comp, ofGlobal_globalPull, ofGlobal_globalPull]
end BandAffineMaps

namespace BandAffineMaps
variable {X : BandSpace.Space.{u}} {B C : Type u}
    [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C]
theorem bandGlobalPull_target (F : X ⟶ BandScheme.affine B) (ψ : Hom C B) :
    bandGlobalPull (F ≫ BandScheme.specMap ψ) = (bandGlobalPull F).comp ψ := by
  rw [bandGlobalPull_comp, bandGlobalPull_specMap]
  rfl

theorem ofGlobal_target (hX : BandSpace.LocallyAffine X)
    (φ : Hom B (X.enrichment.obj ⊤)) (ψ : Hom C B) :
    ofGlobal hX φ ≫ BandScheme.specMap ψ = ofGlobal hX (φ.comp ψ) := by
  apply band_hom_ext
  rw [bandGlobalPull_target, ofGlobal_globalPull, ofGlobal_globalPull]
end BandAffineMaps
