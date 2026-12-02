import Applications.Geometry.PointedMonoidSheaf
import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Intrinsic pointed-monoid schemes

Affine principal localizations are open immersions of the actual sheafed
spaces. Schemes are pointed-monoid sheafed spaces locally covered by these
affines, with local maps on their native categorical stalks.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open AlgebraicGeometry

universe u
namespace PointedMonoidScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type u} [CommMonoidWithZero A]

/-- The actual stalk map of any localization is an isomorphism. -/
instance localization_stalk_isIso (S : Submonoid A) (q : Prime (Localization S)) :
    IsIso ((affineMap (PointedMonoidLocalization.of S)).hom.stalkMap q) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e : Stalk A (comap (PointedMonoidLocalization.of S) q) ≃* Stalk (Localization S) q :=
    ((stalkEquiv A _).trans (localizationPrimeEquiv S q)).trans
      (stalkEquiv (Localization S) q).symm
  have heq : (fun x => (affineMap (PointedMonoidLocalization.of S)).hom.stalkMap q x) = e := by
    funext x
    apply (stalkEquiv (Localization S) q).injective
    change stalkEquiv (Localization S) q
      ((affineMap (PointedMonoidLocalization.of S)).hom.stalkMap q x) =
      stalkEquiv (Localization S) q ((stalkEquiv (Localization S) q).symm
        (localizationPrimeEquiv S q (stalkEquiv A _ x)))
    rw [MulEquiv.apply_symm_apply]
    exact affineMap_stalk (PointedMonoidLocalization.of S) q x
  constructor
  · intro x y h
    apply e.injective
    exact (congrFun heq x).symm.trans (h.trans (congrFun heq y))
  · intro y
    obtain ⟨x, hx⟩ := e.surjective y
    exact ⟨x, (congrFun heq x).trans hx⟩

/-- Principal localization, unlike arbitrary localization, is an open immersion. -/
instance principal_isOpenImmersion (a : A) :
    SheafedSpace.IsOpenImmersion (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))) := by
  apply SheafedSpace.IsOpenImmersion.of_stalk_iso
  change IsOpenEmbedding (fun q => ((principalHomeomorph a) q).val)
  exact (isOpen_basicOpen a).isOpenEmbedding_subtypeVal.comp (principalHomeomorph a).isOpenEmbedding

/-- The image of the principal open immersion is precisely its principal open. -/
theorem principal_range (a : A) :
    Set.range (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).hom.base =
      basicOpen a := by
  change Set.range (fun q => ((principalHomeomorph a) q).val) = basicOpen a
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ((principalHomeomorph a) q).property
  · intro hp
    exact ⟨(principalHomeomorph a).symm ⟨p, hp⟩,
      congrArg Subtype.val ((principalHomeomorph a).apply_symm_apply ⟨p, hp⟩)⟩

/-- Native pointed-monoid sheafed spaces with points in the carrier universe. -/
abbrev Space := SheafedSpace.{u + 1, u, u} PointedCommMonCat.{u}

/-- Locality is a property of the actual categorical stalk maps. -/
def IsLocal {X Y : Space.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x : X, IsLocalHom (ConcreteCategory.hom (f.hom.stalkMap x))

/-- Every open immersion has local stalk maps. -/
theorem isLocal_of_openImmersion {X Y : Space.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f] : IsLocal f := by
  intro x
  let e := asIso (f.hom.stalkMap x)
  constructor
  intro a ha
  have hi := ha.map (ConcreteCategory.hom e.inv)
  have he : e.inv (e.hom a) = a := by
    exact congrArg (fun h => h a) e.hom_inv_id
  exact he ▸ hi

/-- Identity maps are local. -/
theorem isLocal_id (X : Space.{u}) : IsLocal (𝟙 X) := isLocal_of_openImmersion (𝟙 X)

/-- Locality is closed under composition. -/
theorem isLocal_comp {X Y Z : Space.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f ≫ g) := by
  intro x
  letI := hf x
  letI := hg (f.hom.base x)
  constructor
  intro a ha
  have heq := PresheafedSpace.stalkMap.comp f.hom g.hom x
  change (f ≫ g).hom.stalkMap x = _ at heq
  have hval := congrArg (fun h => h a) heq
  have hunit : IsUnit (f.hom.stalkMap x (g.hom.stalkMap (f.hom.base x) a)) := hval ▸ ha
  exact (hunit.of_map (ConcreteCategory.hom (f.hom.stalkMap x)) _).of_map
    (ConcreteCategory.hom (g.hom.stalkMap (f.hom.base x))) a

/-- If a composite is local and its second map is an open immersion, the first
map is local. The second map has invertible stalk maps. -/
theorem isLocal_of_comp_open {X Y Z : Space.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion g] (h : IsLocal (f ≫ g)) : IsLocal f := by
  intro x
  letI := h x
  let e := asIso (g.hom.stalkMap (f.hom.base x))
  constructor
  intro a ha
  let b := e.inv a
  have he : e.hom b = a := congrArg (fun k => k a) e.inv_hom_id
  have heq := congrArg (fun k => k b) (PresheafedSpace.stalkMap.comp f.hom g.hom x)
  have hc : IsUnit ((f ≫ g).hom.stalkMap x b) := by
    erw [heq]
    change IsUnit (f.hom.stalkMap x (e.hom b))
    rw [he]
    exact ha
  have hb := hc.of_map (ConcreteCategory.hom ((f ≫ g).hom.stalkMap x)) b
  exact he ▸ hb.map (ConcreteCategory.hom e.hom)

/-- Factor a map through a native open immersion when its image is contained there. -/
def liftOpen {X Y Z : Space.{u}} (f : X ⟶ Z) [SheafedSpace.IsOpenImmersion f]
    (g : Y ⟶ Z) (h : Set.range g.hom.base ⊆ Set.range f.hom.base) : Y ⟶ X :=
  InducedCategory.homMk (PresheafedSpace.IsOpenImmersion.lift f.hom g.hom h)

@[simp] theorem liftOpen_fac {X Y Z : Space.{u}} (f : X ⟶ Z)
    [SheafedSpace.IsOpenImmersion f] (g : Y ⟶ Z)
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) : liftOpen f g h ≫ f = g :=
  InducedCategory.hom_ext (PresheafedSpace.IsOpenImmersion.lift_fac f.hom g.hom h)

instance liftOpen_isOpenImmersion {X Y Z : Space.{u}} (f : X ⟶ Z)
    [SheafedSpace.IsOpenImmersion f] (g : Y ⟶ Z) [SheafedSpace.IsOpenImmersion g]
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    SheafedSpace.IsOpenImmersion (liftOpen f g h) := by
  letI := PresheafedSpace.IsOpenImmersion.pullback_snd_isIso_of_range_subset f.hom g.hom h
  change PresheafedSpace.IsOpenImmersion
    (inv (pullback.snd f.hom g.hom) ≫ pullback.fst f.hom g.hom)
  infer_instance

/-- Factoring a local map through an open immersion preserves locality. -/
theorem isLocal_liftOpen {X Y Z : Space.{u}} (f : X ⟶ Z)
    [SheafedSpace.IsOpenImmersion f] (g : Y ⟶ Z)
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) (hg : IsLocal g) :
    IsLocal (liftOpen f g h) := by
  apply isLocal_of_comp_open _ f
  rw [liftOpen_fac]
  exact hg

/-- Locality can be checked after a jointly surjective family of source maps. -/
theorem isLocal_of_cover {X Y : Space.{u}} (f : X ⟶ Y) {ι : Type u}
    (U : ι → Space.{u}) (i : ∀ j, U j ⟶ X)
    (hcover : ∀ x : X, ∃ j y, (i j).hom.base y = x)
    (hlocal : ∀ j, IsLocal (i j ≫ f)) : IsLocal f := by
  intro x
  obtain ⟨j, y, rfl⟩ := hcover x
  letI := hlocal j y
  constructor
  intro a ha
  have hunit := ha.map (ConcreteCategory.hom ((i j).hom.stalkMap y))
  have heq := congrArg (fun h => h a) (PresheafedSpace.stalkMap.comp (i j).hom f.hom y)
  have hc : IsUnit ((i j ≫ f).hom.stalkMap y a) := heq.symm ▸ hunit
  exact hc.of_map (ConcreteCategory.hom ((i j ≫ f).hom.stalkMap y)) a

/-- Being locally affine is an intrinsic existence property, not a chosen atlas. -/
def LocallyAffine (X : Space.{u}) : Prop :=
  ∀ x : X, ∃ (A : PointedCommMonCat.{u}) (f : sheafedSpace A ⟶ X),
    SheafedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.hom.base

/-- Open subspaces of locally affine spaces are locally affine. Principal
localizations refine an arbitrary open neighborhood in an affine chart. -/
theorem LocallyAffine.of_openImmersion {X Y : Space.{u}} (f : X ⟶ Y)
    [hf : SheafedSpace.IsOpenImmersion f] (hY : LocallyAffine Y) : LocallyAffine X := by
  intro x
  obtain ⟨A, g, hg, p, hp⟩ := hY (f.hom.base x)
  letI := hg
  let V : Set (Prime A) := g.hom.base ⁻¹' Set.range f.hom.base
  have hV : IsOpen V := hf.base_open.isOpen_range.preimage g.hom.base.hom.continuous
  have hpV : p ∈ V := ⟨x, hp.symm⟩
  obtain ⟨W, ⟨a, rfl⟩, ha, hsub⟩ := basicOpen_basis.exists_subset_of_mem_open hpV hV
  let k := affineMap (PointedMonoidLocalization.of (Submonoid.powers a)) ≫ g
  have hk : Set.range k.hom.base ⊆ Set.range f.hom.base := by
    rintro _ ⟨q, rfl⟩
    apply hsub
    rw [← principal_range a]
    exact ⟨q, rfl⟩
  let q := (principalHomeomorph a).symm ⟨p, ha⟩
  have hq : (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).hom.base q = p :=
    congrArg Subtype.val ((principalHomeomorph a).apply_symm_apply ⟨p, ha⟩)
  refine ⟨PointedCommMonCat.of (Localization (Submonoid.powers a)), liftOpen f k hk,
    inferInstance, q, ?_⟩
  apply hf.base_open.injective
  have heq := congrArg (fun h : _ ⟶ Y => h.hom.base q) (liftOpen_fac f k hk)
  change f.hom.base ((liftOpen f k hk).hom.base q) =
    g.hom.base ((affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).hom.base q) at heq
  exact heq.trans ((congrArg g.hom.base hq).trans hp)

/-- Native gluing of locally affine charts is locally affine. No affine
intersection hypothesis is needed. -/
theorem LocallyAffine.glued (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) : LocallyAffine D.toGlueData.glued := by
  intro x
  obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
  obtain ⟨A, f, hf, p, hp⟩ := hU i y
  letI := hf
  refine ⟨A, f ≫ D.toGlueData.ι i, inferInstance, p, ?_⟩
  exact congrArg (D.toGlueData.ι i).hom.base hp

/-- A pointed-monoid scheme is a native sheafed space locally admitting affine charts. -/
structure Scheme where
  toSheafedSpace : Space.{u}
  locallyAffine : LocallyAffine toSheafedSpace

namespace Scheme
instance : CoeSort Scheme.{u} (Type u) := ⟨fun X => X.toSheafedSpace⟩

/-- Scheme morphisms are sheafed-space maps whose stalk maps are local. -/
@[ext] structure Hom (X Y : Scheme.{u}) where
  toHom : X.toSheafedSpace ⟶ Y.toSheafedSpace
  isLocal : IsLocal toHom

instance : Category Scheme.{u} where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.toSheafedSpace, isLocal_id _⟩
  comp f g := ⟨f.toHom ≫ g.toHom, isLocal_comp f.isLocal g.isLocal⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The faithful functor retaining the native sheafed-space construction. -/
def forget : Scheme.{u} ⥤ Space.{u} where
  obj X := X.toSheafedSpace
  map f := f.toHom

instance : forget.Faithful where
  map_injective h := Hom.ext h

/-- A native sheafed-space isomorphism induces an intrinsic scheme isomorphism. -/
def isoOfSheafedSpaceIso {X Y : Scheme.{u}}
    (e : X.toSheafedSpace ≅ Y.toSheafedSpace) : X ≅ Y where
  hom := ⟨e.hom, isLocal_of_openImmersion _⟩
  inv := ⟨e.inv, isLocal_of_openImmersion _⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Affine spectra are schemes, including the empty spectrum of the trivial monoid. -/
def affine (A : PointedCommMonCat.{u}) : Scheme where
  toSheafedSpace := sheafedSpace A
  locallyAffine x := ⟨A, 𝟙 _, inferInstance, x, rfl⟩

/-- Restrict a scheme to any open subset, retaining the native restricted sheaf. -/
def restrict (X : Scheme.{u}) (U : Opens X) : Scheme where
  toSheafedSpace := X.toSheafedSpace.restrict U.isOpenEmbedding
  locallyAffine := LocallyAffine.of_openImmersion (X.toSheafedSpace.ofRestrict U.isOpenEmbedding)
    X.locallyAffine

/-- The open-subscheme inclusion is a scheme morphism. -/
def ofRestrict (X : Scheme.{u}) (U : Opens X) : X.restrict U ⟶ X :=
  ⟨X.toSheafedSpace.ofRestrict U.isOpenEmbedding, isLocal_of_openImmersion _⟩

instance ofRestrict_isOpenImmersion (X : Scheme.{u}) (U : Opens X) :
    SheafedSpace.IsOpenImmersion (X.ofRestrict U).toHom := by
  change SheafedSpace.IsOpenImmersion (X.toSheafedSpace.ofRestrict U.isOpenEmbedding)
  infer_instance

/-- Restriction to the whole space recovers the original scheme. -/
def restrictTopIso (X : Scheme.{u}) : X.restrict ⊤ ≅ X :=
  isoOfSheafedSpaceIso X.toSheafedSpace.restrictTopIso

/-- An affine pointed map is a morphism in the intrinsic scheme category. -/
def affineMap {A B : PointedCommMonCat.{u}} (f : A ⟶ B) : affine B ⟶ affine A :=
  ⟨PointedMonoidSheaf.affineMap f, fun q => affineMap_stalk_isLocalHom f q⟩

/-- The affine spectrum functor includes all pointed monoid maps. -/
def spec : PointedCommMonCat.{u}ᵒᵖ ⥤ Scheme.{u} where
  obj A := affine A.unop
  map f := affineMap f.unop
  map_id A := Hom.ext PointedMonoidSheaf.affineMap_id
  map_comp f g := Hom.ext (PointedMonoidSheaf.affineMap_comp g.unop f.unop)

/-- Affine Hom recovery in the intrinsic scheme category. -/
def affineHomEquiv (A B : PointedCommMonCat.{u}) : (A ⟶ B) ≃ (affine B ⟶ affine A) where
  toFun := affineMap
  invFun f := globalMap f.toHom
  left_inv := globalMap_affineMap
  right_inv f := Hom.ext (affineMap_globalMap f.toHom f.isLocal)

/-- Schemes have nontrivial stalks at every point; the empty affine is allowed. -/
instance stalk_nontrivial (X : Scheme.{u}) (x : X) : Nontrivial (X.toSheafedSpace.presheaf.stalk x) := by
  obtain ⟨A, f, hf, p, rfl⟩ := X.locallyAffine x
  letI := hf
  letI : Nontrivial (Prime.Localization p) :=
    (Localization.monoidOf p.complement).nontrivial (not_not_intro p.zero_mem')
  letI : Nontrivial ((sheafedSpace A).presheaf.stalk p) :=
    (stalkEquiv A p).symm.injective.nontrivial
  exact (ConcreteCategory.bijective_of_isIso (inv (f.hom.stalkMap p))).injective.nontrivial

/-- Actual native sheafed-space gluing, equipped with its proved locally affine structure. -/
def glue (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) : Scheme where
  toSheafedSpace := D.toGlueData.glued
  locallyAffine := LocallyAffine.glued D hU

/-- The native gluing chart maps are intrinsic scheme maps. -/
def glueι (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i : D.J) :
    (⟨D.U i, hU i⟩ : Scheme) ⟶ glue D hU :=
  ⟨D.toGlueData.ι i, isLocal_of_openImmersion _⟩

/-- Every point of the glued scheme lies in a chart. -/
theorem glueι_jointly_surjective (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (x : glue D hU) :
    ∃ (i : D.J) (y : D.U i), (glueι D hU i).toHom.hom.base y = x :=
  D.ι_jointly_surjective x

/-- Glue compatible scheme morphisms using the native sheafed-space colimit.
Locality descends along the jointly surjective chart family. -/
def glueDesc (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) {X : Scheme.{u}}
    (f : ∀ i, (⟨D.U i, hU i⟩ : Scheme) ⟶ X)
    (h : ∀ i j, D.f i j ≫ (f i).toHom = D.t i j ≫ D.f j i ≫ (f j).toHom) :
    glue D hU ⟶ X where
  toHom := Multicoequalizer.desc D.toGlueData.diagram X.toSheafedSpace
    (fun i => (f i).toHom) (fun ij => h ij.1 ij.2)
  isLocal := by
    apply isLocal_of_cover _ D.U D.toGlueData.ι D.ι_jointly_surjective
    intro i
    have heq := Multicoequalizer.π_desc D.toGlueData.diagram X.toSheafedSpace
      (fun i => (f i).toHom) (fun ij => h ij.1 ij.2) i
    change IsLocal (Multicoequalizer.π D.toGlueData.diagram i ≫ _)
    rw [heq]
    exact (f i).isLocal

@[simp] theorem glueι_desc (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) {X : Scheme.{u}}
    (f : ∀ i, (⟨D.U i, hU i⟩ : Scheme) ⟶ X)
    (h : ∀ i j, D.f i j ≫ (f i).toHom = D.t i j ≫ D.f j i ≫ (f j).toHom) (i : D.J) :
    glueι D hU i ≫ glueDesc D hU f h = f i :=
  Hom.ext (Multicoequalizer.π_desc D.toGlueData.diagram X.toSheafedSpace
    (fun i => (f i).toHom) (fun ij => h ij.1 ij.2) i)

/-- The chart equations uniquely determine a map out of the glued scheme. -/
theorem glue_hom_ext (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) {X : Scheme.{u}} (f g : glue D hU ⟶ X)
    (h : ∀ i, glueι D hU i ≫ f = glueι D hU i ≫ g) : f = g := by
  apply Hom.ext
  apply Multicoequalizer.hom_ext D.toGlueData.diagram
  intro i
  exact congrArg Hom.toHom (h i)

/-- Each supplied gluing overlap is itself a scheme, even when nonaffine. -/
def glueOverlap (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i j : D.J) : Scheme :=
  ⟨D.V (i, j), LocallyAffine.of_openImmersion (D.f i j) (hU i)⟩

/-- The left overlap inclusion. -/
def glueOverlapLeft (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i j : D.J) :
    glueOverlap D hU i j ⟶ (⟨D.U i, hU i⟩ : Scheme) :=
  ⟨D.f i j, isLocal_of_openImmersion _⟩

/-- The right overlap inclusion after the transition isomorphism. -/
def glueOverlapRight (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i j : D.J) :
    glueOverlap D hU i j ⟶ (⟨D.U j, hU j⟩ : Scheme) :=
  ⟨D.t i j ≫ D.f j i, isLocal_of_openImmersion _⟩

/-- The supplied overlap is the intersection cone of its two scheme charts. -/
def gluePullbackCone (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i j : D.J) :
    PullbackCone (glueι D hU i) (glueι D hU j) :=
  PullbackCone.mk (glueOverlapLeft D hU i j) (glueOverlapRight D hU i j)
    (Hom.ext (by
      change D.f i j ≫ D.toGlueData.ι i = (D.t i j ≫ D.f j i) ≫ D.toGlueData.ι j
      exact (D.toGlueData.glue_condition i j).symm.trans (Category.assoc _ _ _).symm))

/-- Gluing overlaps satisfy the pullback universal property in the intrinsic
scheme category, including the locality of the induced lift. -/
def gluePullbackIsLimit (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, LocallyAffine (D.U i)) (i j : D.J) :
    IsLimit (gluePullbackCone D hU i j) := by
  apply PullbackCone.isLimitAux'
  intro s
  let ns : PullbackCone (D.toGlueData.ι i) (D.toGlueData.ι j) :=
    PullbackCone.mk s.fst.toHom s.snd.toHom (congrArg Hom.toHom s.condition)
  let hl := D.vPullbackConeIsLimit i j
  let l := hl.lift ns
  have hleft : l ≫ D.f i j = s.fst.toHom := hl.fac ns WalkingCospan.left
  have hright : l ≫ (D.t i j ≫ D.f j i) = s.snd.toHom := hl.fac ns WalkingCospan.right
  have hlocal : IsLocal l := isLocal_of_comp_open l (D.f i j) (hleft.symm ▸ s.fst.isLocal)
  let m : s.pt ⟶ glueOverlap D hU i j := ⟨l, hlocal⟩
  refine ⟨m, Hom.ext hleft, Hom.ext hright, ?_⟩
  intro n hn₁ hn₂
  apply Hom.ext
  apply PullbackCone.IsLimit.hom_ext hl
  · exact (congrArg Hom.toHom hn₁).trans hleft.symm
  · exact (congrArg Hom.toHom hn₂).trans hright.symm

/-- A topological obstruction to affineness: a nonempty affine monoid scheme
cannot be covered by proper open subsets. -/
theorem not_affine_of_proper_open_cover (X : Scheme.{u}) [Nonempty X]
    {ι : Type u} (U : ι → Opens X) (hproper : ∀ i, U i ≠ ⊤)
    (hcover : ∀ x : X, ∃ i, x ∈ U i) (A : PointedCommMonCat.{u}) :
    ¬ Nonempty (X ≅ affine A) := by
  rintro ⟨e⟩
  let h : X ≃ₜ Prime A := TopCat.homeoOfIso
    ((forget ⋙ SheafedSpace.forget PointedCommMonCat).mapIso e)
  let p := h (Classical.choice (inferInstance : Nonempty X))
  letI : Nontrivial A := ⟨⟨0, 1, fun heq => p.one_not_mem' (heq ▸ p.zero_mem')⟩⟩
  obtain ⟨i, hi⟩ := hcover (h.symm closedPoint)
  have hopen : IsOpen (h.symm ⁻¹' (U i : Set X)) := (U i).isOpen.preimage h.symm.continuous
  have hall : h.symm ⁻¹' (U i : Set X) = Set.univ :=
    open_eq_univ_of_closedPoint_mem hopen hi
  apply hproper i
  apply SetLike.coe_injective
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have hx := Set.eq_univ_iff_forall.mp hall (h x)
  simpa using hx

end Scheme

namespace Double
variable (X U : Space.{u}) (j : U ⟶ X) [SheafedSpace.IsOpenImmersion j]
/-- The diagonal overlaps are whole charts; the off-diagonal overlaps are the chosen open. -/
def overlap : Bool → Bool → Space.{u}
  | false, false => X
  | true, true => X
  | _, _ => U
/-- Inclusions of the overlap matrix into either copy. -/
def arrow (a b : Bool) : overlap X U a b ⟶ X := by
  cases a <;> cases b
  · exact 𝟙 _
  · exact j
  · exact j
  · exact 𝟙 _
instance (a b : Bool) : SheafedSpace.IsOpenImmersion (arrow X U j a b) := by
  cases a <;> cases b <;> dsimp [arrow, overlap] <;> infer_instance
instance (a b c : Bool) : HasPullback (arrow X U j a b) (arrow X U j a c) := by
  cases a <;> cases b <;> cases c <;> dsimp [arrow, overlap] <;> infer_instance
/-- Identify the two copies of the chosen overlap. -/
def trans (a b : Bool) : overlap X U a b ⟶ overlap X U b a := by
  cases a <;> cases b <;> exact 𝟙 _
/-- Canonical pullback maps for all eight triple intersections. -/
def triple (a b c : Bool) :
    pullback (arrow X U j a b) (arrow X U j a c) ⟶
      pullback (arrow X U j b c) (arrow X U j b a) := by
  cases a <;> cases b <;> cases c <;> dsimp [arrow, overlap]
  · exact 𝟙 _
  · exact (pullbackSymmetry (𝟙 X) j).hom
  · exact pullback.lift (pullback.fst j (𝟙 X)) (pullback.fst j (𝟙 X)) rfl
  · exact pullback.lift (pullback.fst j j ≫ j) (pullback.snd j j) (by simp [pullback.condition])
  · exact pullback.lift (pullback.fst j j ≫ j) (pullback.snd j j) (by simp [pullback.condition])
  · exact pullback.lift (pullback.fst j (𝟙 X)) (pullback.fst j (𝟙 X)) rfl
  · exact (pullbackSymmetry (𝟙 X) j).hom
  · exact 𝟙 _
/-- Native gluing data for two copies identified along an arbitrary open immersion. -/
def data : SheafedSpace.GlueData PointedMonoidAlgebra.PointedCommMonCat.{u} where
  J := ULift.{u} Bool
  U _ := X
  V ab := overlap X U ab.1.down ab.2.down
  f a b := arrow X U j a.down b.down
  f_id a := by rcases a with ⟨a⟩; cases a <;> dsimp [arrow, overlap] <;> infer_instance
  t a b := trans X U a.down b.down
  t_id a := by rcases a with ⟨a⟩; cases a <;> rfl
  t' a b c := triple X U j a.down b.down c.down
  t_fac a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;>
      simp [triple, arrow, overlap, trans, fst_eq_snd_of_mono_eq]
  cocycle a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;>
      apply pullback.hom_ext <;>
      simp [triple, arrow, overlap, Category.assoc, fst_eq_snd_of_mono_eq, pullback.condition]
  f_open := by infer_instance

end Double

namespace Scheme
/-- The native overlap data for doubling a scheme along an arbitrary open. -/
def doubleData (X : Scheme.{u}) (U : Opens X) : SheafedSpace.GlueData PointedCommMonCat.{u} :=
  Double.data X.toSheafedSpace (X.restrict U).toSheafedSpace (X.ofRestrict U).toHom

/-- Double a scheme along any open subset, without requiring that open to be affine. -/
def double (X : Scheme.{u}) (U : Opens X) : Scheme :=
  glue (X.doubleData U)
    (fun _ => X.locallyAffine)

/-- Either chart inclusion into the double. -/
def doubleι (X : Scheme.{u}) (U : Opens X) (b : Bool) : X ⟶ X.double U :=
  glueι (X.doubleData U)
    (fun _ => X.locallyAffine) ⟨b⟩

/-- The two inclusions agree on the chosen open overlap. -/
theorem double_overlap (X : Scheme.{u}) (U : Opens X) :
    X.ofRestrict U ≫ X.doubleι U false = X.ofRestrict U ≫ X.doubleι U true := by
  apply Hom.ext
  have h := CategoryTheory.GlueData.glue_condition
    (Double.data X.toSheafedSpace (X.restrict U).toSheafedSpace (X.ofRestrict U).toHom).toGlueData
    ⟨false⟩ ⟨true⟩
  change (𝟙 (X.restrict U).toSheafedSpace ≫ (X.ofRestrict U).toHom ≫
    (X.doubleι U true).toHom) = (X.ofRestrict U).toHom ≫ (X.doubleι U false).toHom at h
  exact (Category.id_comp _).symm.trans h |>.symm

end Scheme

end PointedMonoidScheme
