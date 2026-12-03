import Applications.Geometry.BandMorphisms

/-! # Affine recovery for band geometry

The intrinsic stalk null relation is compared with the existing prime
localization relation in both directions.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open Applications.Matroid.Coefficients
universe u v
namespace BandScheme
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- The unchanged native stalk equivalence, with the two band carriers exposed. -/
def stalkEquiv (p : Prime B) :
    BandSpace.Stalk (BandSpace.affineEnrichment B) p ≃* BandLocalization.Carrier p.complement :=
  PointedMonoidSheaf.stalkEquiv B p

/-- Intrinsic stalk nullity is precisely prime-localization nullity. -/
theorem stalk_null_iff (p : Prime B)
    (s : Multiset (BandSpace.Stalk (BandSpace.affineEnrichment B) p)) :
    IsNull s ↔ IsNull (s.map (stalkEquiv B p)) := by
  let E := BandSpace.affineEnrichment B
  obtain ⟨U,hU,t,rfl⟩ := BandSpace.exists_multiset_germ (X := sheafedSpace B) p s
  have he : (t.map (BandSpace.germ E U p hU)).map (stalkEquiv B p) =
      t.map (fun a => (a.val ⟨p,hU⟩ : BandLocalization.Carrier p.complement)) := by
    rw [Multiset.map_map]
    congr 1
    funext a
    exact PointedMonoidSheaf.stalkEquiv_germ B U p hU a
  change IsNull (t.map (BandSpace.germ E U p hU)) ↔ _
  erw [he]
  constructor
  · intro h
    obtain ⟨W,hW,i,ht⟩ := (BandSpace.null_germs_iff E p U hU t).mp h
    have hp := ht ⟨p,hW⟩
    erw [Multiset.map_map] at hp
    exact hp
  · intro h
    obtain ⟨W,hW,i,ht⟩ := BandSheaf.finite_null_neighborhood_restrict t p hU h
    exact (BandSpace.null_germs_iff E p U hU t).mpr ⟨W,hW,i,ht⟩

/-- Stalk recovery is a band isomorphism, including null reflection. -/
def stalkIso (p : Prime B) :
    BandCat.of (BandSpace.Stalk (BandSpace.affineEnrichment B) p) ≅
      BandCat.of (BandLocalization.Carrier p.complement) :=
  BandCat.isoOfMulEquiv (stalkEquiv B p) (fun s => (stalk_null_iff B p s).mp)
    (fun s h => (stalk_null_iff B p (s.map (stalkEquiv B p).symm)).mpr (by
      simpa only [Multiset.map_map, Function.comp_def, MulEquiv.apply_symm_apply,
        Multiset.map_id'] using h))

/-- In a trivial band every finite sum is null, including on empty opens. -/
theorem null_of_subsingleton {C : Type v} [CommMonoidWithZero C] [NullRelation C]
    [Band C] [Subsingleton C] (s : Multiset C) : IsNull s := by
  induction s using Multiset.induction_on with
  | empty => exact null_empty
  | cons a s ih => simpa only [Subsingleton.elim a 0, null_zero_cons] using ih

/-- Principal recovery preserves null sums, using evaluation at the closed
localization point in the nontrivial branch. -/
theorem principal_map_null (a : B) (s : Multiset (Sections B (principalOpen B a)))
    (hs : IsNull s) :
    @IsNull (BandLocalization.Carrier (Submonoid.powers a)) inferInstance
      (s.map (principalEquiv B a)) := by
  classical
  by_cases h : Nontrivial (Localization (Submonoid.powers a))
  · let := h
    let p := localizationClosedPoint (Submonoid.powers a)
    have hp : p ∈ principalOpen B a := localizationClosedPoint_mem_principal a
    have hn := hs ⟨p,hp⟩
    have hf := BandLocalization.lift_preserves_null p.complement
      (C := BandLocalization.Carrier (Submonoid.powers a))
      (localizationClosedEquiv (Submonoid.powers a)).toMonoidWithZeroHom
      (BandLocalization.unit (Submonoid.powers a))
      (localizationClosedEquiv_of (Submonoid.powers a)) hn
    change @IsNull (BandLocalization.Carrier (Submonoid.powers a)) inferInstance ((s.map (fun z => z.val ⟨p,hp⟩)).map
      (localizationClosedEquiv (Submonoid.powers a))) at hf
    erw [Multiset.map_map] at hf
    rw [principalEquiv, dite_eq_left h]
    exact hf
  · let : Subsingleton (BandLocalization.Carrier (Submonoid.powers a)) :=
      not_nontrivial_iff_subsingleton.mp h
    exact null_of_subsingleton _

/-- The inverse principal equivalence is the null-preserving localization lift. -/
theorem principal_symm_map_null (a : B)
    (s : Multiset (BandLocalization.Carrier (Submonoid.powers a))) (hs : IsNull s) :
    IsNull (s.map (principalEquiv B a).symm) :=
  BandLocalization.lift_preserves_null (Submonoid.powers a)
    (principalEquiv B a).symm.toMonoidWithZeroHom
    (BandSheaf.constant (principalOpen B a))
    (fun b => (principalEquiv B a).symm_apply_eq.mpr (principalEquiv_sectionOf B a b).symm) hs

/-- Principal recovery, including trivial localizations, is an isomorphism of bands. -/
def principalIso (a : B) :
    BandCat.of (Sections B (principalOpen B a)) ≅
      BandCat.of (BandLocalization.Carrier (Submonoid.powers a)) :=
  BandCat.isoOfMulEquiv (principalEquiv B a) (principal_map_null B a)
    (principal_symm_map_null B a)

/-- Equal open domains have the canonical band isomorphism of sections. -/
def sectionsCongrIso {U V : Opens (space B)} (h : U = V) :
    BandCat.of (Sections B U) ≅ BandCat.of (Sections B V) := by
  subst V
  exact Iso.refl _

@[simp] theorem sectionsCongrIso_apply {U V : Opens (space B)} (h : U = V)
    (s : Sections B U) : (sectionsCongrIso B h).hom s = sectionsCongr B h s := by
  subst V
  rfl

/-- Inverting one recovers the band, with both null-preservation directions. -/
def powersOneIso : BandCat.of (BandLocalization.Carrier (Submonoid.powers (1 : B))) ≅
    BandCat.of B :=
  BandCat.isoOfMulEquiv (powersOneEquiv B)
    (fun _ h => BandLocalization.lift_preserves_null (Submonoid.powers (1 : B))
      (powersOneEquiv B).toMonoidWithZeroHom (Hom.id B) (powersOneEquiv_of B) h)
    (fun _ h => BandLocalization.null_of (Submonoid.powers (1 : B)) h)

/-- Global sections recover the band without transporting their null relation. -/
def globalIso : BandCat.of (Sections B ⊤) ≅ BandCat.of B :=
  sectionsCongrIso B (principalOpen_one B).symm ≪≫ principalIso B 1 ≪≫ powersOneIso B

@[simp] theorem globalIso_apply (s : Sections B ⊤) :
    (globalIso B).hom s = globalEquiv B s := by
  change powersOneEquiv B (principalEquiv B 1
    ((sectionsCongrIso B (principalOpen_one B).symm).hom s)) = _
  rw [sectionsCongrIso_apply]
  rfl

/-- Restriction in recovered coordinates is an actual band hom. -/
def principalRestrictionHom (a b : B) (h : principalOpen B b ≤ principalOpen B a) :
    Hom (BandLocalization.Carrier (Submonoid.powers a))
      (BandLocalization.Carrier (Submonoid.powers b)) :=
  (principalIso B b).hom.comp
    ((BandSheaf.restriction (homOfLE h)).comp (principalIso B a).inv)

@[simp] theorem principalRestrictionHom_of (a b c : B)
    (h : principalOpen B b ≤ principalOpen B a) :
    principalRestrictionHom B a b h (BandLocalization.of (Submonoid.powers a) c) =
      BandLocalization.of (Submonoid.powers b) c :=
  principalRestriction_of B a b c h

/-- Equal presentations of a principal open give band-isomorphic localizations. -/
def principalPresentationIso (a b : B) (h : principalOpen B a = principalOpen B b) :
    BandCat.of (BandLocalization.Carrier (Submonoid.powers a)) ≅
      BandCat.of (BandLocalization.Carrier (Submonoid.powers b)) :=
  (principalIso B a).symm ≪≫ sectionsCongrIso B h ≪≫ principalIso B b

/-- The affine locally banded space uses the existing native monoid spectrum. -/
def affine : BandSpace.Space.{u} :=
  ⟨sheafedSpace B, BandSpace.affineEnrichment B⟩

section Maps
variable {B} {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

/-- Prime localization maps preserve nullity for independently sized coefficients. -/
def primeMapHom (f : Hom B C) (q : Prime C) :
    Hom (BandLocalization.Carrier (comap f.toMonoidWithZeroHom q).complement)
      (BandLocalization.Carrier q.complement) where
  __ := primeMap f.toMonoidWithZeroHom q
  map_null h := BandLocalization.lift_preserves_null _ (C := BandLocalization.Carrier q.complement)
    (primeMap f.toMonoidWithZeroHom q) ((BandLocalization.unit q.complement).comp f)
    (primeMap_of f.toMonoidWithZeroHom q) h
end Maps

section GeometricMaps
variable {B} {C D : Type u} [CommMonoidWithZero C] [NullRelation C] [Band C]
    [CommMonoidWithZero D] [NullRelation D] [Band D]

/-- Pullback of locally fractional sections is a band Hom, with no coordinate
nonvanishing hypothesis beyond the prime-localization denominators. -/
def sectionMapHom (f : Hom B C) (U : Opens (space B)) :
    Hom (Sections B U) (Sections C ((Opens.map (spectrumMap f.toMonoidWithZeroHom)).obj U)) where
  __ := sectionMap f.toMonoidWithZeroHom U
  map_null := by
    intro s hs q
    have h := (primeMapHom f q.val).map_null (hs ⟨comap f.toMonoidWithZeroHom q.val,q.property⟩)
    erw [Multiset.map_map] at h ⊢
    exact h

/-- Contravariant Spec acts by actual sheaf morphisms and their native local stalk maps. -/
def specMap (f : Hom B C) : affine C ⟶ affine B where
  hom := PointedMonoidSheaf.affineMap f.toMonoidWithZeroHom
  map_null U {_s} h := (sectionMapHom f U).map_null h
  isLocal q := affineMap_stalk_isLocalHom f.toMonoidWithZeroHom q

/-- Recover coefficients from the intrinsic map on global sections. -/
def globalHom (F : affine C ⟶ affine B) : Hom B C :=
  (globalIso C).hom.comp ((F.toMap.app ⊤).comp (BandSheaf.constant ⊤))

theorem globalHom_toMonoid (F : affine C ⟶ affine B) :
    (globalHom F).toMonoidWithZeroHom = PointedMonoidSheaf.globalMap F.hom := by
  apply MonoidWithZeroHom.ext
  intro a
  exact globalIso_apply C _

/-- Global recovery and intrinsic Spec maps are mutually inverse on coefficients. -/
@[simp] theorem globalHom_specMap (f : Hom B C) : globalHom (specMap f) = f := by
  apply Hom.ext
  intro a
  have h := congrArg (fun g => g a) (globalHom_toMonoid (specMap f))
  exact h.trans (congrArg (fun g => g a) (globalMap_affineMap f.toMonoidWithZeroHom))

/-- Every intrinsic affine local map is induced by its recovered band Hom. -/
@[simp] theorem specMap_globalHom (F : affine C ⟶ affine B) : specMap (globalHom F) = F := by
  apply BandSpace.Hom.ext
  change PointedMonoidSheaf.affineMap (globalHom F).toMonoidWithZeroHom = F.hom
  rw [globalHom_toMonoid]
  exact affineMap_globalMap F.hom F.isLocal

/-- Intrinsic affine maps are naturally the contravariant band Homs. -/
def affineHomEquiv : Hom B C ≃ (affine C ⟶ affine B) where
  toFun := specMap
  invFun := globalHom
  left_inv := globalHom_specMap
  right_inv := specMap_globalHom

@[simp] theorem specMap_id : specMap (Hom.id B) = 𝟙 (affine B) :=
  BandSpace.Hom.ext PointedMonoidSheaf.affineMap_id

@[simp] theorem specMap_comp (f : Hom B C) (g : Hom C D) :
    specMap (g.comp f) = specMap g ≫ specMap f :=
  BandSpace.Hom.ext (PointedMonoidSheaf.affineMap_comp f.toMonoidWithZeroHom g.toMonoidWithZeroHom)

/-- Affine recovery commutes with composition of intrinsic geometric maps. -/
@[simp] theorem globalHom_comp (f : affine C ⟶ affine B) (g : affine D ⟶ affine C) :
    globalHom (g ≫ f) = (globalHom g).comp (globalHom f) := by
  apply affineHomEquiv.injective
  change specMap _ = specMap _
  rw [specMap_comp, specMap_globalHom, specMap_globalHom, specMap_globalHom]

/-- Native stalk maps agree with the null-preserving prime localization maps. -/
theorem specMap_stalk (f : Hom B C) (q : Prime C)
    (x : BandSpace.Stalk (BandSpace.affineEnrichment B) (comap f.toMonoidWithZeroHom q)) :
    stalkEquiv C q ((specMap f).toMap.stalkMap q x) =
      primeMapHom f q (stalkEquiv B (comap f.toMonoidWithZeroHom q) x) :=
  PointedMonoidSheaf.affineMap_stalk f.toMonoidWithZeroHom q x

end GeometricMaps

/-- Spec as a contravariant functor, with the intrinsic Hom equivalence above. -/
def spec : BandCat.{u}ᵒᵖ ⥤ BandSpace.Space.{u} where
  obj B := affine B.unop
  map f := specMap f.unop
  map_id _ := specMap_id
  map_comp f g := specMap_comp g.unop f.unop

end BandScheme
