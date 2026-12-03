import Applications.Geometry.BandStalk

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

end BandScheme
