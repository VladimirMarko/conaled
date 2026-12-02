import Applications.Geometry.PointedMonoidScheme
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Geometric contracted-ring extension

Ring primes contract to pointed-monoid primes. Their inverse images of principal
opens give the ordinary principal opens used to extend affine charts and their
open intersections.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open AlgebraicGeometry
universe u
namespace PointedMonoidBaseExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (A : Type u) [CommMonoidWithZero A]

/-- Contract a prime ideal of the contracted ring along the universal pointed map. -/
def contraction (q : PrimeSpectrum (Extension A)) : PointedMonoidSpectrum.Prime A where
  carrier := {a | unit A a ∈ q.asIdeal}
  zero_mem' := by simp
  mul_mem' a b hb := by
    change unit A (a * b) ∈ q.asIdeal
    rw [map_mul]
    exact q.asIdeal.mul_mem_left (unit A a) hb
  one_not_mem' := by simpa using q.isPrime.one_notMem
  prime' a b h := by
    change unit A (a * b) ∈ q.asIdeal at h
    rw [map_mul] at h
    exact q.isPrime.mem_or_mem h

@[simp] theorem mem_contraction (q : PrimeSpectrum (Extension A)) (a : A) :
    a ∈ contraction A q ↔ unit A a ∈ q.asIdeal := Iff.rfl

/-- The inverse image of a monoid principal open is the ring principal open. -/
@[simp] theorem contraction_preimage_basicOpen (a : A) :
    contraction A ⁻¹' PointedMonoidSpectrum.basicOpen a =
      (PrimeSpectrum.basicOpen (unit A a) : Set (PrimeSpectrum (Extension A))) := rfl

theorem continuous_contraction : Continuous (contraction A) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact (PrimeSpectrum.basicOpen (unit A a)).isOpen

/-- Integral extension of an affine pointed monoid scheme. -/
def affine : AlgebraicGeometry.Scheme.{u} := Spec (CommRingCat.of (Extension A))

/-- Contraction as a continuous map of the underlying affine spaces. -/
def contractionMap : (affine A).toTopCat ⟶ PointedMonoidSheaf.space A :=
  TopCat.ofHom ⟨contraction A, continuous_contraction A⟩

/-- Extension of an arbitrary affine open, formed as the actual open subscheme
of the extended affine chart. -/
def openExtension (U : Opens (PointedMonoidSheaf.space A)) : (affine A).Opens :=
  (Opens.map (contractionMap A)).obj U

@[simp] theorem openExtension_principal (a : A) :
    openExtension A (principalOpen A a) = PrimeSpectrum.basicOpen (unit A a) := rfl

variable {A} {B : Type u} [CommMonoidWithZero B]
/-- The ordinary affine map induced by a pointed monoid map. -/
def affineMap (f : A →*₀ B) : affine B ⟶ affine A :=
  Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map f))

/-- The prime-contraction maps commute with every pointed map, including maps
that kill nonzero elements. -/
theorem contraction_natural (f : A →*₀ B) (q : PrimeSpectrum (Extension B)) :
    contraction A (PrimeSpectrum.comap (PointedMonoidAlgebra.map f) q) =
      PointedMonoidSpectrum.comap f (contraction B q) := by
  apply SetLike.coe_injective
  ext a
  change PointedMonoidAlgebra.map f (unit A a) ∈ q.asIdeal ↔ unit B (f a) ∈ q.asIdeal
  rw [map_unit]

@[simp] theorem affineMap_id : affineMap (MonoidWithZeroHom.id A) = 𝟙 (affine A) := by
  unfold affineMap
  rw [PointedMonoidAlgebra.map_id]
  exact Spec.map_id _

@[simp] theorem affineMap_comp {C : Type u} [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) : affineMap (g.comp f) = affineMap g ≫ affineMap f := by
  unfold affineMap
  rw [PointedMonoidAlgebra.map_comp]
  exact Spec.map_comp (CommRingCat.ofHom (PointedMonoidAlgebra.map f))
    (CommRingCat.ofHom (PointedMonoidAlgebra.map g))

/-- The affine ring-extension functor, retaining the already proved algebraic adjunction. -/
def affineFunctor : PointedCommMonCat.{u}ᵒᵖ ⥤ AlgebraicGeometry.Scheme.{u} :=
  extensionFunctor.op ⋙ AlgebraicGeometry.Scheme.Spec

/-- The natural algebra structure on extension after monoid localization. -/
instance localizationAlgebra (S : Submonoid A) :
    Algebra (Extension A) (Extension (Localization S)) :=
  (PointedMonoidAlgebra.map (PointedMonoidLocalization.of S)).toAlgebra

/-- The ring-localization comparison commutes with the original contracted ring. -/
theorem ringEquiv_map (S : Submonoid A) (r : Extension A) :
    PointedMonoidLocalization.ringEquiv S
      (PointedMonoidAlgebra.map (PointedMonoidLocalization.of S) r) =
      algebraMap (Extension A) (PointedMonoidLocalization.RingLocalization S) r := by
  have h : (PointedMonoidLocalization.ringEquiv S).toRingHom.comp
      (PointedMonoidAlgebra.map (PointedMonoidLocalization.of S)) =
      algebraMap (Extension A) (PointedMonoidLocalization.RingLocalization S) := by
    apply PointedMonoidAlgebra.hom_ext (M := A) (R := PointedMonoidLocalization.RingLocalization S)
    intro a
    change PointedMonoidLocalization.ringEquiv S
      (PointedMonoidAlgebra.map (PointedMonoidLocalization.of S) (unit A a)) = _
    rw [map_unit]
    exact PointedMonoidLocalization.extensionToLocalization_unit_of S a
  exact congrArg (fun h => h r) h

/-- The previously proved ring equivalence is an equivalence of algebras over
the original contracted ring. -/
def localizationAlgEquiv (S : Submonoid A) :
    Extension (Localization S) ≃ₐ[Extension A] PointedMonoidLocalization.RingLocalization S :=
  { PointedMonoidLocalization.ringEquiv S with commutes' := ringEquiv_map S }

/-- Contracted extension after localization satisfies the native ring-localization predicate. -/
instance extensionIsLocalization (S : Submonoid A) :
    IsLocalization (PointedMonoidLocalization.ringDenominators S) (Extension (Localization S)) :=
  IsLocalization.isLocalization_of_algEquiv
    (S := PointedMonoidLocalization.RingLocalization S)
    (P := Extension (Localization S)) _ (localizationAlgEquiv S).symm

instance extensionIsLocalizationAway (a : A) :
    IsLocalization.Away (unit A a) (Extension (Localization (Submonoid.powers a))) := by
  have h := extensionIsLocalization (Submonoid.powers a)
  have he : PointedMonoidLocalization.ringDenominators (Submonoid.powers a) =
      Submonoid.powers (unit A a) := Submonoid.map_powers (unit A).toMonoidHom a
  change IsLocalization (Submonoid.powers (unit A a)) (Extension (Localization (Submonoid.powers a)))
  exact he ▸ h

/-- Principal affine open immersions extend to ordinary scheme open immersions. -/
instance principal_isOpenImmersion (a : A) :
    AlgebraicGeometry.IsOpenImmersion (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization (unit A a)

/-- The image of an extended principal chart is exactly the contracted-ring principal open. -/
theorem principal_opensRange (a : A) :
    (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).opensRange =
      PrimeSpectrum.basicOpen (unit A a) := by
  apply SetLike.coe_injective
  exact PrimeSpectrum.localization_away_comap_range
    (Extension (Localization (Submonoid.powers a))) (unit A a)

/-- Extension commutes with inverse images of arbitrary opens on affine charts. -/
theorem openExtension_preimage (f : A →*₀ B) (U : Opens (space A)) :
    (affineMap f) ⁻¹ᵁ (openExtension A U) =
      openExtension B ((Opens.map (spectrumMap f)).obj U) := by
  apply SetLike.coe_injective
  ext q
  change contraction A (PrimeSpectrum.comap (PointedMonoidAlgebra.map f) q) ∈ U ↔
    PointedMonoidSpectrum.comap f (contraction B q) ∈ U
  rw [contraction_natural]

/-- Extend a map between arbitrary opens in affine monoid schemes. The image
condition is the usual restriction condition, not a desired comparison. -/
def openMap (f : A →*₀ B) (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U) :
    (openExtension B V).toScheme ⟶ (openExtension A U).toScheme :=
  AlgebraicGeometry.IsOpenImmersion.lift (openExtension A U).ι
    ((openExtension B V).ι ≫ affineMap f) (by
      rw [AlgebraicGeometry.Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      change contraction A (PrimeSpectrum.comap (PointedMonoidAlgebra.map f) q.val) ∈ U
      rw [contraction_natural]
      exact h q.property)

/-- Chart equations characterize the extended open map. -/
@[simp] theorem openMap_ι (f : A →*₀ B) (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U) :
    openMap f U V h ≫ (openExtension A U).ι = (openExtension B V).ι ≫ affineMap f :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

/-- The extended restriction map is unique subject to its affine chart equation. -/
theorem openMap_unique (f : A →*₀ B) (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U)
    (g : (openExtension B V).toScheme ⟶ (openExtension A U).toScheme)
    (hg : g ≫ (openExtension A U).ι = (openExtension B V).ι ≫ affineMap f) :
    g = openMap f U V h :=
  AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ _ g hg

/-- Extended principal charts recover the corresponding ordinary open subschemes. -/
def principalIso (a : A) : affine (Localization (Submonoid.powers a)) ≅
    (openExtension A (principalOpen A a)).toScheme :=
  AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq
    (affineMap (PointedMonoidLocalization.of (Submonoid.powers a)))
    (openExtension A (principalOpen A a)).ι (by
      rw [AlgebraicGeometry.Scheme.Opens.range_ι]
      exact congrArg SetLike.coe (principal_opensRange a))

@[simp] theorem principalIso_hom_ι (a : A) :
    (principalIso a).hom ≫ (openExtension A (principalOpen A a)).ι =
      affineMap (PointedMonoidLocalization.of (Submonoid.powers a)) :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

@[simp] theorem openMap_id (U : Opens (space A))
    (h : U ≤ (Opens.map (spectrumMap (MonoidWithZeroHom.id A))).obj U) :
    openMap (MonoidWithZeroHom.id A) U U h = 𝟙 _ := by
  apply (cancel_mono (openExtension A U).ι).mp
  rw [openMap_ι, affineMap_id, Category.comp_id, Category.id_comp]

/-- The ordinary restriction maps preserve composition with their chart equations. -/
theorem openMap_comp {C : Type u} [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) (U : Opens (space A)) (V : Opens (space B))
    (W : Opens (space C)) (hf : V ≤ (Opens.map (spectrumMap f)).obj U)
    (hg : W ≤ (Opens.map (spectrumMap g)).obj V)
    (hgf : W ≤ (Opens.map (spectrumMap (g.comp f))).obj U) :
    openMap g V W hg ≫ openMap f U V hf = openMap (g.comp f) U W hgf := by
  apply (cancel_mono (openExtension A U).ι).mp
  rw [Category.assoc, openMap_ι, ← Category.assoc, openMap_ι, Category.assoc,
    ← affineMap_comp, openMap_ι]

/-- Extension preserves unions of affine opens; this includes nonaffine intersections. -/
theorem openExtension_sup (U V : Opens (space A)) :
    openExtension A (U ⊔ V) = openExtension A U ⊔ openExtension A V := rfl

/-- Extension preserves intersections of affine opens. -/
theorem openExtension_inf (U V : Opens (space A)) :
    openExtension A (U ⊓ V) = openExtension A U ⊓ openExtension A V := rfl

/-- Auxiliary presentation of an open in an affine monoid scheme. It carries
only the monoid and open subset, not extension or comparison data. -/
structure OpenPresentation where
  monoid : PointedCommMonCat.{u}
  opens : Opens (space monoid)

namespace OpenPresentation
/-- The intrinsic scheme presented by an affine open. -/
def toScheme (X : OpenPresentation.{u}) : PointedMonoidScheme.Scheme.{u} :=
  (PointedMonoidScheme.Scheme.affine X.monoid).restrict X.opens

/-- Its ordinary open subscheme in the contracted-ring affine chart. -/
def ordinary (X : OpenPresentation.{u}) : AlgebraicGeometry.Scheme.{u} :=
  (openExtension X.monoid X.opens).toScheme

/-- All principal opens contained in this open, without a chosen subcover. -/
abbrev Principal (X : OpenPresentation.{u}) := {a : X.monoid // principalOpen X.monoid a ≤ X.opens}

/-- The ordinary affine chart associated with one contained principal open. -/
def principalObj (X : OpenPresentation.{u}) (a : X.Principal) : AlgebraicGeometry.Scheme.{u} :=
  affine (Localization (Submonoid.powers a.val))

/-- The principal chart inclusion into the extended arbitrary open. -/
def principalι (X : OpenPresentation.{u}) (a : X.Principal) : X.principalObj a ⟶ X.ordinary :=
  AlgebraicGeometry.IsOpenImmersion.lift (openExtension X.monoid X.opens).ι
    (affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val))) (by
      rintro _ ⟨q, rfl⟩
      refine ⟨⟨affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) q, ?_⟩, rfl⟩
      change contraction X.monoid
        (PrimeSpectrum.comap (PointedMonoidAlgebra.map
          (PointedMonoidLocalization.of (Submonoid.powers a.val))) q) ∈ X.opens
      rw [contraction_natural]
      exact a.property ((principalHomeomorph a.val)
        (contraction (Localization (Submonoid.powers a.val)) q)).property)

@[simp] theorem principalι_ι (X : OpenPresentation.{u}) (a : X.Principal) :
    X.principalι a ≫ (openExtension X.monoid X.opens).ι =
      affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

instance principalι_isOpenImmersion (X : OpenPresentation.{u}) (a : X.Principal) :
    AlgebraicGeometry.IsOpenImmersion (X.principalι a) := by
  have : AlgebraicGeometry.IsOpenImmersion
      (X.principalι a ≫ (openExtension X.monoid X.opens).ι) := by
    rw [principalι_ι]
    infer_instance
  exact AlgebraicGeometry.IsOpenImmersion.of_comp _ (openExtension X.monoid X.opens).ι

/-- The canonical principal charts cover the extended open. -/
theorem principal_jointly_surjective (X : OpenPresentation.{u}) (q : X.ordinary) :
    ∃ (a : X.Principal) (r : X.principalObj a), X.principalι a r = q := by
  have hq : contraction X.monoid q.val ∈ X.opens := q.property
  obtain ⟨W, ⟨a, rfl⟩, ha, hsub⟩ := basicOpen_basis.exists_subset_of_mem_open hq X.opens.isOpen
  let b : X.Principal := ⟨a, hsub⟩
  have hrange : q.val ∈ Set.range (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))) := by
    change q.val ∈ (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).opensRange
    rw [principal_opensRange]
    exact ha
  obtain ⟨r, hr⟩ := hrange
  refine ⟨b, r, ?_⟩
  apply (openExtension X.monoid X.opens).ι.isOpenEmbedding.injective
  have h := congrArg (fun f => f r) (X.principalι_ι b)
  exact h.trans hr

/-- The canonical ordinary open cover used for extension of arbitrary maps. -/
def principalCover (X : OpenPresentation.{u}) : X.ordinary.OpenCover where
  I₀ := X.Principal
  X := X.principalObj
  f := X.principalι
  mem₀ := by
    rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨X.principal_jointly_surjective, inferInstance⟩

/-- The intrinsic affine chart on a principal open. -/
def monoidPrincipalObj (X : OpenPresentation.{u}) (a : X.Principal) : PointedMonoidScheme.Scheme.{u} :=
  PointedMonoidScheme.Scheme.affine (PointedCommMonCat.of (Localization (Submonoid.powers a.val)))

/-- The intrinsic chart inclusion, factored through the presented open. -/
def monoidPrincipalι (X : OpenPresentation.{u}) (a : X.Principal) :
    X.monoidPrincipalObj a ⟶ X.toScheme := by
  let i := (PointedMonoidScheme.Scheme.affine X.monoid).ofRestrict X.opens
  let g := PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val))
  have h : Set.range g.hom.base ⊆ Set.range i.toHom.hom.base := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨g.hom.base q, a.property ((principalHomeomorph a.val) q).property⟩, rfl⟩
  exact ⟨PointedMonoidScheme.liftOpen i.toHom g h,
    PointedMonoidScheme.isLocal_liftOpen i.toHom g h
      (fun q => affineMap_stalk_isLocalHom _ q)⟩

@[simp] theorem monoidPrincipalι_ι (X : OpenPresentation.{u}) (a : X.Principal) :
    X.monoidPrincipalι a ≫ (PointedMonoidScheme.Scheme.affine X.monoid).ofRestrict X.opens =
      PointedMonoidScheme.Scheme.affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) :=
  PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidScheme.liftOpen_fac _ _ _)

/-- Restrict an arbitrary intrinsic morphism to a principal source chart and
recover its monoid map into the target's ambient affine chart. -/
def chartMonoidMap {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) : Y.monoid →*₀ Localization (Submonoid.powers a.val) :=
  globalMap ((X.monoidPrincipalι a ≫ F ≫
    (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict Y.opens).toHom)

/-- This recovered map represents the actual restricted intrinsic morphism. -/
theorem chartMonoidMap_spec {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) : PointedMonoidScheme.Scheme.affineMap (chartMonoidMap F a) =
      X.monoidPrincipalι a ≫ F ≫
        (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict Y.opens :=
  PointedMonoidScheme.Scheme.Hom.ext (affineMap_globalMap _
    (X.monoidPrincipalι a ≫ F ≫
      (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict Y.opens).isLocal)

/-- Extend the restricted intrinsic morphism on one principal source chart.
No global extension of the original open-domain morphism is assumed. -/
def chartMap {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) : X.principalObj a ⟶ Y.ordinary :=
  AlgebraicGeometry.IsOpenImmersion.lift (openExtension Y.monoid Y.opens).ι
    (affineMap (chartMonoidMap F a)) (by
      rintro _ ⟨q, rfl⟩
      refine ⟨⟨affineMap (chartMonoidMap F a) q, ?_⟩, rfl⟩
      change contraction Y.monoid (PrimeSpectrum.comap (PointedMonoidAlgebra.map (chartMonoidMap F a)) q) ∈ Y.opens
      rw [contraction_natural]
      let r := contraction (Localization (Submonoid.powers a.val)) q
      have h := congrArg (fun f => f.toHom.hom.base r) (chartMonoidMap_spec F a)
      let y : Y.opens := F.toHom.hom.base ((X.monoidPrincipalι a).toHom.hom.base r)
      change PointedMonoidSpectrum.comap (chartMonoidMap F a) r = y.val at h
      exact h.symm ▸ y.property)

@[simp] theorem chartMap_ι {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) : chartMap F a ≫ (openExtension Y.monoid Y.opens).ι =
      affineMap (chartMonoidMap F a) :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

/-- The monoid map for restriction between contained principal opens. -/
def restriction (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    Localization (Submonoid.powers b.val) →*₀ Localization (Submonoid.powers a.val) :=
  PointedMonoidSheaf.principalRestriction X.monoid b.val a.val h

@[simp] theorem restriction_of (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) (c : X.monoid) :
    X.restriction a b h (PointedMonoidLocalization.of (Submonoid.powers b.val) c) =
      PointedMonoidLocalization.of (Submonoid.powers a.val) c :=
  PointedMonoidSheaf.principalRestriction_of X.monoid b.val a.val c h

/-- Intrinsic principal refinements commute with the chart inclusions. -/
theorem monoid_refinement (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    PointedMonoidScheme.Scheme.affineMap (X.restriction a b h) ≫ X.monoidPrincipalι b =
      X.monoidPrincipalι a := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  apply (cancel_mono ((PointedMonoidScheme.Scheme.affine X.monoid).ofRestrict X.opens).toHom).mp
  change (PointedMonoidSheaf.affineMap (X.restriction a b h) ≫ (X.monoidPrincipalι b).toHom) ≫
    ((PointedMonoidScheme.Scheme.affine X.monoid).ofRestrict X.opens).toHom = _
  have hb := congrArg PointedMonoidScheme.Scheme.Hom.toHom (X.monoidPrincipalι_ι b)
  have ha := congrArg PointedMonoidScheme.Scheme.Hom.toHom (X.monoidPrincipalι_ι a)
  change (X.monoidPrincipalι b).toHom ≫ _ =
    PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of (Submonoid.powers b.val)) at hb
  change (X.monoidPrincipalι a).toHom ≫ _ =
    PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) at ha
  rw [Category.assoc, hb, ha, ← PointedMonoidSheaf.affineMap_comp]
  congr 1
  exact MonoidWithZeroHom.ext (X.restriction_of a b h)

/-- The ordinary maps of principal charts commute with their inclusions. -/
theorem ordinary_refinement (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    affineMap (X.restriction a b h) ≫ X.principalι b = X.principalι a := by
  apply (cancel_mono (openExtension X.monoid X.opens).ι).mp
  rw [Category.assoc, principalι_ι, principalι_ι, ← affineMap_comp]
  congr 1
  exact MonoidWithZeroHom.ext (X.restriction_of a b h)

/-- Recovered monoid maps are coherent under every principal refinement. -/
theorem chartMonoidMap_refinement {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a b : X.Principal) (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    (X.restriction a b h).comp (chartMonoidMap F b) = chartMonoidMap F a := by
  apply (PointedMonoidScheme.Scheme.affineHomEquiv Y.monoid
    (PointedCommMonCat.of (Localization (Submonoid.powers a.val)))).injective
  have hc : PointedMonoidScheme.Scheme.affineMap
      (A := Y.monoid) (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val)))
      ((X.restriction a b h).comp (chartMonoidMap F b)) =
    PointedMonoidScheme.Scheme.affineMap
      (A := PointedCommMonCat.of (Localization (Submonoid.powers b.val)))
      (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) (X.restriction a b h) ≫
      PointedMonoidScheme.Scheme.affineMap (chartMonoidMap F b) :=
        PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidSheaf.affineMap_comp _ _)
  change PointedMonoidScheme.Scheme.affineMap
    (A := Y.monoid) (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val)))
    ((X.restriction a b h).comp (chartMonoidMap F b)) = PointedMonoidScheme.Scheme.affineMap
    (A := Y.monoid) (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val)))
    (chartMonoidMap F a)
  rw [hc, chartMonoidMap_spec, chartMonoidMap_spec, ← Category.assoc, X.monoid_refinement a b h]

/-- The ordinary chart maps agree after principal refinement. -/
theorem chartMap_refinement {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a b : X.Principal) (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    affineMap (X.restriction a b h) ≫ chartMap F b = chartMap F a := by
  apply (cancel_mono (openExtension Y.monoid Y.opens).ι).mp
  rw [Category.assoc, chartMap_ι, chartMap_ι, ← affineMap_comp, chartMonoidMap_refinement]

/-- The ring-prime description of a principal chart's image inside the extended open. -/
theorem principalι_range (X : OpenPresentation.{u}) (a : X.Principal) :
    Set.range (X.principalι a) = {q | unit X.monoid a.val ∉ q.val.asIdeal} := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    have h := congrArg (fun f => f r) (X.principalι_ι a)
    have hr : affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) r ∈
        (affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val))).opensRange := ⟨r, rfl⟩
    rw [principal_opensRange] at hr
    change (unit X.monoid a.val) ∉ ((X.principalι a) r).val.asIdeal
    change ((X.principalι a) r).val = affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) r at h
    rw [h]
    exact hr
  · intro hq
    have hrange : q.val ∈ (affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val))).opensRange := by
      rw [principal_opensRange]
      exact hq
    obtain ⟨r, hr⟩ := hrange
    refine ⟨r, ?_⟩
    apply (openExtension X.monoid X.opens).ι.isOpenEmbedding.injective
    exact (congrArg (fun f => f r) (X.principalι_ι a)).trans hr

/-- Multiplication supplies the common refinement of two principal charts. -/
def meet (X : OpenPresentation.{u}) (a b : X.Principal) : X.Principal :=
  ⟨a.val * b.val, fun _ hp => a.property ((basicOpen_mul a.val b.val).le hp).1⟩

theorem meet_le_left (X : OpenPresentation.{u}) (a b : X.Principal) :
    principalOpen X.monoid (X.meet a b) ≤ principalOpen X.monoid a :=
  fun _ hp => ((basicOpen_mul a.val b.val).le hp).1

theorem meet_le_right (X : OpenPresentation.{u}) (a b : X.Principal) :
    principalOpen X.monoid (X.meet a b) ≤ principalOpen X.monoid b :=
  fun _ hp => ((basicOpen_mul a.val b.val).le hp).2

/-- The image of the common principal refinement is the actual chart intersection. -/
theorem meet_range (X : OpenPresentation.{u}) (a b : X.Principal) :
    Set.range (X.principalι (X.meet a b)) =
      Set.range (X.principalι a) ∩ Set.range (X.principalι b) := by
  rw [principalι_range, principalι_range, principalι_range]
  ext q
  change contraction X.monoid q.val ∈ basicOpen (a.val * b.val) ↔
    contraction X.monoid q.val ∈ basicOpen a.val ∩ basicOpen b.val
  rw [basicOpen_mul]

instance restriction_isOpenImmersion (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    AlgebraicGeometry.IsOpenImmersion (affineMap (X.restriction a b h)) := by
  have : AlgebraicGeometry.IsOpenImmersion (affineMap (X.restriction a b h) ≫ X.principalι b) := by
    rw [X.ordinary_refinement a b h]
    infer_instance
  exact AlgebraicGeometry.IsOpenImmersion.of_comp _ (X.principalι b)

/-- Refinement images are computed inside the larger principal chart. -/
theorem restriction_range (X : OpenPresentation.{u}) (a b : X.Principal)
    (h : principalOpen X.monoid a ≤ principalOpen X.monoid b) :
    Set.range (affineMap (X.restriction a b h)) =
      (X.principalι b) ⁻¹' Set.range (X.principalι a) := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, (congrArg (fun f => f r) (X.ordinary_refinement a b h)).symm⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, (X.principalι b).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f => f r) (X.ordinary_refinement a b h)).trans hr

/-- Common principal refinements are categorical intersections of the ordinary charts. -/
theorem meetIsPullback (X : OpenPresentation.{u}) (a b : X.Principal) :
    IsPullback
      (affineMap (X.restriction (X.meet a b) a (X.meet_le_left a b)))
      (affineMap (X.restriction (X.meet a b) b (X.meet_le_right a b)))
      (X.principalι a) (X.principalι b) := by
  apply AlgebraicGeometry.IsOpenImmersion.isPullback
  · rw [X.ordinary_refinement, X.ordinary_refinement]
  · apply Opens.ext
    change (X.principalι b) ⁻¹' Set.range (X.principalι a) =
      Set.range (affineMap (X.restriction (X.meet a b) b (X.meet_le_right a b)))
    rw [restriction_range, meet_range, Set.preimage_inter, Set.preimage_range, Set.inter_univ]

/-- The chart maps of an intrinsic morphism agree on the actual ordinary overlaps. -/
theorem chartMap_overlap {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a b : X.Principal) :
    pullback.fst (X.principalι a) (X.principalι b) ≫ chartMap F a =
      pullback.snd (X.principalι a) (X.principalι b) ≫ chartMap F b := by
  apply (cancel_epi (X.meetIsPullback a b).isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc,
    (X.meetIsPullback a b).isoPullback_hom_fst,
    (X.meetIsPullback a b).isoPullback_hom_snd,
    chartMap_refinement, chartMap_refinement]

/-- Extend an actual intrinsic morphism by ordinary scheme descent on canonical
principal covers. No extension to the ambient affine monoids is required. -/
def map {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme) :
    X.ordinary ⟶ Y.ordinary :=
  X.principalCover.glueMorphisms (chartMap F) (chartMap_overlap F)

@[simp] theorem principalι_map {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) : X.principalι a ≫ map F = chartMap F a :=
  X.principalCover.ι_glueMorphisms _ _ a

/-- Principal chart equations determine the extended map uniquely. -/
theorem map_unique {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (g : X.ordinary ⟶ Y.ordinary) (h : ∀ a, X.principalι a ≫ g = chartMap F a) :
    g = map F := by
  apply X.principalCover.hom_ext
  intro a
  exact (h a).trans (principalι_map F a).symm

@[simp] theorem chartMonoidMap_id (X : OpenPresentation.{u}) (a : X.Principal) :
    chartMonoidMap (𝟙 X.toScheme) a = PointedMonoidLocalization.of (Submonoid.powers a.val) := by
  apply (PointedMonoidScheme.Scheme.affineHomEquiv X.monoid
    (PointedCommMonCat.of (Localization (Submonoid.powers a.val)))).injective
  change PointedMonoidScheme.Scheme.affineMap (A := X.monoid)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _ =
    PointedMonoidScheme.Scheme.affineMap (A := X.monoid)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _
  rw [chartMonoidMap_spec, Category.id_comp, monoidPrincipalι_ι]

@[simp] theorem chartMap_id (X : OpenPresentation.{u}) (a : X.Principal) :
    chartMap (𝟙 X.toScheme) a = X.principalι a := by
  apply (cancel_mono (openExtension X.monoid X.opens).ι).mp
  rw [chartMap_ι, chartMonoidMap_id, principalι_ι]

@[simp] theorem map_id (X : OpenPresentation.{u}) : map (𝟙 X.toScheme) = 𝟙 X.ordinary := by
  apply X.principalCover.hom_ext
  intro a
  exact (principalι_map _ a).trans ((chartMap_id X a).trans (Category.comp_id _).symm)

instance monoidPrincipalι_isOpenImmersion (X : OpenPresentation.{u}) (a : X.Principal) :
    SheafedSpace.IsOpenImmersion (X.monoidPrincipalι a).toHom := by
  change SheafedSpace.IsOpenImmersion (PointedMonoidScheme.liftOpen _ _ _)
  infer_instance

/-- Intrinsic principal chart images retain their defining principal open. -/
theorem monoidPrincipalι_range (X : OpenPresentation.{u}) (a : X.Principal) :
    Set.range (X.monoidPrincipalι a).toHom.hom.base = {q | q.val ∈ basicOpen a.val} := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    have h := congrArg (fun f => f.toHom.hom.base r) (X.monoidPrincipalι_ι a)
    change ((X.monoidPrincipalι a).toHom.hom.base r).val ∈ basicOpen a.val
    change ((X.monoidPrincipalι a).toHom.hom.base r).val =
      ((principalHomeomorph a.val) r).val at h
    rw [h]
    exact ((principalHomeomorph a.val) r).property
  · intro hq
    let r := (principalHomeomorph a.val).symm ⟨q.val, hq⟩
    refine ⟨r, Subtype.ext ?_⟩
    have h := congrArg (fun f => f.toHom.hom.base r) (X.monoidPrincipalι_ι a)
    change ((X.monoidPrincipalι a).toHom.hom.base r).val =
      ((principalHomeomorph a.val) r).val at h
    exact h.trans (congrArg Subtype.val ((principalHomeomorph a.val).apply_symm_apply ⟨q.val, hq⟩))

/-- An affine source maps into a single principal target chart. The empty
source is handled separately, without assuming that it has a closed point. -/
theorem affine_image_in_principal (X : OpenPresentation.{u}) (B : PointedCommMonCat.{u})
    (f : PointedMonoidScheme.Scheme.affine B ⟶ X.toScheme) :
    ∃ a : X.Principal, Set.range f.toHom.hom.base ⊆
      Set.range (X.monoidPrincipalι a).toHom.hom.base := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have := hB
    let a : X.Principal := ⟨0, by
      intro p hp
      exact (hp p.zero_mem').elim⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨q, rfl⟩
    change Prime B at q
    exact isEmptyElim q
  · have := hB
    let k := (f ≫ (PointedMonoidScheme.Scheme.affine X.monoid).ofRestrict X.opens).toHom.hom.base
    have hp : k (closedPoint (A := B)) ∈ X.opens := (f.toHom.hom.base closedPoint).property
    obtain ⟨W, ⟨a, rfl⟩, ha, hsub⟩ := basicOpen_basis.exists_subset_of_mem_open hp X.opens.isOpen
    have hall : k ⁻¹' basicOpen a = Set.univ :=
      open_eq_univ_of_closedPoint_mem ((isOpen_basicOpen a).preimage k.hom.continuous) ha
    refine ⟨⟨a, hsub⟩, ?_⟩
    rw [monoidPrincipalι_range]
    rintro _ ⟨q, rfl⟩
    exact Set.eq_univ_iff_forall.mp hall q

/-- The single-chart factorization is recovered as a pointed monoid map by
intrinsic affine Hom recovery. -/
theorem affine_factors_principal (X : OpenPresentation.{u}) (B : PointedCommMonCat.{u})
    (f : PointedMonoidScheme.Scheme.affine B ⟶ X.toScheme) :
    ∃ (a : X.Principal) (g : Localization (Submonoid.powers a.val) →*₀ B),
      PointedMonoidScheme.Scheme.affineMap (A := PointedCommMonCat.of _)
        (B := B) g ≫ X.monoidPrincipalι a = f := by
  obtain ⟨a, ha⟩ := X.affine_image_in_principal B f
  let l : PointedMonoidScheme.Scheme.affine B ⟶ X.monoidPrincipalObj a :=
    ⟨PointedMonoidScheme.liftOpen (X.monoidPrincipalι a).toHom f.toHom ha,
      PointedMonoidScheme.isLocal_liftOpen _ _ ha f.isLocal⟩
  refine ⟨a, globalMap l.toHom, ?_⟩
  apply PointedMonoidScheme.Scheme.Hom.ext
  change PointedMonoidSheaf.affineMap (globalMap l.toHom) ≫ (X.monoidPrincipalι a).toHom = f.toHom
  rw [affineMap_globalMap l.toHom l.isLocal]
  exact PointedMonoidScheme.liftOpen_fac _ _ ha

/-- Affine Hom recovery commutes with precomposition by an affine monoid map. -/
theorem globalMap_precompose {B C D : PointedCommMonCat.{u}} (g : B ⟶ C)
    (f : PointedMonoidScheme.Scheme.affine B ⟶ PointedMonoidScheme.Scheme.affine D) :
    globalMap ((PointedMonoidScheme.Scheme.affineMap g ≫ f).toHom) =
      g.comp (globalMap f.toHom) := by
  have h := PointedMonoidSheaf.affineMap_comp (globalMap f.toHom) g
  rw [affineMap_globalMap f.toHom f.isLocal] at h
  have hh := congrArg globalMap h
  rw [globalMap_affineMap] at hh
  exact hh.symm

/-- A target-chart factorization determines the extended source-chart map. -/
theorem chartMap_of_factor {X Y : OpenPresentation.{u}}
    (F : X.toScheme ⟶ Y.toScheme) (a : X.Principal) (b : Y.Principal)
    (g : Localization (Submonoid.powers b.val) →*₀ Localization (Submonoid.powers a.val))
    (h : PointedMonoidScheme.Scheme.affineMap (A := PointedCommMonCat.of _)
      (B := PointedCommMonCat.of _) g ≫ Y.monoidPrincipalι b = X.monoidPrincipalι a ≫ F) :
    chartMap F a = affineMap g ≫ Y.principalι b := by
  apply (cancel_mono (openExtension Y.monoid Y.opens).ι).mp
  rw [chartMap_ι, Category.assoc, principalι_ι, ← affineMap_comp]
  congr 1
  let i := (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict Y.opens
  let gm := PointedMonoidScheme.Scheme.affineMap
    (A := PointedCommMonCat.of (Localization (Submonoid.powers b.val)))
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) g
  have heq : X.monoidPrincipalι a ≫ F ≫ i = gm ≫
      PointedMonoidScheme.Scheme.affineMap (A := Y.monoid)
        (B := PointedCommMonCat.of (Localization (Submonoid.powers b.val)))
        (PointedMonoidLocalization.of (Submonoid.powers b.val)) := by
    rw [← Category.assoc, ← h, Category.assoc]
    exact congrArg (fun k => gm ≫ k) (Y.monoidPrincipalι_ι b)
  have heq' := congrArg (fun k => globalMap k.toHom) heq
  exact heq'.trans ((globalMap_precompose
    (B := PointedCommMonCat.of (Localization (Submonoid.powers b.val)))
    (C := PointedCommMonCat.of (Localization (Submonoid.powers a.val)))
    (D := Y.monoid) g _).trans (congrArg (fun k => g.comp k) (globalMap_affineMap _)))

/-- Composition agrees on each chart through any intrinsic target-chart factorization. -/
theorem chartMonoidMap_comp_of_factor {X Y Z : OpenPresentation.{u}}
    (F : X.toScheme ⟶ Y.toScheme) (G : Y.toScheme ⟶ Z.toScheme)
    (a : X.Principal) (b : Y.Principal)
    (g : Localization (Submonoid.powers b.val) →*₀ Localization (Submonoid.powers a.val))
    (h : PointedMonoidScheme.Scheme.affineMap (A := PointedCommMonCat.of _)
      (B := PointedCommMonCat.of _) g ≫ Y.monoidPrincipalι b = X.monoidPrincipalι a ≫ F) :
    chartMonoidMap (F ≫ G) a = g.comp (chartMonoidMap G b) := by
  apply (PointedMonoidScheme.Scheme.affineHomEquiv Z.monoid
    (PointedCommMonCat.of (Localization (Submonoid.powers a.val)))).injective
  change PointedMonoidScheme.Scheme.affineMap (A := Z.monoid)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _ =
    PointedMonoidScheme.Scheme.affineMap (A := Z.monoid)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _
  have hc : PointedMonoidScheme.Scheme.affineMap (A := Z.monoid)
      (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val)))
      (g.comp (chartMonoidMap G b)) =
    PointedMonoidScheme.Scheme.affineMap
      (A := PointedCommMonCat.of (Localization (Submonoid.powers b.val)))
      (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) g ≫
      PointedMonoidScheme.Scheme.affineMap (chartMonoidMap G b) :=
    PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidSheaf.affineMap_comp _ _)
  rw [hc, chartMonoidMap_spec, chartMonoidMap_spec]
  calc
    _ = (X.monoidPrincipalι a ≫ F) ≫ G ≫
        (PointedMonoidScheme.Scheme.affine Z.monoid).ofRestrict Z.opens := by
      simp only [Category.assoc]
    _ = _ := by rw [← h]; simp only [Category.assoc]

/-- Composition agrees on each chart through any intrinsic target-chart factorization. -/
theorem chartMap_comp_of_factor {X Y Z : OpenPresentation.{u}}
    (F : X.toScheme ⟶ Y.toScheme) (G : Y.toScheme ⟶ Z.toScheme)
    (a : X.Principal) (b : Y.Principal)
    (g : Localization (Submonoid.powers b.val) →*₀ Localization (Submonoid.powers a.val))
    (h : PointedMonoidScheme.Scheme.affineMap (A := PointedCommMonCat.of _)
      (B := PointedCommMonCat.of _) g ≫ Y.monoidPrincipalι b = X.monoidPrincipalι a ≫ F) :
    chartMap (F ≫ G) a = affineMap g ≫ chartMap G b := by
  apply (cancel_mono (openExtension Z.monoid Z.opens).ι).mp
  rw [chartMap_ι, Category.assoc, chartMap_ι, ← affineMap_comp,
    chartMonoidMap_comp_of_factor F G a b g h]

@[simp] theorem map_comp {X Y Z : OpenPresentation.{u}}
    (F : X.toScheme ⟶ Y.toScheme) (G : Y.toScheme ⟶ Z.toScheme) :
    map (F ≫ G) = map F ≫ map G := by
  apply X.principalCover.hom_ext
  intro a
  obtain ⟨b, g, h⟩ := Y.affine_factors_principal
    (PointedCommMonCat.of (Localization (Submonoid.powers a.val))) (X.monoidPrincipalι a ≫ F)
  change X.principalι a ≫ map (F ≫ G) = X.principalι a ≫ map F ≫ map G
  rw [principalι_map, ← Category.assoc, principalι_map,
    chartMap_of_factor F a b g h, Category.assoc, principalι_map,
    chartMap_comp_of_factor F G a b g h]

/-- The intrinsic restriction of an affine morphism to compatible open subsets. -/
def restrictedMap {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U) :
    (⟨B, V⟩ : OpenPresentation).toScheme ⟶ (⟨A, U⟩ : OpenPresentation).toScheme := by
  let i := (PointedMonoidScheme.Scheme.affine A).ofRestrict U
  let g := (PointedMonoidScheme.Scheme.affine B).ofRestrict V ≫
    PointedMonoidScheme.Scheme.affineMap f
  have hr : Set.range g.toHom.hom.base ⊆ Set.range i.toHom.hom.base := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨g.toHom.hom.base q, h q.property⟩, rfl⟩
  exact ⟨PointedMonoidScheme.liftOpen i.toHom g.toHom hr,
    PointedMonoidScheme.isLocal_liftOpen _ _ hr g.isLocal⟩

@[simp] theorem restrictedMap_ι {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U) :
    restrictedMap f U V h ≫ (PointedMonoidScheme.Scheme.affine A).ofRestrict U =
      (PointedMonoidScheme.Scheme.affine B).ofRestrict V ≫ PointedMonoidScheme.Scheme.affineMap f :=
  PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidScheme.liftOpen_fac _ _ _)

/-- On restricted affine maps, intrinsic recovery gives the expected localized monoid map. -/
theorem chartMonoidMap_restrictedMap {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U)
    (a : (⟨B, V⟩ : OpenPresentation).Principal) :
    chartMonoidMap (restrictedMap f U V h) a =
      (PointedMonoidLocalization.of (Submonoid.powers a.val)).comp f := by
  apply (PointedMonoidScheme.Scheme.affineHomEquiv A
    (PointedCommMonCat.of (Localization (Submonoid.powers a.val)))).injective
  change PointedMonoidScheme.Scheme.affineMap (A := A)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _ =
    PointedMonoidScheme.Scheme.affineMap (A := A)
    (B := PointedCommMonCat.of (Localization (Submonoid.powers a.val))) _
  rw [chartMonoidMap_spec, restrictedMap_ι, ← Category.assoc, monoidPrincipalι_ι]
  exact PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidSheaf.affineMap_comp _ _).symm

/-- Canonical-cover extension recovers the direct contracted-ring map on every
restriction of an affine morphism, including maps sending nonzero elements to zero. -/
theorem map_restrictedMap {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    (U : Opens (space A)) (V : Opens (space B))
    (h : V ≤ (Opens.map (spectrumMap f)).obj U) :
    map (restrictedMap f U V h) = openMap f U V h := by
  let X : OpenPresentation := ⟨B, V⟩
  apply X.principalCover.hom_ext
  intro a
  change X.principalι a ≫ map (restrictedMap f U V h) = X.principalι a ≫ openMap f U V h
  apply (cancel_mono (openExtension A U).ι).mp
  rw [principalι_map, chartMap_ι, chartMonoidMap_restrictedMap,
    Category.assoc, openMap_ι, ← Category.assoc, principalι_ι, ← affineMap_comp]

/-- Open-subscheme inclusions in a fixed affine presentation. -/
def inclusion (A : PointedCommMonCat.{u}) (U V : Opens (space A)) (h : U ≤ V) :
    (⟨A, U⟩ : OpenPresentation).toScheme ⟶ (⟨A, V⟩ : OpenPresentation).toScheme :=
  restrictedMap (MonoidWithZeroHom.id A) V U (by
    intro p hp
    change PointedMonoidSpectrum.comap (MonoidWithZeroHom.id A) p ∈ V
    rw [PointedMonoidSpectrum.comap_id]
    exact h hp)

/-- Extension of an inclusion is the ordinary open-subscheme inclusion,
characterized by its ambient chart equation. -/
@[simp] theorem map_inclusion_ι (A : PointedCommMonCat.{u})
    (U V : Opens (space A)) (h : U ≤ V) :
    map (inclusion A U V h) ≫ (openExtension A V).ι = (openExtension A U).ι := by
  unfold inclusion
  rw [map_restrictedMap, openMap_ι, affineMap_id, Category.comp_id]

instance map_inclusion_isOpenImmersion (A : PointedCommMonCat.{u})
    (U V : Opens (space A)) (h : U ≤ V) :
    AlgebraicGeometry.IsOpenImmersion (map (inclusion A U V h)) := by
  have : AlgebraicGeometry.IsOpenImmersion (map (inclusion A U V h) ≫ (openExtension A V).ι) := by
    rw [map_inclusion_ι]
    infer_instance
  exact AlgebraicGeometry.IsOpenImmersion.of_comp _ (openExtension A V).ι

/-- Isomorphic intrinsic open presentations have canonically isomorphic ordinary
extensions; the comparison uses the actual intrinsic isomorphism. -/
def mapIso {X Y : OpenPresentation.{u}} (e : X.toScheme ≅ Y.toScheme) :
    X.ordinary ≅ Y.ordinary where
  hom := map e.hom
  inv := map e.inv
  hom_inv_id := by rw [← map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, e.inv_hom_id, map_id]

@[simp] theorem mapIso_refl (X : OpenPresentation.{u}) :
    mapIso (Iso.refl X.toScheme) = Iso.refl X.ordinary := by
  apply Iso.ext
  exact map_id X

@[simp] theorem mapIso_trans {X Y Z : OpenPresentation.{u}}
    (e : X.toScheme ≅ Y.toScheme) (f : Y.toScheme ≅ Z.toScheme) :
    mapIso (e ≪≫ f) = mapIso e ≪≫ mapIso f := by
  apply Iso.ext
  exact map_comp e.hom f.hom

@[simp] theorem inclusion_ι (A : PointedCommMonCat.{u})
    (U V : Opens (space A)) (h : U ≤ V) :
    inclusion A U V h ≫ (PointedMonoidScheme.Scheme.affine A).ofRestrict V =
      (PointedMonoidScheme.Scheme.affine A).ofRestrict U := by
  unfold inclusion
  rw [restrictedMap_ι]
  have hi : PointedMonoidScheme.Scheme.affineMap (A := A) (B := A) (MonoidWithZeroHom.id A) =
      𝟙 (PointedMonoidScheme.Scheme.affine A) :=
    PointedMonoidScheme.Scheme.Hom.ext PointedMonoidSheaf.affineMap_id
  rw [hi, Category.comp_id]

/-- The native equal-range comparison, transported to intrinsic schemes. -/
def openIsoOfRangeEq {X Y Z : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion f.toHom] [SheafedSpace.IsOpenImmersion g.toHom]
    (h : Set.range f.toHom.hom.base = Set.range g.toHom.hom.base) : X ≅ Y :=
  PointedMonoidScheme.Scheme.isoOfSheafedSpaceIso (SheafedSpace.isoMk
    (PresheafedSpace.IsOpenImmersion.isoOfRangeEq f.toHom.hom g.toHom.hom h))

@[simp] theorem openIsoOfRangeEq_hom_fac {X Y Z : PointedMonoidScheme.Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion f.toHom] [SheafedSpace.IsOpenImmersion g.toHom]
    (h : Set.range f.toHom.hom.base = Set.range g.toHom.hom.base) :
    (openIsoOfRangeEq f g h).hom ≫ g = f :=
  PointedMonoidScheme.Scheme.Hom.ext (InducedCategory.hom_ext
    (PresheafedSpace.IsOpenImmersion.lift_fac g.toHom.hom f.toHom.hom h.le))

/-- Every intrinsic open immersion into an affine-open presentation factors
through its ambient image open by an actual intrinsic isomorphism. -/
theorem exists_inclusion_factor {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    [SheafedSpace.IsOpenImmersion F.toHom] :
    ∃ (W : Opens (space Y.monoid)) (hW : W ≤ Y.opens)
      (e : X.toScheme ≅ (⟨Y.monoid, W⟩ : OpenPresentation).toScheme),
      e.hom ≫ inclusion Y.monoid W Y.opens hW = F := by
  let j := (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict Y.opens
  let g := F ≫ j
  have hg : SheafedSpace.IsOpenImmersion g.toHom := by
    change SheafedSpace.IsOpenImmersion (F.toHom ≫ j.toHom)
    infer_instance
  let W : Opens (space Y.monoid) := ⟨Set.range g.toHom.hom.base, hg.base_open.isOpen_range⟩
  let Z : OpenPresentation := ⟨Y.monoid, W⟩
  let k := (PointedMonoidScheme.Scheme.affine Y.monoid).ofRestrict W
  have hr : Set.range g.toHom.hom.base = Set.range k.toHom.hom.base := by
    ext p
    change p ∈ W ↔ ∃ q : W, q.val = p
    exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.property⟩
  let e : X.toScheme ≅ Z.toScheme := openIsoOfRangeEq g k hr
  have hW : W ≤ Y.opens := by
    rintro _ ⟨q, rfl⟩
    exact (F.toHom.hom.base q).property
  have hfac : e.hom ≫ inclusion Y.monoid W Y.opens hW = F := by
    apply PointedMonoidScheme.Scheme.Hom.ext
    apply (cancel_mono j.toHom).mp
    have hinc := congrArg PointedMonoidScheme.Scheme.Hom.toHom
      (inclusion_ι Y.monoid W Y.opens hW)
    change (e.hom.toHom ≫ (inclusion Y.monoid W Y.opens hW).toHom) ≫ j.toHom = _
    change (inclusion Y.monoid W Y.opens hW).toHom ≫ j.toHom = k.toHom at hinc
    rw [Category.assoc, hinc]
    exact congrArg PointedMonoidScheme.Scheme.Hom.toHom (openIsoOfRangeEq_hom_fac g k hr)
  exact ⟨W, hW, e, hfac⟩

/-- Extension preserves every intrinsic open immersion, independently of whether
its map extends to the two ambient affine monoids. -/
instance map_isOpenImmersion {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    [hF : SheafedSpace.IsOpenImmersion F.toHom] :
    AlgebraicGeometry.IsOpenImmersion (map F) := by
  obtain ⟨W, hW, e, hfac⟩ := exists_inclusion_factor F
  rw [← hfac, map_comp]
  change AlgebraicGeometry.IsOpenImmersion ((mapIso e).hom ≫ map (inclusion Y.monoid W Y.opens hW))
  infer_instance

end OpenPresentation

/-- The auxiliary presentation category uses all actual intrinsic scheme
morphisms, including maps that do not extend to the ambient affine charts. -/
abbrev AffineOpen := InducedCategory PointedMonoidScheme.Scheme.{u} OpenPresentation.toScheme

/-- Ring extension on affine-open presentations and all intrinsic morphisms.
The principal-cover construction preserves identities and composition by descent. -/
def affineOpenFunctor : AffineOpen.{u} ⥤ AlgebraicGeometry.Scheme.{u} where
  obj X := OpenPresentation.ordinary X
  map F := OpenPresentation.map F.hom
  map_id X := OpenPresentation.map_id X
  map_comp F G := OpenPresentation.map_comp F.hom G.hom

end PointedMonoidBaseExtension
