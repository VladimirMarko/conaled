import Applications.Geometry.PointedMonoidTorus
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Coordinate principal localizations

For a finite coordinate set, inverting the product of all affine coordinates
recovers the torus. The empty product gives the zero-dimensional identity chart.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidAlgebra
open PointedMonoidAffineSpace PointedMonoidTorus
universe u
namespace PointedMonoidCoordinateLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ι : Type u) [Fintype ι]

/-- The single element cutting out the torus chart. -/
def coordinateProduct : Coordinates ι := ∏ i, coordinate i

/-- The principal coordinate localization. -/
abbrev Localized := Localization (Submonoid.powers (coordinateProduct ι))

/-- The pointed map to that principal localization. -/
def toLocalization : Coordinates ι →*₀ Localized ι :=
  PointedMonoidLocalization.of (Submonoid.powers (coordinateProduct ι))

/-- The product is invertible by the actual localization universal property. -/
theorem product_isUnit : IsUnit (toLocalization ι (coordinateProduct ι)) :=
  (Localization.monoidOf (Submonoid.powers (coordinateProduct ι))).map_units
    ⟨coordinateProduct ι, ⟨1, pow_one _⟩⟩

/-- Inverting the product makes every coordinate invertible. -/
theorem coordinate_isUnit (i : ι) : IsUnit (toLocalization ι (coordinate i)) := by
  have h := product_isUnit ι
  change IsUnit (toLocalization ι (∏ i, coordinate i)) at h
  rw [map_prod] at h
  exact IsUnit.prod_univ_iff.mp h i

/-- A torus character map into the principal localization. -/
def fromTorus : Characters ι →*₀ Localized ι :=
  (PointedMonoidTorus.homEquiv ι (Localized ι)).symm
    (fun i => (coordinate_isUnit ι i).unit)

@[simp] theorem fromTorus_character (i : ι) :
    fromTorus ι (character i) = toLocalization ι (coordinate i) := by
  rw [fromTorus, homEquiv_symm_character, IsUnit.unit_spec]

/-- The coordinate inclusion inverts every principal denominator. -/
theorem inclusion_denominator_isUnit
    (s : Submonoid.powers (coordinateProduct ι)) : IsUnit (coordinateInclusion ι s) := by
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  apply IsUnit.pow
  rw [coordinateProduct, map_prod]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  rw [coordinateInclusion_coordinate]
  exact (characterUnit i).isUnit

/-- The universal map from principal fractions to character monomials. -/
def toTorus : Localized ι →*₀ Characters ι :=
  PointedMonoidLocalization.lift (Submonoid.powers (coordinateProduct ι))
    (coordinateInclusion ι) (inclusion_denominator_isUnit ι)

@[simp] theorem toTorus_of (a : Coordinates ι) :
    toTorus ι (toLocalization ι a) = coordinateInclusion ι a :=
  PointedMonoidLocalization.lift_of _ _ _ a

@[simp] theorem fromTorus_inclusion (a : Coordinates ι) :
    fromTorus ι (coordinateInclusion ι a) = toLocalization ι a := by
  have h : (fromTorus ι).comp (coordinateInclusion ι) = toLocalization ι := by
    apply PointedMonoidAffineSpace.hom_ext
    intro i
    simp
  exact congrArg (fun f => f a) h

/-- The torus coordinate monoid is the actual principal localization. -/
def localizationIso : (.of (Localized ι) : PointedCommMonCat.{u}) ≅ .of (Characters ι) where
  hom := toTorus ι
  inv := fromTorus ι
  hom_inv_id := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change fromTorus ι (toTorus ι (toLocalization ι a)) = toLocalization ι a
    rw [toTorus_of, fromTorus_inclusion]
  inv_hom_id := by
    apply PointedMonoidTorus.hom_ext
    intro i
    change toTorus ι (fromTorus ι (character i)) = character i
    rw [fromTorus_character, toTorus_of, coordinateInclusion_coordinate]

open PointedMonoidScheme.Scheme PointedMonoidSpectrum PointedMonoidSheaf
open AlgebraicGeometry TopologicalSpace

/-- The torus affine scheme is the affine principal localization. -/
def affineLocalizationIso : PointedMonoidTorus.space ι ≅ affine (.of (Localized ι)) :=
  spec.mapIso (localizationIso ι).op

/-- The torus inclusion factors through the canonical principal-localization map. -/
theorem toAffineSpace_eq : PointedMonoidTorus.toAffineSpace ι =
    (affineLocalizationIso ι).hom ≫ affineMap (toLocalization ι) := by
  change PointedMonoidScheme.Scheme.affineMap (A := .of (Coordinates ι))
      (B := .of (Characters ι)) (coordinateInclusion ι) =
    PointedMonoidScheme.Scheme.affineMap (A := .of (Localized ι))
      (B := .of (Characters ι)) (toTorus ι) ≫
      PointedMonoidScheme.Scheme.affineMap (A := .of (Coordinates ι))
        (B := .of (Localized ι)) (toLocalization ι)
  rw [← affineMap_comp]
  congr 1
  exact MonoidWithZeroHom.ext (fun a => (toTorus_of ι a).symm)

/-- Inverting all finitely many coordinates is a genuine open immersion. -/
instance toAffineSpace_isOpenImmersion :
    SheafedSpace.IsOpenImmersion (PointedMonoidTorus.toAffineSpace ι).toHom := by
  rw [toAffineSpace_eq]
  change SheafedSpace.IsOpenImmersion
    ((forget.mapIso (affineLocalizationIso ι)).hom ≫
      PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of (Submonoid.powers (coordinateProduct ι))))
  infer_instance

/-- Its image is exactly the principal open of the coordinate product. -/
theorem toAffineSpace_range :
    Set.range (PointedMonoidTorus.toAffineSpace ι).toHom.hom.base = basicOpen (coordinateProduct ι) := by
  rw [toAffineSpace_eq]
  change Set.range ((PointedMonoidSheaf.affineMap (toLocalization ι)).hom.base ∘
    (affineLocalizationIso ι).hom.toHom.hom.base) = _
  have hs := (TopCat.homeoOfIso
    ((SheafedSpace.forget _).mapIso (forget.mapIso (affineLocalizationIso ι)))).surjective
  change Function.Surjective (affineLocalizationIso ι).hom.toHom.hom.base at hs
  rw [hs.range_comp]
  exact PointedMonoidScheme.principal_range (coordinateProduct ι)

/-- The torus identifies with the actual restricted structure sheaf on the principal open. -/
def principalOpenIso : PointedMonoidTorus.space ι ≅
    (PointedMonoidAffineSpace.space ι).restrict (principalOpen (Coordinates ι) (coordinateProduct ι)) :=
  isoOfSheafedSpaceIso (SheafedSpace.isoMk
    (PresheafedSpace.IsOpenImmersion.isoOfRangeEq
      (PointedMonoidTorus.toAffineSpace ι).toHom.hom
      ((PointedMonoidAffineSpace.space ι).ofRestrict
        (principalOpen (Coordinates ι) (coordinateProduct ι))).toHom.hom (by
          rw [toAffineSpace_range]
          exact Subtype.range_coe.symm)))

/-- The principal-open identification preserves the inclusion morphism. -/
theorem principalOpenIso_inclusion :
    (principalOpenIso ι).hom ≫ (PointedMonoidAffineSpace.space ι).ofRestrict
      (principalOpen (Coordinates ι) (coordinateProduct ι)) = PointedMonoidTorus.toAffineSpace ι := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_fac
    ((PointedMonoidAffineSpace.space ι).ofRestrict
      (principalOpen (Coordinates ι) (coordinateProduct ι))).toHom.hom
    (PointedMonoidTorus.toAffineSpace ι).toHom.hom (by
      rw [toAffineSpace_range]
      exact le_of_eq Subtype.range_coe.symm)

@[simp] theorem coordinateProduct_empty [IsEmpty ι] : coordinateProduct ι = 1 := by
  simp [coordinateProduct]

/-- The cutting monomial is the product of the ordinary polynomial variables. -/
theorem polynomial_coordinateProduct :
    PointedMonoidAffineSpace.polynomialEquiv ι (unit (Coordinates ι) (coordinateProduct ι)) =
      ∏ i, MvPolynomial.X i := by
  simp [coordinateProduct, map_prod]

/-- Contracted character algebra is the actual localization of contracted affine algebra. -/
def ringLocalizationIso :
    extensionFunctor.obj (.of (Characters ι)) ≅
      CommRingCat.of (PointedMonoidLocalization.RingLocalization
        (Submonoid.powers (coordinateProduct ι))) :=
  (extensionFunctor.mapIso (localizationIso ι)).symm ≪≫
    (PointedMonoidLocalization.ringEquiv (Submonoid.powers (coordinateProduct ι))).toCommRingCatIso

/-- The ring comparison preserves the supplied affine coordinate map. -/
theorem ringLocalizationIso_unit (a : Coordinates ι) :
    (ringLocalizationIso ι).hom.hom (unit (Characters ι) (coordinateInclusion ι a)) =
      algebraMap (Extension (Coordinates ι))
        (PointedMonoidLocalization.RingLocalization (Submonoid.powers (coordinateProduct ι)))
        (unit (Coordinates ι) a) := by
  change PointedMonoidLocalization.ringEquiv (Submonoid.powers (coordinateProduct ι))
    (PointedMonoidAlgebra.map (fromTorus ι) (unit (Characters ι) (coordinateInclusion ι a))) = _
  rw [map_unit, fromTorus_inclusion]
  exact PointedMonoidLocalization.extensionToLocalization_unit_of _ a

/-- In dimension zero the principal chart is the whole scheme, not an empty open. -/
theorem principalOpen_empty [IsEmpty ι] :
    principalOpen (Coordinates ι) (coordinateProduct ι) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  simp [principalOpen, coordinateProduct_empty]

end PointedMonoidCoordinateLocalization
