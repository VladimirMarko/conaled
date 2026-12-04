import Applications.Geometry.UnpointedMonoidScheme
import Applications.AlgebraicGeometry.ProjectiveSpaceMonoidComparison
import Applications.Geometry.PointedMonoidCategory
import Applications.Geometry.PointedMonoidProjectiveSpace
import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Units

/-! # Pointed geometric foundations in use

These applications check degenerate and nonzero cases, natural localization
comparison, and the native sheafed-space interfaces consumed by geometry.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PointedMonoidAlgebra PointedMonoidSpectrum

namespace Examples.PointedMonoidGeometry

/-- Evaluation at zero remains a legitimate pointed map. -/
def killGenerator : Free →*₀ Free := (freeHomEquiv Free).symm 0

theorem killGenerator_value : killGenerator generator = 0 := by simp [killGenerator]

theorem generator_ne_zero : generator ≠ 0 := by
  exact WithZero.coe_ne_zero

/-- This map cannot be a zero-reflecting arrow of the unpointed comparison. -/
theorem killGenerator_not_zero_reflecting :
    ¬ ∀ a, killGenerator a = 0 → a = 0 := by
  intro h
  exact generator_ne_zero (h generator killGenerator_value)

/-- The pointed trivial object supplies the empty spectrum. -/
theorem trivial_spectrum_empty : IsEmpty (Prime PUnit) := inferInstance

/-- The initial pointed object supplies a nonempty spectrum. -/
theorem initial_spectrum_nonempty : Nonempty (Prime Initial) := ⟨closedPoint⟩

/-- A nonzero nilpotent denominator collapses localization. -/
theorem nilpotent_two_localization_trivial :
    Subsingleton (Localization (Submonoid.powers (2 : ZMod 4))) :=
  PointedMonoidLocalization.powers_subsingleton (n := 2) (by decide)

theorem nilpotent_two_ne_zero : (2 : ZMod 4) ≠ 0 := by decide

/-- The same nilpotent coordinate has empty principal open. -/
theorem nilpotent_two_open_empty : basicOpen (2 : ZMod 4) = ∅ :=
  basicOpen_eq_empty_of_nilpotent (n := 2) (by decide)

/-- The free coordinate is not a unit, detected by evaluation at the natural two. -/
theorem generator_not_isUnit : ¬ IsUnit generator := by
  intro h
  have ht : IsUnit (2 : ℕ) := by
    simpa using h.map ((freeHomEquiv ℕ).symm 2)
  exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp ht)

/-- The torus chart is nonempty but omits the closed point of the affine line. -/
theorem generator_open_nonempty_proper :
    (basicOpen generator).Nonempty ∧ basicOpen generator ≠ Set.univ := by
  constructor
  · exact ⟨zeroPrime, generator_ne_zero⟩
  · intro h
    have hp : closedPoint (A := Free) ∈ basicOpen generator := h.symm ▸ Set.mem_univ _
    exact hp generator_not_isUnit

/-- The ring comparison maps an original coordinate to its localized image. -/
theorem localized_coordinate :
    PointedMonoidLocalization.ringEquiv (Submonoid.powers generator)
      (unit _ (PointedMonoidLocalization.of (Submonoid.powers generator) generator)) =
        algebraMap (Extension Free)
          (PointedMonoidLocalization.RingLocalization (Submonoid.powers generator))
            (unit Free generator) :=
  PointedMonoidLocalization.extensionToLocalization_unit_of _ _

/-- Evaluation at zero is compatible with localization when the target
also inverts zero, forcing its trivial object. -/
theorem killing_localized_coordinate :
    PointedMonoidLocalization.map (Submonoid.powers generator) (T := ⊤)
      killGenerator (fun _ _ => Submonoid.mem_top _)
      (PointedMonoidLocalization.of (Submonoid.powers generator) generator) =
        (0 : Localization (⊤ : Submonoid Free)) := by
  rw [PointedMonoidLocalization.map_of, killGenerator_value, map_zero]

open PointedMonoidSheaf

/-- The actual sheaf retains the affine line's free coordinate globally. -/
theorem global_free_coordinate :
    globalEquiv Free (sectionOf Free ⊤ generator) = generator :=
  globalEquiv_sectionOf Free generator

/-- Restriction to the nonempty proper torus chart recovers its localization. -/
theorem torus_chart_coordinate :
    principalEquiv Free generator
      (sectionOf Free (principalOpen Free generator) generator) =
        PointedMonoidLocalization.of (Submonoid.powers generator) generator :=
  principalEquiv_sectionOf Free generator generator

/-- Nilpotents survive in global sections; the structure sheaf is not reduced. -/
theorem nilpotent_global_section_ne_zero : sectionOf (ZMod 4) ⊤ 2 ≠ 0 := by
  intro h
  have h' := congrArg (globalEquiv (ZMod 4)) h
  rw [globalEquiv_sectionOf, map_zero] at h'
  exact nilpotent_two_ne_zero h'

/-- The same nonzero nilpotent has only one section on its empty principal open. -/
theorem nilpotent_principal_sections_trivial :
    Subsingleton (Sections (ZMod 4) (principalOpen (ZMod 4) 2)) := by
  letI := nilpotent_two_localization_trivial
  exact ⟨fun s t => (principalEquiv (ZMod 4) 2).injective (Subsingleton.elim _ _)⟩

/-- Global recovery also covers the trivial monoid and its empty spectrum. -/
def trivial_global_recovery : Sections PUnit ⊤ ≃* PUnit := globalEquiv PUnit

/-- The actual stalk of the coordinate section has its expected fraction value. -/
theorem coordinate_germ (p : Prime Free) :
    stalkEquiv Free p (germ Free ⊤ p (by trivial) (sectionOf Free ⊤ generator)) =
      PointedMonoidLocalization.of p.complement generator :=
  stalkEquiv_germ Free ⊤ p (by trivial) (sectionOf Free ⊤ generator)

/-- Killing the generator still induces a geometric map with local stalk maps. -/
theorem killing_affine_map_local : LocalStalkMaps (affineMap killGenerator) :=
  fun q => affineMap_stalk_isLocalHom killGenerator q

/-- Affine Hom recovery retains this pointed map rather than restricting to zero-reflecting maps. -/
theorem recover_killing_affine_map : globalMap (affineMap killGenerator) = killGenerator :=
  globalMap_affineMap killGenerator

/-- The zero-killing map has empty inverse image of the torus chart. -/
theorem killing_torus_preimage_empty :
    (comap killGenerator) ⁻¹' basicOpen generator = ∅ := by
  ext q
  change (killGenerator generator ∉ q) ↔ False
  rw [killGenerator_value]
  simp

/-- Locality is a substantive condition: localization at the generic point
makes a nonunit coordinate invertible. -/
theorem generic_localization_not_local :
    ¬ IsLocalHom (PointedMonoidLocalization.of (zeroPrime (A := Free)).complement) := by
  intro h
  letI := h
  have hu : IsUnit (PointedMonoidLocalization.of (zeroPrime (A := Free)).complement generator) :=
    (isUnit_of_iff zeroPrime generator).mpr generator_ne_zero
  exact generator_not_isUnit (hu.of_map _ _)

/-- Full affine recovery applies even when the target monoid is trivial. -/
def trivial_affine_hom_recovery : (Free →*₀ PUnit) ≃
    {F : sheafedSpace PUnit ⟶ sheafedSpace Free // LocalStalkMaps F} := affineHomEquiv

universe u

/-- Native sheafed-space gluing uses the pointed category's actual limits. -/
theorem glued_cover (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (x : D.toGlueData.glued) :
    ∃ (i : D.J) (y : D.U i), (D.toGlueData.ι i).hom.base y = x :=
  D.ι_jointly_surjective x

/-- Native stalk extensionality uses the constructed limits, colimits and
forgetful filtered-colimit preservation, without caller-supplied instances. -/
theorem stalk_ext {X Y : SheafedSpace PointedCommMonCat.{u}} (f g : X ⟶ Y)
    (h : f.hom.base = g.hom.base)
    (h' : ∀ x, f.hom.stalkMap x =
      (Y.presheaf.stalkCongr (h ▸ rfl)).hom ≫ g.hom.stalkMap x) : f = g :=
  SheafedSpace.hom_stalk_ext f g h h'

namespace PuncturedPlane
open PointedMonoidScheme TopologicalSpace
/-- The free pointed commutative monoid on the two coordinate generators. -/
abbrev M := WithZero (Multiplicative ℕ × Multiplicative ℕ)
def x : M := ((Multiplicative.ofAdd 1, 1) : Multiplicative ℕ × Multiplicative ℕ)
def y : M := ((1, Multiplicative.ofAdd 1) : Multiplicative ℕ × Multiplicative ℕ)
def killX : M →*₀ Initial.{0} := WithZero.lift'
  ((powersHom Initial.{0} 0).comp (MonoidHom.fst (Multiplicative ℕ) (Multiplicative ℕ)))
def killY : M →*₀ Initial.{0} := WithZero.lift'
  ((powersHom Initial.{0} 0).comp (MonoidHom.snd (Multiplicative ℕ) (Multiplicative ℕ)))
def pointX : Prime M := comap killX zeroPrime
def pointY : Prime M := comap killY zeroPrime
theorem x_mem : x ∈ pointX := by simp [pointX, killX, x, zeroPrime]
theorem y_mem : y ∈ pointY := by simp [pointY, killY, y, zeroPrime]
theorem y_not_mem : y ∉ pointX := by simp [pointX, killX, y, zeroPrime]
theorem x_not_mem : x ∉ pointY := by simp [pointY, killY, x, zeroPrime]
def plane := Scheme.affine (PointedCommMonCat.of M)
def puncturedOpen : Opens plane := principalOpen M x ⊔ principalOpen M y
/-- The union of the two coordinate principal opens. -/
def punctured := plane.restrict puncturedOpen
def chart : Bool → Opens punctured
  | false => (Opens.map (plane.ofRestrict puncturedOpen).toHom.hom.base).obj (principalOpen M x)
  | true => (Opens.map (plane.ofRestrict puncturedOpen).toHom.hom.base).obj (principalOpen M y)
instance : Nonempty punctured := ⟨⟨pointX, Or.inr y_not_mem⟩⟩
theorem chart_proper (b : Bool) : chart b ≠ ⊤ := by
  cases b
  · intro h
    have hp : (⟨pointX, Or.inr y_not_mem⟩ : punctured) ∈ chart false := by rw [h]; trivial
    exact hp x_mem
  · intro h
    have hp : (⟨pointY, Or.inl x_not_mem⟩ : punctured) ∈ chart true := by rw [h]; trivial
    exact hp y_mem
theorem chart_cover (p : punctured) : ∃ b, p ∈ chart b := by
  rcases p.property with hx | hy
  · exact ⟨false, hx⟩
  · exact ⟨true, hy⟩
/-- Neither proper coordinate open alone covers the union, obstructing affineness. -/
theorem nonaffine (A : PointedCommMonCat) : ¬ Nonempty (punctured ≅ Scheme.affine A) :=
  Scheme.not_affine_of_proper_open_cover punctured chart chart_proper chart_cover A

/-- Two rank-two affine charts glued along their nonaffine coordinate-open union. -/
def doubled := Scheme.double plane puncturedOpen

/-- Concrete gluing data, with every triple-overlap condition already proved. -/
def gluingData := plane.doubleData puncturedOpen

/-- The off-diagonal overlap in the actual gluing is exactly the punctured plane. -/
theorem overlap_is_punctured :
    (Scheme.glueOverlap gluingData (fun _ => plane.locallyAffine) ⟨false⟩ ⟨true⟩).toSheafedSpace =
      punctured.toSheafedSpace := rfl

/-- This nonaffine overlap is the actual intersection, in the scheme category. -/
def overlap_is_intersection :
    IsLimit (Scheme.gluePullbackCone gluingData (fun _ => plane.locallyAffine) ⟨false⟩ ⟨true⟩) :=
  Scheme.gluePullbackIsLimit gluingData (fun _ => plane.locallyAffine) ⟨false⟩ ⟨true⟩

/-- Both affine charts agree on the nonaffine overlap. -/
theorem chart_agreement :
    plane.ofRestrict puncturedOpen ≫ plane.doubleι puncturedOpen false =
      plane.ofRestrict puncturedOpen ≫ plane.doubleι puncturedOpen true :=
  Scheme.double_overlap plane puncturedOpen

/-- The genuinely nonaffine overlap is an auxiliary affine-open presentation. -/
def presentation : PointedMonoidBaseExtension.OpenPresentation :=
  ⟨PointedCommMonCat.of M, puncturedOpen⟩

def principalX : presentation.Principal := ⟨x, le_sup_left⟩
def principalY : presentation.Principal := ⟨y, le_sup_right⟩

/-- Ring extension retains the genuine intersection of the two coordinate charts. -/
theorem extended_chart_intersection :
    IsPullback
      (PointedMonoidBaseExtension.affineMap
        (presentation.restriction (presentation.meet principalX principalY) principalX
          (presentation.meet_le_left principalX principalY)))
      (PointedMonoidBaseExtension.affineMap
        (presentation.restriction (presentation.meet principalX principalY) principalY
          (presentation.meet_le_right principalX principalY)))
      (presentation.principalι principalX) (presentation.principalι principalY) :=
  presentation.meetIsPullback principalX principalY

/-- Descent preserves the identity on this nonaffine overlap. -/
theorem extended_identity :
    PointedMonoidBaseExtension.OpenPresentation.map (𝟙 presentation.toScheme) =
      𝟙 presentation.ordinary := presentation.map_id

/-- Global extension is constructed even for the double with its nonaffine overlap. -/
def globalExtension := PointedMonoidAtlasExtension.extension doubled

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic left chart supplies an actual affine-open index of the global construction. -/
def leftAtlasChart : PointedMonoidAtlasExtension.Chart doubled := by
  have := Scheme.doubleι_isOpenImmersion plane puncturedOpen false
  exact ⟨Scheme.openRange (plane.doubleι puncturedOpen false), PointedCommMonCat.of M,
    ⟨Scheme.isoOpenRange (plane.doubleι puncturedOpen false)⟩⟩

/-- This chart is an actual open immersion into the resulting ordinary scheme. -/
theorem extended_left_chart_isOpenImmersion : AlgebraicGeometry.IsOpenImmersion
    (PointedMonoidAtlasExtension.chartι doubled leftAtlasChart) :=
  PointedMonoidAtlasExtension.chartι_isOpenImmersion _ _

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Two contracted-ring affine planes glued along the ordinary punctured open.
The overlap is the contraction preimage of `D(x) ∪ D(y)`, not a chosen affine. -/
def ordinaryDouble := CategoryTheory.Limits.colimit
  (PointedMonoidAtlasExtension.Double.ringDiagram.{0} (PointedCommMonCat.of M) puncturedOpen)

/-- Ring extension commutes with this actual gluing along a nonaffine overlap. -/
def ordinaryDoubleComparison : ordinaryDouble ≅ globalExtension :=
  PointedMonoidAtlasExtension.Double.ringComparisonIso (PointedCommMonCat.of M) puncturedOpen

/-- Each affine plane inclusion is preserved by the nonaffine gluing comparison. -/
theorem ordinaryDoubleComparison_chart (b : Bool) :
    CategoryTheory.Limits.colimit.ι
      (PointedMonoidAtlasExtension.Double.ringDiagram.{0} (PointedCommMonCat.of M) puncturedOpen)
      (some ⟨b⟩) ≫ ordinaryDoubleComparison.hom =
    (PointedMonoidAtlasExtension.affineComparison (PointedCommMonCat.of M)).inv ≫
      PointedMonoidAtlasExtension.map (plane.doubleι puncturedOpen b) :=
  PointedMonoidAtlasExtension.Double.ringComparisonIso_chart _ _ b

/-- The actual two-principal-open cover of the punctured plane is retained as
primitive cover data, so the general alternate-cover comparison applies. -/
def principalCoverExtension : AlgebraicGeometry.Scheme.OpenCover
    (PointedMonoidAtlasExtension.extension punctured) :=
  PointedMonoidAtlasExtension.mapOpenCover (fun b => punctured.restrict (chart b)) punctured
    (fun b => punctured.ofRestrict (chart b)) (fun p => by
      obtain ⟨b, hb⟩ := chart_cover p
      exact ⟨b, ⟨p, hb⟩, rfl⟩)

/-- Ordinary descent through this genuine principal refinement recovers the
direct contraction-defined punctured open. -/
def principalCoverComparison : principalCoverExtension.gluedCover.glued ≅ presentation.ordinary :=
  PointedMonoidAtlasExtension.coverComparison
    (fun b => punctured.restrict (chart b)) punctured
    (fun b => punctured.ofRestrict (chart b)) (fun p => by
      obtain ⟨b, hb⟩ := chart_cover p
      exact ⟨b, ⟨p, hb⟩, rfl⟩) ≪≫ PointedMonoidAtlasExtension.presentationIso presentation

end PuncturedPlane

namespace RingExtension
open PointedMonoidBaseExtension

/-- The full pointed morphism class survives geometric extension, including
this map that kills the free generator. -/
theorem killing_map_recovery :
    OpenPresentation.map (OpenPresentation.restrictedMap
      (A := PointedCommMonCat.of Free) (B := PointedCommMonCat.of Free)
      killGenerator ⊤ ⊤ (by intro _ _; trivial)) =
      openMap killGenerator ⊤ ⊤ (by intro _ _; trivial) :=
  OpenPresentation.map_restrictedMap _ _ _ _

/-- A nonzero nilpotent still defines the empty open after ring extension. -/
theorem nilpotent_open_empty : openExtension (ZMod 4) (principalOpen (ZMod 4) 2) = ⊥ := by
  apply SetLike.coe_injective
  ext q
  change contraction (ZMod 4) q ∈ basicOpen (2 : ZMod 4) ↔ False
  rw [nilpotent_two_open_empty]
  rfl

/-- Ordinary extension preserves the coordinate-open inclusion into the
nonaffine punctured overlap. -/
theorem coordinate_inclusion_isOpenImmersion : AlgebraicGeometry.IsOpenImmersion
    (OpenPresentation.map (OpenPresentation.inclusion (PointedCommMonCat.of PuncturedPlane.M)
      (principalOpen PuncturedPlane.M PuncturedPlane.x) PuncturedPlane.puncturedOpen le_sup_left)) :=
  OpenPresentation.map_inclusion_isOpenImmersion _ _ _ _

/-- Global atlas extension recovers the ordinary extension of the genuinely
nonaffine punctured-plane presentation. -/
def punctured_global_recovery :
    PointedMonoidAtlasExtension.extension PuncturedPlane.presentation.toScheme ≅
      PuncturedPlane.presentation.ordinary :=
  PointedMonoidAtlasExtension.presentationIso _

/-- Recovery is compatible with every intrinsic map of this nonaffine open. -/
theorem punctured_global_recovery_natural
    (f : PuncturedPlane.presentation.toScheme ⟶ PuncturedPlane.presentation.toScheme) :
    PointedMonoidAtlasExtension.map f ≫ punctured_global_recovery.hom =
      punctured_global_recovery.hom ≫ OpenPresentation.map f :=
  PointedMonoidAtlasExtension.presentationComparison_natural f

/-- The trivial pointed affine remains empty under the global construction. -/
theorem global_trivial_empty : IsEmpty (PointedMonoidAtlasExtension.extension
    (OpenPresentation.toScheme ⟨PointedCommMonCat.of PUnit, ⊤⟩)) := by
  let P : OpenPresentation := ⟨PointedCommMonCat.of PUnit, ⊤⟩
  have : IsEmpty P.ordinary := ⟨fun q => isEmptyElim (contraction PUnit q.val)⟩
  exact ⟨fun x => isEmptyElim ((PointedMonoidAtlasExtension.presentationIso P).hom x)⟩

end RingExtension

namespace Products
open CategoryTheory CategoryTheory.Limits PointedMonoidScheme

/-- The actual nonaffine punctured plane admits the product pairing of its two
maps to the ambient plane, with both projections recovered. -/
def puncturedDiagonal : PuncturedPlane.punctured ⟶
    Scheme.affine ((PointedCommMonCat.of PuncturedPlane.M) ⨿ (PointedCommMonCat.of PuncturedPlane.M)) :=
  Scheme.pairToAffine (PuncturedPlane.plane.ofRestrict PuncturedPlane.puncturedOpen)
    (PuncturedPlane.plane.ofRestrict PuncturedPlane.puncturedOpen)

theorem puncturedDiagonal_fst : puncturedDiagonal ≫ Scheme.affineProductFst _ _ =
    PuncturedPlane.plane.ofRestrict PuncturedPlane.puncturedOpen := Scheme.pairToAffine_fst _ _

theorem puncturedDiagonal_snd : puncturedDiagonal ≫ Scheme.affineProductSnd _ _ =
    PuncturedPlane.plane.ofRestrict PuncturedPlane.puncturedOpen := Scheme.pairToAffine_snd _ _

/-- The product universal property quantifies over every intrinsic source. -/
def affineProductUniversal (A B : PointedCommMonCat) := Scheme.affineProductIsLimit A B

/-- The nonaffine double has a unique structural map to the intrinsic base. -/
theorem double_toBase_unique (f : PuncturedPlane.doubled ⟶ Scheme.baseScheme) :
    f = Scheme.toBase PuncturedPlane.doubled := Scheme.baseScheme_hom_ext _ _

/-- The pointed coproduct comparison uses the ordinary tensor product over integers. -/
def ringTensorComparison (A B : PointedCommMonCat) := coproductTensorIso A B

open scoped TensorProduct

/-- The coordinate product has the expected two independent pure tensors. -/
theorem coordinate_left_tensor :
    (coproductTensorIso (PointedCommMonCat.of Free) (PointedCommMonCat.of Free)).hom.hom
      (unit _ ((coprod.inl : PointedCommMonCat.of Free ⟶ _ ⨿ PointedCommMonCat.of Free) generator)) =
        unit Free generator ⊗ₜ[ℤ] (1 : Extension Free) := coproductTensorIso_inl_unit _ _ _

theorem coordinate_right_tensor :
    (coproductTensorIso (PointedCommMonCat.of Free) (PointedCommMonCat.of Free)).hom.hom
      (unit _ ((coprod.inr : PointedCommMonCat.of Free ⟶ PointedCommMonCat.of Free ⨿ _) generator)) =
        (1 : Extension Free) ⊗ₜ[ℤ] unit Free generator := coproductTensorIso_inr_unit _ _ _

/-- A coordinate can be killed after forming the product, while the other remains unchanged. -/
theorem kill_left_tensor :
    (tensorMap (A := PointedCommMonCat.of Free) (B := PointedCommMonCat.of Free)
      (A' := PointedCommMonCat.of Free) (B' := PointedCommMonCat.of Free) killGenerator (𝟙 _)).hom (unit Free generator ⊗ₜ[ℤ] (1 : Extension Free)) = 0 := by
  simp [tensorMap, Algebra.TensorProduct.map_tmul, map_unit, killGenerator_value]

/-- Products with the trivial pointed affine are empty, including a nonaffine other factor. -/
theorem empty_factor (X : PointedMonoidScheme.Scheme.{0}) : IsEmpty ((Scheme.affine (PointedCommMonCat.of PUnit)) ⨯ X : PointedMonoidScheme.Scheme) :=
  ⟨fun p => isEmptyElim (show Prime PUnit from
    (prod.fst : Scheme.affine (PointedCommMonCat.of PUnit) ⨯ X ⟶ _).toHom.hom.base p)⟩

/-- A product with two genuinely nonaffine factors is supplied by the global construction. -/
def nonaffineProduct := PuncturedPlane.punctured ⨯ PuncturedPlane.punctured

def nonaffineProductComparison : PointedMonoidAtlasExtension.extension nonaffineProduct ≅
    PointedMonoidAtlasExtension.extension PuncturedPlane.punctured ⨯
      PointedMonoidAtlasExtension.extension PuncturedPlane.punctured :=
  PointedMonoidAtlasExtension.productComparisonIso _ _

/-- The nonaffine diagonal is preserved with its actual product pairing. -/
theorem nonaffine_diagonal_extension :
    PointedMonoidAtlasExtension.map (prod.lift (𝟙 PuncturedPlane.punctured) (𝟙 PuncturedPlane.punctured)) ≫
      nonaffineProductComparison.hom = prod.lift (𝟙 _) (𝟙 _) := by
  unfold nonaffineProductComparison
  rw [PointedMonoidAtlasExtension.map_pairing, PointedMonoidAtlasExtension.map_id]

/-- The extended nonaffine product is a fiber product over the recovered integer base. -/
theorem nonaffine_product_over_integers :
    IsPullback
      (PointedMonoidAtlasExtension.map (Scheme.ProductAtlas.fst PuncturedPlane.punctured PuncturedPlane.punctured))
      (PointedMonoidAtlasExtension.map (Scheme.ProductAtlas.snd PuncturedPlane.punctured PuncturedPlane.punctured))
      (PointedMonoidAtlasExtension.toIntegerBase PuncturedPlane.punctured)
      (PointedMonoidAtlasExtension.toIntegerBase PuncturedPlane.punctured) :=
  PointedMonoidAtlasExtension.product_over_integers _ _

end Products

namespace AffineTorus

open PointedMonoidScheme

/-- A plane map can kill one coordinate while preserving the other. -/
def killFirst : PointedMonoidAffineSpace.Coordinates Bool →*₀
    PointedMonoidAffineSpace.Coordinates Bool :=
  (PointedMonoidAffineSpace.homEquiv Bool _).symm
    (fun b => if b then PointedMonoidAffineSpace.coordinate true else 0)

theorem killFirst_coordinates :
    killFirst (PointedMonoidAffineSpace.coordinate false) = 0 ∧
    killFirst (PointedMonoidAffineSpace.coordinate true) = PointedMonoidAffineSpace.coordinate true := by
  simp [killFirst]

/-- A free affine coordinate is not invertible, so torus points impose a real restriction. -/
theorem affine_coordinate_not_unit (i : Bool) :
    ¬ IsUnit (PointedMonoidAffineSpace.coordinate i) := by
  rw [PointedMonoidAffineSpace.isUnit_iff_eq_one]
  intro h
  have h' : (Finsupp.single i 1 : Bool →₀ ℕ) = 0 :=
    congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  have := congrArg (fun f : Bool →₀ ℕ => f i) h'
  simp at this

/-- The actual two-dimensional torus carries the native group structure. -/
example : GrpObj (PointedMonoidTorus.space (Fin 2)) := inferInstance

/-- The native action includes the origin and the coordinate axes. -/
example : ModObj (PointedMonoidTorus.space (Fin 2))
    (PointedMonoidAffineSpace.space (Fin 2)) := inferInstance

/-- The scaling equation applies to every affine test monoid, including the trivial one. -/
theorem scaling_coordinates (A : PointedCommMonCat) (i : Fin 2)
    (q : Scheme.affine A ⟶ PointedMonoidTorus.space (Fin 2) ⨯
      PointedMonoidAffineSpace.space (Fin 2)) :
    PointedMonoidAffineSpace.affinePoints (Fin 2) A (q ≫ PointedMonoidTorus.scaling (Fin 2)) i =
      (PointedMonoidTorus.affinePoints (Fin 2) A (q ≫ prod.fst) i : A) *
        PointedMonoidAffineSpace.affinePoints (Fin 2) A (q ≫ prod.snd) i :=
  PointedMonoidTorus.affinePoints_scaling q i

/-- No coordinates gives the actual terminal scheme in both families. -/
def affineZeroTerminal : IsTerminal (PointedMonoidAffineSpace.space (Fin 0)) :=
  PointedMonoidAffineSpace.zeroIsTerminal _

def torusZeroTerminal : IsTerminal (PointedMonoidTorus.space (Fin 0)) :=
  PointedMonoidTorus.zeroIsTerminal _

/-- One coordinate recovers the existing named affine and Laurent lines. -/
def affineOne : PointedMonoidAffineSpace.space (Fin 1) ≅ Scheme.affine (.of Free) :=
  PointedMonoidAffineSpace.rankOneIso 0

def torusOne : PointedMonoidTorus.space (Fin 1) ≅ Scheme.affine (.of Laurent) :=
  PointedMonoidTorus.rankOneIso 0

/-- Killing a plane coordinate agrees with ordinary polynomial evaluation. -/
theorem polynomial_zero_control :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) (fun _ : Fin 2 => (0 : ℤ)))
      (PointedMonoidAffineSpace.polynomialEquiv (Fin 2)
        (unit _ (PointedMonoidAffineSpace.coordinate (0 : Fin 2)))) = 0 := by
  rw [PointedMonoidAffineSpace.polynomialEquiv_coordinate, MvPolynomial.eval₂Hom_X']

/-- The zero monoid remains an admissible affine test object for torus points. -/
def trivialTorusPoints :
    (Scheme.affine (.of PUnit) ⟶ PointedMonoidTorus.space (Fin 2)) ≃ (Fin 2 → PUnitˣ) :=
  PointedMonoidTorus.affinePoints _ _

/-- Nilpotent coefficients remain admissible in the coordinate classification. -/
def nilpotentAffinePoints :
    (Scheme.affine (.of (ZMod 4)) ⟶ PointedMonoidAffineSpace.space (Fin 2)) ≃
      (Fin 2 → ZMod 4) := PointedMonoidAffineSpace.affinePoints _ _

/-- The ordinary image retains an actual native group-object structure. -/
example : GrpObj (PointedMonoidAtlasExtension.extension (PointedMonoidTorus.space (Fin 2))) :=
  PointedMonoidTorus.extendedGroupObject _

end AffineTorus

namespace ProjectiveLine

open PointedMonoidScheme PointedMonoidCoordinateLocalization

/-- Zero-dimensional coordinate localization is the whole chart. -/
theorem zero_coordinate_chart :
    PointedMonoidSheaf.principalOpen (PointedMonoidAffineSpace.Coordinates (Fin 0))
      (coordinateProduct (Fin 0)) = ⊤ := principalOpen_empty _

/-- The plane torus is the principal open D(xy), with its actual sheaf. -/
def planeTorusChart : PointedMonoidTorus.space (Fin 2) ≅
    (PointedMonoidAffineSpace.space (Fin 2)).restrict
      (PointedMonoidSheaf.principalOpen (PointedMonoidAffineSpace.Coordinates (Fin 2))
        (PointedMonoidAffineSpace.coordinate 0 * PointedMonoidAffineSpace.coordinate 1)) := by
  simpa only [coordinateProduct, Fin.prod_univ_two] using principalOpenIso (Fin 2)

/-- The Laurent overlap is nonempty; its point lies in both genuine charts. -/
def overlapPoint : PointedMonoidProjectiveLine.torus := PointedMonoidSpectrum.closedPoint

theorem overlap_point_agrees :
    (PointedMonoidProjectiveLine.chart false).toHom.hom.base
      (PointedMonoidProjectiveLine.overlap₀.toHom.hom.base overlapPoint) =
    (PointedMonoidProjectiveLine.chart true).toHom.hom.base
      (PointedMonoidProjectiveLine.overlapInf.toHom.hom.base overlapPoint) :=
  congrArg (fun f : PointedMonoidProjectiveLine.torus ⟶ PointedMonoidProjectiveLine.projectiveLine =>
    f.toHom.hom.base overlapPoint) PointedMonoidProjectiveLine.overlap_condition

/-- The actual overlap transition is not the identity coordinate map. -/
theorem inversionMap_ne_id : PointedMonoidProjectiveLine.inversionMap ≠ MonoidWithZeroHom.id Laurent := by
  intro h
  have he := congrArg (fun f : Laurent →*₀ Laurent => f laurentGenerator) h
  change (↑(Multiplicative.ofAdd (-1) : Multiplicative ℤ) : Laurent) =
    ↑(Multiplicative.ofAdd 1 : Multiplicative ℤ) at he
  have hn := congrArg Multiplicative.toAdd (WithZero.coe_injective he)
  norm_num at hn

/-- Ring extension recovers the previously constructed ordinary integral P¹. -/
def integralComparison : PointedMonoidAtlasExtension.extension PointedMonoidProjectiveLine.projectiveLine ≅
    OrdinaryProjectiveLine.projectiveLine ℤ := PointedMonoidProjectiveLine.comparisonIso

theorem integral_zero :
    PointedMonoidAtlasExtension.map PointedMonoidProjectiveLine.zero ≫ integralComparison.hom =
      PointedMonoidProjectiveLine.baseComparison.hom ≫ OrdinaryProjectiveLine.zero ℤ :=
  PointedMonoidProjectiveLine.zero_comparison

/-- The two zero-coordinate sections remain distinct after actual gluing. -/
theorem zero_ne_infinity : PointedMonoidProjectiveLine.zero ≠ PointedMonoidProjectiveLine.infinity :=
  PointedMonoidProjectiveLine.zero_ne_infinity

/-- The glued line is not merely another affine presentation. -/
theorem not_affine (A : PointedCommMonCat) :
    ¬ Nonempty (PointedMonoidProjectiveLine.projectiveLine ≅ Scheme.affine A) :=
  PointedMonoidProjectiveLine.not_affine A

end ProjectiveLine

namespace ProjectiveFan
open PointedMonoidProjectiveFan PointedMonoidProjectiveSpace

/-- The triple overlap has two independent integral coordinates. -/
def planeTripleCoordinates : exponentMonoid (Fin 3) Finset.univ ≃+
    Mixed (Fin 3) Finset.univ 0 := mixedEquiv (Fin 3) Finset.univ 0 (by simp)

/-- All dimensions use the same denominator-clearing localization theorem. -/
def coordinateIntersection (n : ℕ) (I J : Finset (Fin (n + 1))) (h : I ⊆ J)
    (i : Fin (n + 1)) (hi : i ∈ I) := localizationIso (Fin (n + 1)) h i hi

/-- The three homogeneous ratios satisfy the actual nontrivial cocycle equation. -/
example : ratio (Fin 3) 0 1 + ratio (Fin 3) 1 2 = ratio (Fin 3) 0 2 :=
  ratio_add (Fin 3) 0 1 2

/-- A singleton overlap index gives a genuine open immersion in every dimension. -/
example (n : ℕ) (i : Fin (n + 1)) (J : Finset (Fin (n + 1))) (hi : i ∈ J) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion
      (restriction (Fin (n + 1)) (Finset.singleton_subset_iff.mpr hi)).toHom :=
  restriction_isOpenImmersion (Fin (n + 1)) _ (Finset.singleton_nonempty i)

/-- P⁰ is the genuine terminal scheme, not a separately supplied affine model. -/
def projectiveZero : projectiveSpace 0 ≅ PointedMonoidScheme.Scheme.baseScheme := zeroDimensionalIso

/-- The plane's actual triple overlap is the pullback of its two double overlaps. -/
def planeTriplePullback :
    (intersection (Fin 3) ({0, 1} ∪ {0, 2})).toSheafedSpace ≅
      pullback (Gluing.arrow (Fin 3) 0 1) (Gluing.arrow (Fin 3) 0 2) :=
  Gluing.tripleIso (Fin 3) 0 1 2

/-- Native graded-polynomial Proj is recovered uniformly for every dimension. -/
def nativeProjectiveComparison (n : ℕ) :
    PointedMonoidAtlasExtension.extension (projectiveSpace n) ≅
      ProjectiveSpaceMonoidComparison.ordinaryProjective (Fin (n + 1)) :=
  ProjectiveSpaceMonoidComparison.comparisonIso (Fin (n + 1))

/-- All actual chart maps, including the plane's three charts, are preserved. -/
example (n : ℕ) (i : Fin (n + 1)) :
    PointedMonoidAtlasExtension.map (chart (Fin (n + 1)) i) ≫
        (nativeProjectiveComparison n).hom =
      (ProjectiveSpaceMonoidComparison.chartComparison (Fin (n + 1)) i).hom ≫
        ProjectiveSpaceMonoidComparison.nativeChart (Fin (n + 1)) i :=
  ProjectiveSpaceMonoidComparison.comparisonIso_chart _ _

/-- P¹ recovers the published named inversion-glued line. -/
def projectiveOne : projectiveSpace 1 ≅ PointedMonoidProjectiveLine.projectiveLine := lineComparisonIso

/-- The independent native Proj and named ordinary line agree through checked gluing. -/
def nativeProjectiveOne : ProjectiveSpaceMonoidComparison.ordinaryProjective (Fin 2) ≅
    OrdinaryProjectiveLine.projectiveLine ℤ := ProjectiveSpaceMonoidComparison.nativeLineIso

/-- The sole standard cone in dimension zero is the zero cone. -/
example : cone (Fin 1) {0} = ⊥ := by
  have h : ({0} : Finset (Fin 1)) = Finset.univ := by decide
  rw [h]
  exact cone_univ (Fin 1)

/-- The same rational fan covers every projective dimension. -/
example (n : ℕ) (f : Cocharacter (Fin (n + 1))) : ∃ i, f ∈ cone (Fin (n + 1)) {i} :=
  cones_complete _ f

/-- Distinct plane charts impose genuinely different regularity conditions. -/
example : ratio (Fin 3) 0 1 ∉ exponentMonoid (Fin 3) {1} := by
  intro h
  have hn := h 0 (by decide)
  norm_num [ratio_apply] at hn

/-- The plane triple-overlap cyclic maps satisfy the genuine gluing cocycle. -/
theorem planeTripleCocycle :
    Gluing.triple (Fin 3) 0 1 2 ≫ Gluing.triple (Fin 3) 1 2 0 ≫ Gluing.triple (Fin 3) 2 0 1 = 𝟙 _ :=
  (Gluing.data (Fin 3)).cocycle (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)

/-- Every finite-dimensional member carries the actual effective torus action. -/
example (n : ℕ) : ModObj (TorusAction.torus (Fin (n + 1)) 0) (projectiveSpace n) := inferInstance

/-- Coordinate permutations are genuine automorphisms in every dimension. -/
def projectivePermutation (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : projectiveSpace n ≅ projectiveSpace n :=
  permutationIso _ σ

/-- The all-dimensional construction retains the nonaffine projective-line control. -/
theorem projectiveOne_not_affine (A : PointedCommMonCat) :
    ¬ Nonempty (projectiveSpace 1 ≅ PointedMonoidScheme.Scheme.affine A) := by
  rintro ⟨e⟩
  exact PointedMonoidProjectiveLine.not_affine A ⟨lineComparisonIso.symm ≪≫ e⟩

end ProjectiveFan

namespace UnpointedComparison
open UnpointedMonoidComparison MonoidSheafZeroAdjoining TopologicalSpace

/-- The derived ordinary colimit interface handles the empty diagram. -/
example (F : Discrete PEmpty ⥤ CommMonCat) : Subsingleton (colimit F : CommMonCat) := inferInstance

/-- Affine recovery identifies actual pointed sheafed spaces, not only spectra. -/
def ordinaryAffineRecovery (M : Type) [CommMonoid M] :
    PointedMonoidSheaf.sheafedSpace (WithZero M) ≅ UnpointedMonoidSheaf.zeroAdjoinedSpace M :=
  UnpointedMonoidSheaf.affineSpaceIso M

/-- An old absorbing element stays distinct from the newly adjoined zero. -/
example : WithZero.coeMonoidHom (0 : ℕ) ≠ (0 : WithZero ℕ) := old_zero_ne_new_zero ℕ

/-- The independent empty prime survives adjoining zero. -/
example : (emptyPrime : UnpointedMonoidComparison.Prime ℕ).adjoin = PointedMonoidSpectrum.zeroPrime (A := WithZero ℕ) :=
  emptyPrime_adjoin

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

abbrev twoPoints : TopCat := TopCat.of Bool


/-- The ordinary trivial monoid sheaf on two discrete points. -/
def trivialPredicate : TopCat.LocalPredicate (fun _ : twoPoints => PUnit) where
  pred _ := True
  res _ _ _ := trivial
  locality _ _ := trivial

instance : IsMultiplicative trivialPredicate where
  one_mem _ := trivial
  mul_mem _ _ := trivial

/-- The section which is zero on one component and one on the other. -/
def mixedSection : ZeroSections trivialPredicate ⊤ := by
  refine ⟨fun x => if x.val then 1 else 0, ?_⟩
  intro x
  let V : Opens twoPoints := ⟨{x.val}, isOpen_discrete _⟩
  refine ⟨V, rfl, homOfLE le_top, ?_⟩
  cases hx : x.val with
  | false =>
    left
    intro y
    have hy : y.val = x.val := y.property
    change (if y.val then 1 else 0) = _
    simp [hy, hx]
  | true =>
    right
    refine ⟨1, ?_⟩
    intro y
    have hy : y.val = x.val := y.property
    change (if y.val then 1 else 0) = _
    simp [hy, hx]
    rfl

/-- Pointwise adjoining one global zero cannot produce the mixed section. -/
theorem mixedSection_not_raw : mixedSection ∉ Set.range (rawToSection trivialPredicate ⊤) := by
  rintro ⟨a, h⟩
  induction a using WithZero.recZeroCoe with
  | zero =>
    have e := congrArg (fun s => s.val ⟨true, trivial⟩) h
    exact zero_ne_one (by change (0 : WithZero PUnit) = 1 at e; exact e)
  | coe a =>
    have e := congrArg (fun s => s.val ⟨false, trivial⟩) h
    exact WithZero.coe_ne_zero (show (a.val ⟨false, trivial⟩ : WithZero PUnit) = 0 from e)

/-- Sheafification also identifies the two pointwise empty sections. -/
example : rawToSection trivialPredicate ⊥ 0 = rawToSection trivialPredicate ⊥ 1 :=
  raw_empty_same_image _

/-- The full restricted comparison uses actual locally affine schemes and maps. -/
example : UnpointedMonoidScheme.Scheme ≌ UnpointedMonoidScheme.ZeroAdjoinedScheme :=
  UnpointedMonoidScheme.equivalence

/-- An ordinary monoid with an absorbing element participates in scheme recovery. -/
def absorbingAffineRecovery := UnpointedMonoidScheme.ordinaryRecoveryIso.app
  (UnpointedMonoidScheme.Scheme.affine (CommMonCat.of ℕ))

/-- Inverting an old absorbing element still has a point: it is not the new zero. -/
example : PointedMonoidSpectrum.zeroPrime (A := WithZero ℕ) ∈
    PointedMonoidSpectrum.basicOpen (WithZero.coeMonoidHom (0 : ℕ)) := old_zero_ne_new_zero ℕ

/-- The empty scheme is locally zero-adjoined vacuously; it is not an ordinary
monoid affine, since every ordinary affine has the empty prime. -/
def emptyRestricted : UnpointedMonoidScheme.ZeroAdjoinedScheme.{0} where
  toScheme := PointedMonoidScheme.Scheme.affine (PointedCommMonCat.of PUnit)
  locallyZeroAdjoined x := isEmptyElim (show PointedMonoidSpectrum.Prime PUnit from x)

def emptyOrdinary : UnpointedMonoidScheme.Scheme :=
  UnpointedMonoidScheme.ZeroAdjoinedScheme.recover.obj emptyRestricted

instance : IsEmpty emptyOrdinary := ⟨fun x => isEmptyElim (show PointedMonoidSpectrum.Prime PUnit from x)⟩

/-- No ordinary monoid affine is empty, including the trivial ordinary monoid. -/
theorem emptyOrdinary_not_affine (M : CommMonCat) :
    ¬ Nonempty (emptyOrdinary ≅ UnpointedMonoidScheme.Scheme.affine M) := by
  rintro ⟨e⟩
  exact isEmptyElim (e.inv.toHom.hom.base (UnpointedMonoidComparison.emptyPrime (M := M)))

/-- The derived comparison includes the empty object and its actual sheaf. -/
def emptyRecovery := UnpointedMonoidScheme.pointedRecoveryInverseIso.app emptyRestricted

/-- The mixed disconnected section exists in the native sheafification. -/
def mixedNativeSection := ((comparisonIso trivialPredicate).inv.hom.app (Opposite.op ⊤)) mixedSection

example : (comparisonIso trivialPredicate).hom.hom.app (Opposite.op ⊤) mixedNativeSection = mixedSection := by
  exact congrArg (fun h => h.hom.app (Opposite.op ⊤) mixedSection) (comparisonIso trivialPredicate).inv_hom_id

/-- The unrestricted pointed geometry still contains generator-to-zero maps,
but their actual stalk maps exclude them from the unpointed comparison. -/
theorem killGenerator_not_unpointed :
    ¬ ∀ q, ReflectsZero ((PointedMonoidSheaf.affineMap killGenerator).hom.stalkMap q) := by
  intro h
  have hr := (UnpointedMonoidScheme.affineMap_reflectsZero_iff
    (CommMonCat.of (Multiplicative ℕ)) (CommMonCat.of (Multiplicative ℕ)) killGenerator).mp h
  exact generator_ne_zero (hr generator killGenerator_value)

/-- Even the excluded map has genuine affine refinements; zero reflection is
an extra arrow condition, not an assumption needed to construct charts. -/
example : Nonempty (UnpointedMonoidScheme.ZeroAdjoinedScheme.AffineRefinement
    (X := UnpointedMonoidScheme.ZeroAdjoinedScheme.affine (CommMonCat.of (Multiplicative ℕ)))
    (Y := UnpointedMonoidScheme.ZeroAdjoinedScheme.affine (CommMonCat.of (Multiplicative ℕ)))
    (PointedMonoidScheme.Scheme.affineMap killGenerator) (PointedMonoidSpectrum.zeroPrime (A := Free))) :=
  UnpointedMonoidScheme.ZeroAdjoinedScheme.nonempty_affineRefinement _ _

end UnpointedComparison

end Examples.PointedMonoidGeometry
