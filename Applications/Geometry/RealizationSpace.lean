import Applications.Geometry.RealizationFamily
import Applications.Geometry.OrderedAffinePoints

/-! # Representability and the map forgetting the fixed basis conditions -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory BandAffineMaps BandScheme BandScalarSheaf
universe u
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients
variable {E : Type u} {r : ℕ} {j k l : Fin r → E} {U : Set (Fin r → E)}
  {S T : BandSpace.Scheme.{u}}

abbrev space (j : Fin r → E) (U : Set (Fin r → E)) := affine (RealizationAlgebra j U)

abbrev scheme (j : Fin r → E) (U : Set (Fin r → E)) := affineBase (RealizationAlgebra j U)

def classification (hj : j ∈ U) (S : BandSpace.Scheme.{u}) :
    (S.space ⟶ space j U) ≃ Classes U S.space.enrichment.sheaf :=
  (affineTargetEquiv S.locallyAffine).trans ((homEquiv j U).trans (familyEquiv hj S.space.enrichment.sheaf))

theorem classification_natural (hj : j ∈ U) (f : S.space ⟶ T.space) (g : T.space ⟶ space j U) :
    classification hj S (f ≫ g) = pullback (ScalarMap.ofSpaceMap f) (classification hj T g) := by
  change familyEquiv hj S.space.enrichment.sheaf (homEquiv j U (bandGlobalPull (f ≫ g))) = _
  rw [bandGlobalPull_comp,homEquiv_natural]
  have h := familyEquiv_naturality (O := T.space.enrichment.sheaf)
    (homEquiv j U (bandGlobalPull g)) hj (ScalarMap.ofSpaceMap f)
  rw [ScalarMap.app_self] at h
  exact h

instance projection_mono (j : Fin r → E) (U : Set (Fin r → E)) :
    Mono (specMap (projection j U)) where
  right_cancellation {Z} f g h := by
    apply band_hom_ext
    have he := congrArg bandGlobalPull h
    rw [bandGlobalPull_target,bandGlobalPull_target] at he
    apply NullIdeal.hom_ext
    intro a
    exact congrArg (fun m : Hom (PatchAlgebra j U) (Z.enrichment.obj ⊤) => m a) he

def pivotIso (hj : j ∈ U) (hk : k ∈ U) : space j U ≅ space k U where
  hom := specMap (transition j hk)
  inv := specMap (transition k hj)
  hom_inv_id := by rw [← specMap_comp,transition_comp,transition_self,specMap_id]
  inv_hom_id := by rw [← specMap_comp,transition_comp,transition_self,specMap_id]

theorem pivotIso_comp (hj : j ∈ U) (hk : k ∈ U) (hl : l ∈ U) :
    pivotIso hj hk ≪≫ pivotIso hk hl = pivotIso hj hl := by
  apply Iso.ext
  change specMap _ ≫ specMap _ = specMap _
  rw [← specMap_comp,transition_comp]

variable [Finite E]

def ambient (j : Fin r → E) (U : Set (Fin r → E)) : space j U ⟶ geometry E r :=
  specMap (projection j U) ≫ patchι j U ≫ geometryChart j

instance ambient_mono (j : Fin r → E) (U : Set (Fin r → E)) : Mono (ambient j U) := by
  unfold ambient
  infer_instance

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

theorem specMap_ambient (f : Hom (RealizationAlgebra j U) B) :
    specMap f ≫ ambient j U = realize (homEquiv j U f).chart := by
  rw [ambient,patchι,← Category.assoc,← specMap_comp,← Category.assoc,← specMap_comp,realize]
  congr 2
  apply (chartHomEquiv j).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem ambient_universal (j : Fin r → E) (U : Set (Fin r → E)) :
    ambient j U = realize (homEquiv j U (Hom.id _)).chart := by
  simpa only [specMap_id,Category.id_comp] using specMap_ambient (Hom.id (RealizationAlgebra j U))

theorem pivotIso_ambient (hj : j ∈ U) (hk : k ∈ U) :
    (pivotIso hj hk).hom ≫ ambient k U = ambient j U := by
  change specMap (transition j hk) ≫ _ = _
  rw [specMap_ambient,transition,Equiv.apply_symm_apply,ambient_universal]
  exact (realize_normalize (homEquiv j U (Hom.id _)).chart
    ((homEquiv j U (Hom.id _)).val.property k hk)).symm

theorem classification_identity (hj : j ∈ U) :
    classificationEquiv E r (scheme j U) (classification hj (scheme j U) (𝟙 _)).val =
      ambient j U := by
  rw [ambient_universal,← affinePointEquiv_chart]
  rfl

/-- The ambient map really forgets the frame and vanishing conditions. -/
theorem classification_ambient (hj : j ∈ U) (f : S.space ⟶ space j U) :
    classificationEquiv E r S (classification hj S f).val = f ≫ ambient j U := by
  have h := classification_natural (S := S) (T := scheme j U) hj f (𝟙 _)
  rw [Category.comp_id] at h
  rw [h,← classification_identity hj]
  exact classificationEquiv_naturality (E := E) (r := r) (S := S) (T := scheme j U) f
    (classification hj (scheme j U) (𝟙 _)).val

theorem classification_pivot (hj : j ∈ U) (hk : k ∈ U) (f : S.space ⟶ space j U) :
    classification hk S (f ≫ (pivotIso hj hk).hom) = classification hj S f := by
  apply Subtype.ext
  apply (classificationEquiv E r S).injective
  rw [classification_ambient,classification_ambient,Category.assoc,pivotIso_ambient]

theorem factors_iff (hj : j ∈ U) (A : Family E r S.space.enrichment.sheaf) :
    (∃ f : S.space ⟶ space j U, f ≫ ambient j U = A.classifier (S := S)) ↔ Fixed U A := by
  constructor
  · rintro ⟨f,h⟩
    have he : (classification hj S f).val = Quotient.mk _ A :=
      (classificationEquiv E r S).injective ((classification_ambient hj f).trans h)
    have hp := (classification hj S f).property
    rw [he] at hp
    exact hp
  intro h
  let q : Classes U S.space.enrichment.sheaf := ⟨Quotient.mk _ A,h⟩
  refine ⟨(classification hj S).symm q,?_⟩
  rw [← classification_ambient hj,Equiv.apply_symm_apply]
  rfl

end Applications.Matroid.PluckerBand.Realization
