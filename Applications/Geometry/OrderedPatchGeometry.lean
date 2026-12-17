import Applications.Geometry.BandFiniteLocalization
import Applications.Geometry.BandOpenAtlas
import Applications.Matroid.OrderedOverlaps

/-! # Ordered Plücker patches as open subspaces of affine charts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory PointedMonoidSpectrum
universe u
namespace Applications.Matroid.PluckerBand
open Coefficients BandScheme
variable {E : Type u} {r : ℕ} {U V W : Set (Fin r → E)} {j k l : Fin r → E}

abbrev chartSpace (j : Fin r → E) := affine (ChartAlgebra j)
abbrev patchSpace (j : Fin r → E) (U : Set (Fin r → E)) := affine (PatchAlgebra j U)

def patchι (j : Fin r → E) (U : Set (Fin r → E)) : patchSpace j U ⟶ chartSpace j :=
  specMap (BandLocalization.unit _)

/-- Change normalization and forget denominators in one map. The source
and target index sets may present the same finite set in different orders. -/
def patchMap (j : Fin r → E) (hk : k ∈ V) (h : U ⊆ V) :
    patchSpace j V ⟶ patchSpace k U :=
  specMap (transition j hk) ≫ specMap (restrictPatch k h)

theorem patchMap_comp (j : Fin r → E) (hk : k ∈ W) (h : V ⊆ W) (hl : l ∈ V) (g : U ⊆ V) :
    patchMap j hk h ≫ patchMap k hl g = patchMap j (h hl) (g.trans h) := by
  unfold patchMap
  rw [Category.assoc,← Category.assoc (specMap (restrictPatch k h)),← specMap_comp,
    transition_restriction,specMap_comp,← Category.assoc,← Category.assoc,← specMap_comp,
    transition_comp,Category.assoc,← specMap_comp,restrictPatch_comp]

theorem patchMap_same (hj : j ∈ V) (h : U ⊆ V) :
    patchMap j hj h = specMap (restrictPatch j h) := by
  rw [patchMap,transition_self,specMap_id,Category.id_comp]

theorem patchMap_self (hj : j ∈ U) : patchMap j hj (Set.Subset.refl U) = 𝟙 _ := by
  have he : restrictPatch j (Set.Subset.refl U) = Hom.id _ := by
    apply (patchHomEquiv j U).injective
    rw [restrictPatch,Equiv.apply_symm_apply]
    rfl
  rw [patchMap_same,he,specMap_id]

theorem patchMap_fac (hj : j ∈ V) (h : U ⊆ V) :
    patchMap j hj h ≫ patchι j U = patchι j V := by
  rw [patchMap_same,patchι,← specMap_comp,restrictPatch_unit]
  rfl

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- The whole affine test factors exactly when each selected minor is
a unit in its global band. This works even for infinitely many minors. -/
theorem factors_patch_iff (f : affine B ⟶ chartSpace j) :
    (∃ g : affine B ⟶ patchSpace j U, g ≫ patchι j U = f) ↔
      ∀ i ∈ U, IsUnit (globalHom f (chartCoordinate j i)) := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [patchι,globalHom_comp,globalHom_specMap]
    exact (patchHomEquiv j U (globalHom g)).property
  intro hu
  let p : Patch j U B := ⟨chartHomEquiv j (globalHom f),hu⟩
  let a := (patchHomEquiv j U).symm p
  have he : a.comp (BandLocalization.unit (denominators j U)) = globalHom f := by
    apply (chartHomEquiv j).injective
    exact congrArg Subtype.val ((patchHomEquiv j U).apply_symm_apply p)
  exact ⟨specMap a,by rw [patchι,← specMap_comp,he,specMap_globalHom]⟩

theorem factors_pair_iff (f : affine B ⟶ chartSpace j) (k : Fin r → E) :
    (∃ g : affine B ⟶ patchSpace j {j,k}, g ≫ patchι j {j,k} = f) ↔
      IsUnit (globalHom f (chartCoordinate j k)) := by
  rw [factors_patch_iff]
  simp

variable [Finite E]

instance patchι_open (j : Fin r → E) (U : Set (Fin r → E)) :
    BandSpace.IsOpenImmersion (patchι j U) := by
  rw [← (Set.toFinite U).coe_toFinset]
  exact BandScheme.finiteLocalization_open (chartCoordinate j) _

theorem mem_patch_range (q : Prime (ChartAlgebra j)) :
    q ∈ Set.range (patchι j U).hom.hom.base ↔ ∀ i ∈ U, q ∈ basicOpen (chartCoordinate j i) := by
  rw [← (Set.toFinite U).coe_toFinset]
  exact mem_finiteLocalization_range (chartCoordinate j) _ q

theorem patch_range_mono (j : Fin r → E) (h : U ⊆ V) :
    Set.range (patchι j V).hom.hom.base ⊆ Set.range (patchι j U).hom.hom.base :=
  fun _ hq => (mem_patch_range _).mpr fun i hi => (mem_patch_range _).mp hq i (h hi)

theorem patchMap_lift (hj : j ∈ V) (h : U ⊆ V) :
    patchMap j hj h = BandSpace.liftOpen (patchι j U) (patchι j V) (patch_range_mono j h) := by
  apply (cancel_mono (patchι j U)).mp
  rw [patchMap_fac,BandSpace.liftOpen_fac]

end Applications.Matroid.PluckerBand
