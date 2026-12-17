import Applications.Matroid.WeakFoundation

/-! # Comparing the weak and strong normalization retracts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.WeakFoundation
open Coefficients ExchangeNormalization PluckerBand PluckerBand.WeakRealization
open PluckerBand.Realization (bases UniversalIdyll)
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)
  {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

local notation "S" => UniversalIdyll hE hi
local notation "W" => Universal hE hi
local notation "B" => StrongFoundation.Carrier hE hi c
local notation "D" => Carrier hE hi c
local notation "P" => Subtype.val (universal hE hi)
local notation "u" => WeakRescalingClasses.ofRep P (Subtype.property (universal hE hi))

def inverse : Hom (ShortNull S) W := (short_inverse hE hi).choose

theorem left : (inverse hE hi).comp (shortComparison hE hi) = Hom.id W :=
  (short_inverse hE hi).choose_spec.1

theorem right : (shortComparison hE hi).comp (inverse hE hi) = Hom.id (ShortNull S) :=
  (short_inverse hE hi).choose_spec.2

def inclusion : Hom D W :=
  (inverse hE hi).comp (ShortNull.map (StrongFoundation.inclusion hE hi c))

def project : Hom W D :=
  (ShortNull.map (StrongFoundation.project hE hi c)).comp (shortComparison hE hi)

theorem project_inclusion : (project hE hi c).comp (inclusion hE hi c) = Hom.id D := by
  rw [project,inclusion,Hom.comp_assoc,← Hom.comp_assoc (shortComparison hE hi),right,Hom.id_comp,
    ← ShortNull.map_comp,StrongFoundation.project_inclusion,ShortNull.map_id]

/-- The normalization on W is conjugate to the original endomorphism
on S with its short-generated ideal. -/
theorem intertwine :
    (shortComparison hE hi).comp ((inclusion hE hi c).comp (project hE hi c)) =
      (ShortNull.map (StrongFoundation.endomorphism hE hi c)).comp (shortComparison hE hi) := by
  rw [inclusion,project,← Hom.comp_assoc,← Hom.comp_assoc (shortComparison hE hi),right,Hom.id_comp,
    ← Hom.comp_assoc,← ShortNull.map_comp,StrongFoundation.inclusion_project]

theorem fixed_iff (x : W) :
    inclusion hE hi c (project hE hi c x) = x ↔ ∃ y : D, inclusion hE hi c y = x := by
  refine ⟨fun h ↦ ⟨_,h⟩,?_⟩
  rintro ⟨y,rfl⟩
  exact congrArg (inclusion hE hi c)
    (congrArg (fun f : Hom D D ↦ f y) (project_inclusion hE hi c))

theorem null_iff (t : Multiset D) :
    IsNull t ↔ IsNull (t.map (inclusion hE hi c)) :=
  Hom.null_of_split _ (project hE hi c) (project_inclusion hE hi c) _

private theorem universal_extension :
    StrongCoefficientMatroid.map (LongNull.transfer (inverse hE hi))
      (Realization.universal hE hi).val = LongNull.strongEquiv P := by
  apply StrongCoefficientMatroid.toWeak_injective
  rw [StrongCoefficientMatroid.toWeak_map,LongNull.toWeak,← comparison_universal,
    ← WeakCoefficientMatroid.map_comp,← forget_shortComparison,
    ← Hom.comp_assoc,← LongNull.transfer_square,Hom.comp_assoc,left,Hom.comp_id]
  rfl

theorem inclusion_orbit :
    WeakRescalingClasses.map (inclusion hE hi c) (orbit hE hi c) = u := by
  rw [← homEquiv_apply]
  have h := StrongFoundation.restrict hE hi c (LongNull.transfer (inverse hE hi))
  refine h.trans (RescalingClasses.eq_iff.mpr ⟨1,?_⟩)
  rw [one_smul]
  exact (universal_extension hE hi).symm

theorem project_orbit : WeakRescalingClasses.map (project hE hi c) u = orbit hE hi c := by
  rw [← inclusion_orbit hE hi c,← WeakRescalingClasses.map_comp,project_inclusion,
    WeakRescalingClasses.map_id]

theorem restrict (f : Hom W F) :
    homEquiv hE hi c (f.comp (inclusion hE hi c)) =
      WeakRescalingClasses.ofRep (classify hE hi f).val (classify hE hi f).property := by
  rw [homEquiv_apply,WeakRescalingClasses.map_comp,inclusion_orbit,WeakRescalingClasses.map_ofRep]
  rfl

theorem restrict_eq_iff (f g : Hom W F) :
    f.comp (inclusion hE hi c) = g.comp (inclusion hE hi c) ↔
      ∃ t : E → Fˣ, t • (classify hE hi g).val = (classify hE hi f).val := by
  rw [← (homEquiv hE hi c).injective.eq_iff,restrict,restrict,WeakRescalingClasses.eq_iff]

theorem inclusion_compare (hj : j ∈ bases M) (d : Choice M M.eRank.toNat) :
    (inclusion hE hj d).comp (compare hE hi c hj d) =
      (pivot hE hj hi).comp (inclusion hE hi c) := by
  apply (homEquiv hE hi c).injective
  rw [homEquiv_natural,homEquiv_apply,compare_orbit,inclusion_orbit,
    homEquiv_natural,homEquiv_apply,inclusion_orbit,WeakRescalingClasses.map_ofRep,
    WeakRescalingClasses.eq_iff]
  exact ⟨1,by rw [one_smul]; exact pivot_universal hE hj hi⟩

private theorem long_of_generated (h : ∀ t : Multiset B, IsNull t → ShortNull.Generated t) :
    (P).Long := by
  let a : Hom B D :=
    { toMonoidWithZeroHom := MonoidWithZeroHom.id B
      map_null := fun {t} ht ↦ (Multiset.map_id t).symm ▸ h t ht }
  let f := (inclusion hE hi c).comp a
  let g := f.comp (StrongFoundation.project hE hi c)
  let Q := StrongCoefficientMatroid.map g (Realization.universal hE hi).val
  have hn : Q.toWeak.native = M := by
    rw [StrongCoefficientMatroid.native_toWeak]
    exact (StrongCoefficientMatroid.native_map g _).trans (Realization.universal hE hi).property
  have he : WeakRescalingClasses.ofRep Q.toWeak hn = u := by
    rw [← inclusion_orbit hE hi c,← homEquiv_apply]
    have ht : LongNull.transfer (inclusion hE hi c) = (LongNull.inclusion W).comp f := rfl
    change _ = StrongFoundation.homEquiv hE hi c (LongNull.transfer (inclusion hE hi c))
    rw [ht,StrongFoundation.homEquiv_apply,StrongFoundation.orbit,← RescalingClasses.map_comp,
      RescalingClasses.map_ofRep,WeakRescalingClasses.ofRep,RescalingClasses.eq_iff]
    refine ⟨1,?_⟩
    rw [one_smul,Hom.comp_assoc,StrongCoefficientMatroid.map_comp]
    apply StrongCoefficientMatroid.toWeak_injective
    rw [StrongCoefficientMatroid.toWeak_map,LongNull.toWeak]
    rfl
  obtain ⟨t,ht⟩ := WeakRescalingClasses.eq_iff.mp he
  exact (WeakCoefficientMatroid.long_smul _ t).mp ⟨Q,ht.symm⟩

/-- No long relation is lost on the fixed elements exactly when none
is lost on the full universal object. -/
theorem generated_iff :
    (∀ t : Multiset B, IsNull t → ShortNull.Generated t) ↔ Invertible hE hi := by
  refine ⟨fun h ↦ (invertible_iff hE hi).mpr (long_of_generated hE hi c h),?_⟩
  intro h t ht
  apply (ShortNull.split_iff _ _ (StrongFoundation.project_inclusion hE hi c) t).mpr
  exact (invertible_iff_generated hE hi).mp h _ ((StrongFoundation.inclusion hE hi c).map_null ht)

end Applications.Matroid.WeakFoundation
