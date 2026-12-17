import Applications.Matroid.OrbitDescent

/-! # The smallest field of definition of a labelled rescaling class -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.RescalingClasses
open Coefficients ExchangeNormalization
variable {E k K : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [Field k] [Field K] (L : BasisListing M r) (a : RescalingClasses M r K)

/-- Adjoin the signed ratios to the prime field inside the given ambient field. -/
def fieldOfDefinition : Subfield K :=
  Subfield.closure ((fun Q ↦ (crossRatio L a Q).val) '' {Q | Q.Nondegenerate})

private theorem unit_range (f : k →+* K) (u : Kˣ) :
    u ∈ (Hom.ofRingHom f).onUnits.range ↔ u.val ∈ f.fieldRange := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  rintro ⟨x,hx⟩
  have hn : x ≠ 0 := by
    intro h
    exact u.ne_zero (hx.symm.trans (h ▸ f.map_zero))
  exact ⟨Units.mk0 x hn,Units.ext hx⟩

/-- A fixed embedding is part of the descent question. -/
theorem field_descent_iff (f : k →+* K) :
    a ∈ Set.range (map (Hom.ofRingHom f)) ↔ fieldOfDefinition L a ≤ f.fieldRange := by
  have hr : ∀ s : Multiset k, IsNull (s.map (Hom.ofRingHom f)) → IsNull s := by
    intro s hs
    change (s.map f).sum = 0 at hs
    rw [← map_multiset_sum f] at hs
    exact f.injective (hs.trans f.map_zero.symm)
  rw [mem_range_iff_ratios L _ f.injective hr,fieldOfDefinition,Subfield.closure_le,
    Set.image_subset_iff]
  exact forall_congr' fun Q ↦ imp_congr_right fun _ ↦ unit_range f _

theorem fieldOfDefinition_le_iff (S : Subfield K) :
    fieldOfDefinition L a ≤ S ↔ ∃! b, map (Hom.ofRingHom S.subtype) b = a := by
  have he : S.subtype.fieldRange = S := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h ↦ ⟨⟨x,h⟩,rfl⟩⟩
  have h := field_descent_iff L a S.subtype
  rw [he] at h
  rw [← h]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,hb,fun _ h ↦ map_injective L _ S.subtype.injective (h.trans hb.symm)⟩
  exact ExistsUnique.exists

theorem fieldOfDefinition_listing (L' : BasisListing M r) :
    fieldOfDefinition L a = fieldOfDefinition L' a := by
  apply le_antisymm
  · rw [fieldOfDefinition_le_iff,← fieldOfDefinition_le_iff L']
  rw [fieldOfDefinition_le_iff,← fieldOfDefinition_le_iff L]

theorem descends : ∃! b, map (Hom.ofRingHom (fieldOfDefinition L a).subtype) b = a :=
  (fieldOfDefinition_le_iff L a _).mp le_rfl

end Applications.Matroid.RescalingClasses
