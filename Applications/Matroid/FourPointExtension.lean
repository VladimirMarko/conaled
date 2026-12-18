import Applications.Matroid.FourPointRoots
import Applications.Matroid.RatioFrobenius

/-! # A common field of definition for the roots of a four-point fibre -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients IntermediateField
variable {k K : Type*} [Field k] [Field K] (f : k →+* K)

def extend (x : Parameter k) : Parameter K :=
  ⟨f x.val,fun h => x.property.1 (f.injective (h.trans f.map_zero.symm)),
    fun h => x.property.2 (f.injective (h.trans f.map_one.symm))⟩

theorem extend_invariant (x : Parameter k) : invariant (extend f x) = f (invariant x) := by
  simp [invariant,extend,map_div₀]

theorem extend_transform (x : Parameter k) (σ : Equiv.Perm (Fin 3)) :
    extend f (transform σ x) = transform σ (extend f x) := by
  rcases six_cases σ with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Subtype.ext_iff,extend,transform_mul,transform_exchange,transform_reciprocal]

theorem extend_strong (o : StrongOrbits k) :
    strongEquiv (mapStrong (Hom.ofRingHom f) o) = extend f (strongEquiv o) := by
  have h := strongPairEquiv_field (mapStrong (Hom.ofRingHom f) o)
  rw [mapStrong,Equiv.apply_symm_apply] at h
  exact Subtype.ext ((congrArg Prod.fst h.symm).trans
    (congrArg f (congrArg Prod.fst (strongPairEquiv_field o))))

theorem extend_range (x : Parameter K) :
    x ∈ Set.range (extend f) ↔ x.val ∈ Set.range f := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,rfl⟩
  rintro ⟨u,hu⟩
  have hx : u ≠ 0 := fun h => x.property.1 (by rw [← hu,h,map_zero])
  have hy : u ≠ 1 := fun h => x.property.2 (by rw [← hu,h,map_one])
  exact ⟨⟨u,hx,hy⟩,Subtype.ext hu⟩

theorem labelled_iff (x : Parameter K) :
    strongEquiv.symm x ∈ Set.range (mapStrong (Hom.ofRingHom f)) ↔ x.val ∈ Set.range f := by
  constructor
  · rintro ⟨o,ho⟩
    exact ⟨(strongEquiv o).val,congrArg Subtype.val
      ((extend_strong f o).symm.trans (by rw [ho,Equiv.apply_symm_apply]))⟩
  rw [← extend_range]
  rintro ⟨t,rfl⟩
  refine ⟨strongEquiv.symm t,strongEquiv.injective ?_⟩
  rw [extend_strong,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- A single root over the source realizes every ordering in the fibre. -/
theorem invariant_range {a : k} (x : Parameter K) (ha : invariant x = f a) :
    a ∈ Set.range unlabelledInvariant ↔ x.val ∈ Set.range f := by
  rw [mem_range_unlabelledInvariant]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,_,ht⟩ := (root_iff a y).mp hy
    obtain ⟨σ,hσ⟩ := (invariant_eq_iff (extend f t) x).mp (by rw [extend_invariant,ht,ha])
    exact ⟨(transform σ t).val,congrArg Subtype.val ((extend_transform f t σ).trans hσ)⟩
  rw [← extend_range]
  rintro ⟨t,he⟩
  exact ⟨t.val,(root_iff _ _).mpr ⟨t,rfl,f.injective (by rw [← extend_invariant,he,ha])⟩⟩

variable (k) [Algebra k K]

theorem extension_le (x : Parameter K) (S : IntermediateField k K) :
    adjoin k {x.val} ≤ S ↔ strongEquiv.symm x ∈ Set.range
      (mapStrong (Hom.ofRingHom S.toSubfield.subtype)) := by
  rw [labelled_iff,adjoin_simple_le_iff]
  exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,h⟩; rw [← h]; exact y.property⟩

theorem extension_mono {x y : Parameter K} (he : invariant x = invariant y) :
    adjoin k {y.val} ≤ adjoin k {x.val} := by
  obtain ⟨σ,rfl⟩ := (invariant_eq_iff x y).mp he
  rw [adjoin_simple_le_iff]
  let S := adjoin k {x.val}
  have hx : x.val ∈ S := subset_adjoin k _ (Set.mem_singleton _)
  have h : (transform σ x).val ∈ Set.range (fun τ => (transform τ x).val) := ⟨σ,rfl⟩
  rw [transform_range] at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h|h|h|h <;> rw [h]
  · exact hx
  · exact S.sub_mem S.one_mem hx
  · exact S.inv_mem hx
  · exact S.inv_mem (S.sub_mem S.one_mem hx)
  · exact S.div_mem (S.sub_mem hx S.one_mem) hx
  exact S.div_mem hx (S.sub_mem hx S.one_mem)

theorem extension_eq {x y : Parameter K} (he : invariant x = invariant y) :
    adjoin k {y.val} = adjoin k {x.val} :=
  le_antisymm (extension_mono k he) (extension_mono k he.symm)

theorem least_root_field (x : Parameter K) (S : IntermediateField k K) :
    adjoin k {x.val} ≤ S ↔ ∃ y ∈ S, (fiberPolynomial (invariant x)).IsRoot y := by
  constructor
  · intro h
    exact ⟨x.val,adjoin_simple_le_iff.mp h,(root_iff _ _).mpr ⟨x,rfl,rfl⟩⟩
  rintro ⟨y,hy,hr⟩
  obtain ⟨t,rfl,he⟩ := (root_iff _ _).mp hr
  rw [extension_eq k he,adjoin_simple_le_iff]
  exact hy

section
open RescalingClasses
variable {P : StrongCoefficientMatroid K (Fin 4) 2} (hP : Uniform P.native)
include hP

omit [Algebra k K] in
theorem fixed_support_iff :
    ofRep P rfl ∈ Set.range (RescalingClasses.map (Hom.ofRingHom f)) ↔
      (strongEquiv (strongOrbit hP)).val ∈ Set.range f := by
  rw [← labelled_iff,Equiv.symm_apply_apply]
  let i := Hom.ofRingHom f
  constructor
  · rintro ⟨b,hb⟩
    induction b using Quotient.inductionOn with
    | _ Q =>
      have hQ : Uniform Q.val.native := by rwa [Q.property]
      refine ⟨strongOrbit hQ,?_⟩
      rw [mapStrong_apply]
      change RescalingClasses.map i (ofRep Q.val Q.property) = _ at hb
      rw [map_ofRep,RescalingClasses.eq_iff] at hb
      exact Quotient.sound (MulAction.mem_orbit_iff.mpr hb)
  rintro ⟨b,hb⟩
  induction b using Quotient.inductionOn with
  | _ Q =>
    change mapStrong i (strongOrbit Q.property) = _ at hb
    rw [mapStrong_apply] at hb
    have he : StrongCoefficientMatroid.map i Q.val ∈ MulAction.orbit (Fin 4 → Kˣ) P :=
      Quotient.exact hb
    obtain ⟨t,ht⟩ := MulAction.mem_orbit_iff.mp he
    have hn : Q.val.native = P.native := by
      rw [← StrongCoefficientMatroid.native_map i,← ht,StrongCoefficientMatroid.native_smul]
    exact ⟨ofRep Q.val hn,by rw [map_ofRep,RescalingClasses.eq_iff]; exact ⟨t,ht⟩⟩

theorem ratioField_eq (L : BasisListing P.native 2) :
    ratioField k L (ofRep P rfl) = adjoin k {(strongEquiv (strongOrbit hP)).val} := by
  have he (S : IntermediateField k K) :
      ratioField k L (ofRep P rfl) ≤ S ↔ adjoin k {(strongEquiv (strongOrbit hP)).val} ≤ S := by
    rw [extension_le,labelled_iff,← fixed_support_iff _ _ hP,field_descent_iff L]
    have hS : S.toSubfield.subtype.fieldRange = S.toSubfield := by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
    rw [hS,ratioField,adjoin_le_iff,fieldOfDefinition,Subfield.closure_le]
    rfl
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
end

end Applications.Matroid.FourPoint
