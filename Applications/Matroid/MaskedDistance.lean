import Applications.Matroid.CoordinateRestriction

/-! # Distance to nondegeneracy under coordinate toggles -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function Module
open scoped symmDiff
variable {k E : Type*} [Field k] [Fintype E] (W : Submodule k (E → k)) (S T : Set E)

theorem bijective_read_iff_closest :
    Bijective (readCoordinates (maskedRadical W S) (S ∆ T)) ↔
      NondegenerateOff W T ∧ (S ∆ T).ncard = finrank k (maskedRadical W S) := by
  constructor
  · intro h
    refine ⟨feasible_of_bijective_read h,?_⟩
    let := Fintype.ofFinite ↥(S ∆ T)
    have hd := (LinearEquiv.ofBijective _ h).finrank_eq
    rwa [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,eq_comm] at hd
  rintro ⟨ht,he⟩
  exact bijective_of_read _ _ he (injective_read_of_feasible S ht)

theorem least_distance :
    IsLeast {n | ∃ T, (S ∆ T).ncard = n ∧ NondegenerateOff W T}
      (finrank k (maskedRadical W S)) := by
  obtain ⟨A,ha,hb⟩ := exists_readCoordinates (maskedRadical W S)
  refine ⟨⟨S ∆ A,by rwa [symmDiff_symmDiff_cancel_left],?_⟩,?_⟩
  · apply feasible_of_bijective_read (S := S)
    rwa [symmDiff_symmDiff_cancel_left]
  rintro _ ⟨T,rfl,ht⟩
  exact finrank_le_ncard_of_read _ _ (injective_read_of_feasible S ht)

variable {W S} {f : E} {p x : E → k}

/-- When evaluation at f detects the radical, toggling f cuts out
exactly its zero-coordinate hyperplane. -/
theorem mem_maskedRadical_toggle (hp : p ∈ maskedRadical W S) (hf : p f ≠ 0) :
    x ∈ maskedRadical W (S ∆ {f}) ↔ x ∈ maskedRadical W S ∧ x f = 0 := by
  have he (hz : x f = 0) : (S ∆ {f})ᶜ.indicator x = Sᶜ.indicator x := by
    apply mask_eq_of_zero_on_symmDiff
    rw [symmDiff_symmDiff_self']
    simpa using hz
  constructor
  · intro hx
    have hz := (mul_eq_zero.mp (radical_product_zero hp hx (f := f) (by grind)
      (by grind))).resolve_left hf
    rw [mem_maskedRadical,he hz] at hx
    exact ⟨hx,hz⟩
  rintro ⟨hx,hz⟩
  rwa [mem_maskedRadical,he hz]

theorem finrank_maskedRadical_toggle (hp : p ∈ maskedRadical W S) (hf : p f ≠ 0) :
    finrank k (maskedRadical W (S ∆ {f})) + 1 = finrank k (maskedRadical W S) := by
  let R := maskedRadical W S
  let L : R →ₗ[k] k := (LinearMap.proj f).comp R.subtype
  have hn : L ≠ 0 := fun he ↦ hf (DFunLike.congr_fun he ⟨p,hp⟩)
  have he : maskedRadical W (S ∆ {f}) = (LinearMap.ker L).map R.subtype := by
    ext x
    rw [mem_maskedRadical_toggle hp hf]
    exact ⟨fun ⟨hx,hz⟩ ↦ ⟨⟨x,hx⟩,hz,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  rw [he,← ((LinearMap.ker L).equivMapOfInjective R.subtype R.subtype_injective).finrank_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hn

/-- Every feasible target offers a distance-decreasing step among the
coordinates on which it differs from the current constraint. -/
theorem exists_decreasing_toggle {T : Set E} (h : ¬ NondegenerateOff W S)
    (ht : NondegenerateOff W T) :
    ∃ f ∈ S ∆ T, finrank k (maskedRadical W (S ∆ {f})) + 1 = finrank k (maskedRadical W S) := by
  unfold NondegenerateOff at h
  push Not at h
  obtain ⟨p,hp,ha,hn⟩ := h
  have hi : ∃ f ∈ S ∆ T, p f ≠ 0 := by
    by_contra! hz
    rw [mask_eq_of_zero_on_symmDiff hz] at ha
    exact hn (ht p hp ha)
  obtain ⟨f,hf,hne⟩ := hi
  exact ⟨f,hf,finrank_maskedRadical_toggle (p := p) ⟨hp,ha⟩ hne⟩

end Applications.Matroid.FieldPlucker
