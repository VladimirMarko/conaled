import Applications.Matroid.MaskedExchange
import Applications.Matroid.BicycleDimension

/-! # Delta-matroids of constrained binary basis counts -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open FieldPlucker Set Module
variable {E : Type*} {M : _root_.Matroid E} [Finite E]
  (hg : M.E = univ) (h : EvenIntersections M)

include hg h in
theorem avoiding_delta : IsDeltaMatroid (fun S ↦ Odd (avoidingCount M S)) := by
  let := Fintype.ofFinite E
  simp_rw [odd_avoidingCount_iff_nondegenerateOff hg h]
  exact nondegenerateOff_delta _

include hg h in
theorem containing_delta : IsDeltaMatroid (fun S ↦ Odd (containingCount M S)) := by
  simp_rw [containingCount_eq_dual hg]
  exact avoiding_delta (by simpa using hg) h.dual

/-- The coordinate matroid of the intersection of cycle and cocycle spaces. -/
noncomputable def bicycleMatroid (M : _root_.Matroid E) : _root_.Matroid E := by
  let := Fintype.ofFinite E
  exact (ofSubspace (⟨bicycleSpace M,rfl⟩ : RankSubspace (ZMod 2) E
    (finrank (ZMod 2) (bicycleSpace M)))).native

theorem bicycleMatroid_isBase (S : Set E) :
    (bicycleMatroid M).IsBase S ↔ Function.Bijective (readCoordinates (bicycleSpace M) S) := by
  let := Fintype.ofFinite E
  exact isBase_ofSubspace_iff S _

private theorem minimum_iff (F : Set E → Prop)
    (hl : IsLeast {n | ∃ S : Set E, S.ncard = n ∧ F S} (finrank (ZMod 2) (bicycleSpace M)))
    (he : ∀ {S : Set E}, S.ncard = finrank (ZMod 2) (bicycleSpace M) →
      (F S ↔ Function.Bijective (readCoordinates (bicycleSpace M) S))) (S : Set E) :
    (bicycleMatroid M).IsBase S ↔ F S ∧ ∀ T, F T → S.ncard ≤ T.ncard := by
  rw [bicycleMatroid_isBase]
  constructor
  · intro hb
    let := Fintype.ofFinite S
    have hd := (LinearEquiv.ofBijective _ hb).finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hd
    exact ⟨(he hd.symm).mpr hb,fun T ht ↦ hd.ge.trans (hl.2 ⟨T,rfl,ht⟩)⟩
  rintro ⟨hs,hm⟩
  obtain ⟨T,ht,hf⟩ := hl.1
  exact (he (le_antisymm ((hm T hf).trans ht.le) (hl.2 ⟨S,rfl,hs⟩))).mp hs

variable (hg : M.E = univ) (h : EvenIntersections M)
include hg h

/-- Minimum cardinality among all feasible forbidden sets. -/
theorem bicycleMatroid_iff_minimum_avoiding (S : Set E) :
    (bicycleMatroid M).IsBase S ↔ Odd (avoidingCount M S) ∧
      ∀ T, Odd (avoidingCount M T) → S.ncard ≤ T.ncard :=
  minimum_iff _ (least_odd_avoidingCount hg h) (odd_avoidingCount_iff_bijective hg h) S

/-- The dual count has the same minimum feasible sets. -/
theorem bicycleMatroid_iff_minimum_containing (S : Set E) :
    (bicycleMatroid M).IsBase S ↔ Odd (containingCount M S) ∧
      ∀ T, Odd (containingCount M T) → S.ncard ≤ T.ncard :=
  minimum_iff _ (least_odd_containingCount hg h) (odd_containingCount_iff_bijective hg h) S

end Applications.Matroid.Binary
