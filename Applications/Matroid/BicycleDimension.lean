import Applications.Matroid.Bicycle
import Applications.Matroid.MaskedGram

/-! # Recovering the bicycle dimension from constrained basis counts -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Function Module FieldPlucker
variable {E : Type*} {M : _root_.Matroid E} {S : Set E}

/-- Number of bases containing every label in S. -/
noncomputable def containingCount (M : _root_.Matroid E) (S : Set E) : ℕ :=
  Nat.card {B // M.IsBase B ∧ S ⊆ B}

theorem containingCount_eq_dual (hg : M.E = univ) (S : Set E) :
    containingCount M S = avoidingCount M✶ S := by
  apply Nat.card_congr
  refine ⟨fun B ↦ ⟨B.valᶜ,?_,?_⟩,fun B ↦ ⟨B.valᶜ,?_,?_⟩,?_,?_⟩
  · simpa [hg] using B.property.1.compl_isBase_dual
  · exact disjoint_left.mpr fun _ hn hs ↦ hn (B.property.2 hs)
  · simpa [hg,← compl_eq_univ_sdiff] using B.property.1.compl_isBase_of_dual
  · exact fun _ hs hb ↦ disjoint_left.mp B.property.2 hb hs
  · exact fun _ ↦ Subtype.ext (compl_compl _)
  exact fun _ ↦ Subtype.ext (compl_compl _)

namespace Binary

theorem EvenIntersections.dual (h : EvenIntersections M) : EvenIntersections M✶ := by
  intro C K hc hk
  rw [inter_comm]
  rw [_root_.Matroid.isCocircuit_def,_root_.Matroid.dual_dual] at hk
  exact h K C hk hc

theorem bicycleSpace_dual (M : _root_.Matroid E) : bicycleSpace M✶ = bicycleSpace M := by
  rw [bicycleSpace,bicycleSpace,_root_.Matroid.dual_dual,inf_comm]

section
variable [Fintype E]

private theorem radical_eq (hg : M.E = univ) (h : EvenIntersections M) :
    circuitSpan M✶ ⊓ (circuitSpan M✶).orthogonalBilin (dotProductBilin (ZMod 2) (ZMod 2)) =
      bicycleSpace M := by
  rw [← circuitSpan_dual (M := M✶) (by simpa using hg) h.dual,
    _root_.Matroid.dual_dual,inf_comm,bicycleSpace]

theorem odd_avoidingCount_iff_nondegenerateOff (hg : M.E = univ) (h : EvenIntersections M)
    (S : Set E) : Odd (avoidingCount M S) ↔ NondegenerateOff (circuitSpan M✶) S := by
  obtain ⟨P,he⟩ := (exists_strong_iff M hg).mpr h
  rw [← he,circuitSpan_native_dual]
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  rw [toSubspace_mk,coordinateSubspace_minors]
  exact odd_avoidingCount_iff v hv S

end

variable [Finite E] (hg : M.E = univ) (h : EvenIntersections M)
include hg h

theorem injective_of_odd_avoidingCount (ho : Odd (avoidingCount M S)) :
    Injective (readCoordinates (bicycleSpace M) S) := by
  let := Fintype.ofFinite E
  rw [← radical_eq hg h]
  exact injective_of_nondegenerateOff _ _ ((odd_avoidingCount_iff_nondegenerateOff hg h S).mp ho)

/-- At the dimension bound it is enough to test whether the chosen
labels determine every bicycle. -/
theorem odd_avoidingCount_iff_bijective (hs : S.ncard = finrank (ZMod 2) (bicycleSpace M)) :
    Odd (avoidingCount M S) ↔ Bijective (readCoordinates (bicycleSpace M) S) := by
  refine ⟨fun ho ↦ bijective_of_read _ _ hs (injective_of_odd_avoidingCount hg h ho),?_⟩
  let := Fintype.ofFinite E
  rw [odd_avoidingCount_iff_nondegenerateOff hg h,← radical_eq hg h]
  exact nondegenerateOff_of_bijective _ _

theorem least_odd_avoidingCount :
    IsLeast {n | ∃ S : Set E, S.ncard = n ∧ Odd (avoidingCount M S)}
      (finrank (ZMod 2) (bicycleSpace M)) := by
  obtain ⟨S,hs,hi⟩ := exists_readCoordinates (bicycleSpace M)
  refine ⟨⟨S,hs,(odd_avoidingCount_iff_bijective hg h hs).mpr hi⟩,?_⟩
  rintro _ ⟨T,rfl,ht⟩
  exact finrank_le_ncard_of_read _ _ (injective_of_odd_avoidingCount hg h ht)

theorem odd_containingCount_iff_bijective (hs : S.ncard = finrank (ZMod 2) (bicycleSpace M)) :
    Odd (containingCount M S) ↔ Bijective (readCoordinates (bicycleSpace M) S) := by
  rw [containingCount_eq_dual hg,← bicycleSpace_dual M]
  exact odd_avoidingCount_iff_bijective (by simpa using hg) h.dual (by rwa [bicycleSpace_dual])

theorem least_odd_containingCount :
    IsLeast {n | ∃ S : Set E, S.ncard = n ∧ Odd (containingCount M S)}
      (finrank (ZMod 2) (bicycleSpace M)) := by
  simp_rw [containingCount_eq_dual hg]
  rw [← bicycleSpace_dual M]
  exact least_odd_avoidingCount (by simpa using hg) h.dual

end Binary
end Applications.Matroid
