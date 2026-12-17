import Applications.Matroid.UniversalIdyll
import Examples.MatroidRescaling

/-! # Units, null sums and specializations of the universal representation -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidUniversalIdyll
open Applications.Matroid Coefficients PluckerBand Realization MatroidRescaling

theorem missing_two : ¬ ∃ x, UnitIdyll.inclusion ℤ x = 2 := by
  rw [show (∃ x, UnitIdyll.inclusion ℤ x = 2) ↔ IsUnit (2 : ℤ) ∨ (2 : ℤ) = 0 from
    UnitIdyll.range_iff 2]
  norm_num [Int.isUnit_iff]

/-- A four-term sum of units can vanish even when its three-term prefix
does not. Both tests reflect the actual null relation modulo four. -/
theorem four_terms :
    IsNull (Multiset.replicate 4 (1 : UnitIdyll (ZMod 4))) ∧
      ¬ IsNull (Multiset.replicate 3 (1 : UnitIdyll (ZMod 4))) := by
  simp only [UnitIdyll.null_iff,Multiset.map_replicate,Hom.map_one,ring_null_iff,
    Multiset.sum_replicate]
  decide

theorem trivial_target : ¬ Band (UnitIdyll (ZMod 1)) := by
  rw [UnitIdyll.band_iff]
  exact not_nontrivial _

/-- Specialization even to a band with zero divisors sends every
nonzero element of the realization algebra to a unit. -/
theorem unit_mod_four {E : Type*} {r : ℕ} {j : Fin r → E} {U : Set (Fin r → E)}
    (f : Hom (RealizationAlgebra j U) (ZMod 4)) {x} (hx : x ≠ 0) : IsUnit (f x) :=
  ((Realization.isUnit_or_eq_zero j U x).resolve_right hx).map f.toMonoidWithZeroHom

/-- An impossible specification can force collapse. -/
theorem collapsed (i : Fin 0 → Empty) : Subsingleton (RealizationAlgebra i ∅) := by
  let p := Realization.homEquiv i ∅ (Hom.id _)
  have h : (1 : RealizationAlgebra i ∅) = 0 := p.chart.property.symm.trans (p.property i (by simp))
  exact subsingleton_of_zero_eq_one h.symm

theorem empty :
    let M := _root_.Matroid.emptyOn (Fin 0)
    ∀ i, i ∈ bases M → Nontrivial (RealizationAlgebra i (bases M)) := by
  intro M i hi
  exact Realization.nontrivial (by ext x; exact Fin.elim0 x) hi

abbrev M := (four 2).native

theorem rank : M.eRank.toNat = 2 := by
  have h := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support ℚ) (four 2))
  rwa [StrongCoefficientMatroid.native_map] at h

/-- Specialize the actual universal cross ratio to the rational value two. -/
theorem ratio {i : Fin M.eRank.toNat → Fin 4} (hi : i ∈ bases M) :
    let h := (four 2).native_ground
    ∃ f : Hom (UniversalIdyll h hi) ℚ,
      StrongCoefficientMatroid.map f (universalAt h hi rank) = four 2 ∧
      ((universalAt h hi rank).crossRatio 0 1 2 3).map f = some 2 := by
  intro h
  obtain ⟨f,hf,_⟩ := initial_at h hi rank (four 2) rfl
  refine ⟨f,hf,?_⟩
  rw [← StrongCoefficientMatroid.crossRatio_map,hf,four_ratio]

end Examples.MatroidUniversalIdyll
