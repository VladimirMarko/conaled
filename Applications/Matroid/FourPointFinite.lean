import Applications.Matroid.FourPointFixed

/-! # Counting unlabelled four-point configurations over a finite field -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Equiv MulAction
attribute [local instance] parameterAction

/-- Burnside's quotient of parameters agrees with the unlabelled rescaling quotient. -/
def orbitEquiv {K : Type*} [Field K] :
    Quotient (orbitRel (Perm (Fin 3)) (Parameter K)) ≃ Unlabelled K :=
  Quotient.congr parameterEquiv.symm (by
    intro x y
    rw [orbitRel_apply]
    change x ∈ parameterOrbit y ↔ _
    rw [mem_parameterOrbit, ← invariant_pair_iff, apply_symm_apply, apply_symm_apply, eq_comm])

variable (K : Type*) [Field K] [Finite K]

/-- Burnside's sum has one identity, three transpositions and two three-cycles. -/
theorem count_orbits :
    6 * Nat.card (Unlabelled K) = Nat.card K - 2 + 3 * swapCount K + 2 * cycleCount K := by
  classical
  let := Fintype.ofFinite K
  have hi : fixedBy (Parameter K) (1 : Perm (Fin 3)) = Set.univ := by
    ext x
    simp
  have ha : exchange = swap (1 : Fin 3) 2 * reciprocal * (swap 1 2)⁻¹ := by decide
  have hs : Nat.card (fixedBy (Parameter K) exchange) = swapCount K := by
    rw [ha, card_fixed_conjugate]
  have ht : Nat.card (fixedBy (Parameter K) (exchange * reciprocal * exchange)) =
      swapCount K := by
    simpa only [show exchange⁻¹ = exchange by decide] using card_fixed_conjugate K exchange
  have hc : reciprocal * exchange = (exchange * reciprocal)⁻¹ := by decide
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin 3)) (Parameter K)
  simp only [← Nat.card_eq_fintype_card] at hb
  rw [Nat.card_congr orbitEquiv, Nat.card_perm, Nat.card_fin, six_permutations,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hi, Nat.card_coe_set_eq, Set.ncard_univ, card_parameter, hs, card_fixed_reciprocal,
    ht, hc, fixedBy_inv, card_fixed_cycle, show Nat.factorial 3 = 6 by decide] at hb
  omega

/-- Number of invariant values attained by configurations over the field itself. -/
theorem count_invariants :
    6 * Nat.card (Set.range (unlabelledInvariant (K := K))) =
      Nat.card K - 2 + 3 * swapCount K + 2 * cycleCount K := by
  rw [Nat.card_range_of_injective unlabelledInvariant_injective, count_orbits]

end Applications.Matroid.FourPoint
