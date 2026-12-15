import Applications.Matroid.FourPointStrata

/-! # Fixed parameter counts for the four-point action over finite fields -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Equiv MulAction
attribute [local instance] parameterAction

variable {K : Type*} [Field K]

/-- Away from characteristic three the exceptional parameters are negatives of
units of order three. The order excludes both forbidden parameter values. -/
def equianharmonicEquiv [NeZero (3 : K)] :
    {x : Parameter K // Equianharmonic x} ≃ {u : Kˣ // orderOf u = 3} where
  toFun x :=
    ⟨Units.mk0 (-x.val.val) (neg_ne_zero.mpr x.val.property.1),
      (IsPrimitiveRoot.coe_units_iff.mp ((equianharmonic_primitive x.val).mp x.property)).eq_orderOf.symm⟩
  invFun u := by
    have hu : IsPrimitiveRoot (u.val : K) 3 := IsPrimitiveRoot.coe_units_iff.mpr
      (by simpa only [u.property] using IsPrimitiveRoot.orderOf u.val)
    have hn : -(u.val : K) ≠ 1 := by
      intro h
      have he := hu.pow_eq_one
      rw [neg_eq_iff_eq_neg.mp h] at he
      norm_num at he
      exact hu.ne_one (by decide) ((neg_eq_iff_eq_neg.mp h).trans he)
    refine ⟨⟨-(u.val : K), neg_ne_zero.mpr u.val.ne_zero, hn⟩, (equianharmonic_primitive _).mpr ?_⟩
    simpa only [neg_neg] using hu
  left_inv x := Subtype.ext (Subtype.ext (neg_neg _))
  right_inv u := Subtype.ext (Units.ext (neg_neg _))

open Classical in
def cycleCount (K : Type*) [Field K] : ℕ :=
  if (3 : K) = 0 then 1 else if Nat.card K % 3 = 1 then 2 else 0

open Classical in
def swapCount (K : Type*) [Field K] : ℕ := if (2 : K) = 0 then 0 else 1

theorem card_equianharmonic (K : Type*) [Field K] [Finite K] :
    Nat.card {x : Parameter K // Equianharmonic x} = cycleCount K := by
  classical
  unfold cycleCount
  split
  next h =>
    have : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
      (by simpa using h)
    have hn : (-1 : K) ≠ 1 := by
      intro he
      have : (1 : K) = 0 := by linear_combination h + he
      exact one_ne_zero this
    let t : Parameter K := ⟨-1, neg_ne_zero.mpr one_ne_zero, hn⟩
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨t, (equianharmonic_char_three t).mpr rfl⟩, fun y ↦
      Subtype.ext (Subtype.ext ((equianharmonic_char_three _).mp y.property))⟩
  next h =>
    have : NeZero (3 : K) := ⟨h⟩
    let := Fintype.ofFinite K
    have hd : 3 ∣ Fintype.card Kˣ ↔ Nat.card K % 3 = 1 := by
      rw [Fintype.card_units, Nat.card_eq_fintype_card]
      have := Fintype.one_lt_card (α := K)
      omega
    rw [Nat.card_congr (equianharmonicEquiv (K := K))]
    split
    next hm =>
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient
        (hd.mpr hm), Nat.totient_prime (by decide)]
    next hm =>
      apply Nat.card_eq_zero.mpr
      left
      exact ⟨fun u ↦ hm (hd.mp (u.property ▸ orderOf_dvd_card (x := u.val)))⟩

theorem fixedBy_iff (σ : Perm (Fin 3)) (x : Parameter K) :
    x ∈ fixedBy (Parameter K) σ ↔ transform σ x = x :=
  mem_substitutionStabilizer σ x

theorem card_fixed_cycle (K : Type*) [Field K] [Finite K] :
    Nat.card (fixedBy (Parameter K) (exchange * reciprocal)) = cycleCount K := by
  have he : fixedBy (Parameter K) (exchange * reciprocal) = {x | Equianharmonic x} := by
    ext x
    rw [fixedBy_iff, fixed_cycle]
    rfl
  rw [he]
  exact card_equianharmonic K

theorem card_fixed_reciprocal (K : Type*) [Field K] :
    Nat.card (fixedBy (Parameter K) reciprocal) = swapCount K := by
  unfold swapCount
  split
  next h =>
    have : CharP K 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
      (by simpa using h)
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun x ↦ no_harmonic x.val
      (Or.inl ((fixed_reciprocal _).mp ((fixedBy_iff _ _).mp x.property)))⟩
  next h =>
    have hn : (-1 : K) ≠ 1 := fun he ↦ h (by linear_combination -he)
    let x : Parameter K := ⟨-1, neg_ne_zero.mpr one_ne_zero, hn⟩
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨x, (fixedBy_iff _ _).mpr ((fixed_reciprocal _).mpr rfl)⟩, ?_⟩
    intro y
    exact Subtype.ext (Subtype.ext ((fixed_reciprocal _).mp ((fixedBy_iff _ _).mp y.property)))

theorem card_fixed_conjugate (K : Type*) [Field K] (σ : Perm (Fin 3)) :
    Nat.card (fixedBy (Parameter K) (σ * reciprocal * σ⁻¹)) = swapCount K := by
  rw [← smul_fixedBy, Nat.card_coe_set_eq, Set.ncard_smul_set, ← Nat.card_coe_set_eq,
    card_fixed_reciprocal]

theorem card_parameter (K : Type*) [Field K] [Finite K] :
    Nat.card (Parameter K) = Nat.card K - 2 := by
  have he : {x : K | x ≠ 0 ∧ x ≠ 1} = ({0,1} : Set K)ᶜ := by ext; simp
  change Nat.card {x : K | x ≠ 0 ∧ x ≠ 1} = _
  rw [Nat.card_coe_set_eq, he, Set.ncard_compl, Set.ncard_pair zero_ne_one]

end Applications.Matroid.FourPoint
