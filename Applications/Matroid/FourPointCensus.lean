import Applications.Matroid.FourPointExchange

/-! # Counting four-point invariants by least realization degree -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Polynomial Equiv
attribute [local instance] parameterAction
variable (k : Type*) [Field k] [Fintype k] {K : Type*} [Field K] [Algebra k K] [Finite K]

private abbrev Moving (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K] :=
  {x : exchangeSolutions k K // ¬ degree k x.val = 1}

private theorem moving_degree (x : Moving k K) : degree k x.val.val = 2 := by
  have h : degree k x.val.val ∣ 2 :=
    (stabilizer_return k _ (σ := exchange) x.val.property 2).mpr (by
      rw [show exchange ^ 2 = 1 by decide]
      exact Subgroup.one_mem _)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left x.property

private theorem moving_scalar (x : Moving k K) :
    ∃ a : {a : k // fiberDegree a = 2}, algebraMap k K a.val = invariant x.val.val := by
  obtain ⟨a,ha⟩ := (rational_iff k x.val.val).mpr ⟨exchange,x.val.property⟩
  exact ⟨⟨a,(fiberDegree_eq _ ha.symm).trans (moving_degree k x)⟩,ha⟩

private def exchangeValue (x : Moving k K) := (moving_scalar k x).choose

private theorem exchangeValue_iff (x : Moving k K) (a : {a : k // fiberDegree a = 2}) :
    exchangeValue k x = a ↔ invariant x.val.val = algebraMap k K a.val := by
  rw [← (moving_scalar k x).choose_spec,(algebraMap k K).injective.eq_iff]
  exact Subtype.ext_iff

private theorem card_moving_fiber (hd : 2 ∣ Module.finrank k K) (a : {a : k // fiberDegree a = 2}) :
    Nat.card {x : Moving k K // exchangeValue k x = a} = 2 := by
  obtain ⟨x,hx⟩ := find_exchange k hd a.property
  have hm (z : exchangeSolutions k K) (hz : invariant z.val = algebraMap k K a.val) :
      degree k z.val ≠ 1 := by rw [← fiberDegree_eq _ hz,a.property]; decide
  let y : exchangeSolutions k K :=
    ⟨exchange • x.val,(next_comm k _ _).trans (congrArg (exchange • ·) x.property)⟩
  have hy : invariant y.val = algebraMap k K a.val :=
    ((invariant_eq_iff _ _).mpr ⟨exchange⁻¹,rfl⟩).symm.trans hx
  let f (z : exchangeSolutions k K) (hz : invariant z.val = algebraMap k K a.val) :
      {z : Moving k K // exchangeValue k z = a} := ⟨⟨z,hm z hz⟩,(exchangeValue_iff _ _ _).mpr hz⟩
  refine Nat.card_eq_two_iff.mpr ⟨f x hx,f y hy,?_,?_⟩
  · intro h
    have he : x.val = y.val := Subtype.mk.inj (Subtype.mk.inj (Subtype.mk.inj h))
    exact hm x hx ((degree_one_iff_next k _).mpr (Eq.trans x.property he.symm))
  refine Set.eq_univ_of_forall fun z => ?_
  have hz := (exchangeValue_iff k _ _).mp z.property
  rcases exchange_pair k x z.val.val (hx.trans hz.symm) with h|h
  · exact Or.inl (Subtype.ext (Subtype.ext (Subtype.ext h)))
  exact Or.inr (Subtype.ext (Subtype.ext (Subtype.ext h)))

/-- Each nonrational solution pairs with its exchange, even for invariant zero. -/
theorem count_degree_two :
    2 * Nat.card {a : k // fiberDegree a = 2} = Nat.card k - swapCount k := by
  classical
  let L := (exchangePolynomial k).SplittingField
  have := Module.finite_of_finite k (M := L)
  have hs : Nat.card (exchangeSolutions k L) = Nat.card k :=
    count_exchange k (SplittingField.splits _)
  have hc : swapCount k + Nat.card (Moving k L) = Nat.card k := by
    have h := Nat.card_congr (Equiv.sumCompl (fun x : exchangeSolutions k L => degree k x.val = 1))
    rw [Nat.card_sum,count_exchange_fixed,hs] at h
    exact h
  have hm : 0 < Nat.card (Moving k L) := by
    have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    unfold swapCount at hc
    split at hc <;> omega
  obtain ⟨x⟩ := Nat.card_pos_iff.mp hm |>.1
  have hd : 2 ∣ Module.finrank k L := moving_degree k x ▸ degree_dvd_ambient k x.val.val
  have hf := Nat.card_congr (Equiv.sigmaFiberEquiv (exchangeValue k (K := L)))
  rw [Nat.card_sigma] at hf
  simp only [card_moving_fiber k hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hf
  omega

/-- The residual count uses the degree-one Burnside formula and the quadratic census. -/
theorem count_degree_three :
    3 * Nat.card {a : k // fiberDegree a = 3} = Nat.card k + 1 - cycleCount k := by
  classical
  have h : Nat.card {a : k // fiberDegree a = 1} + Nat.card {a : k // fiberDegree a = 2} +
      Nat.card {a : k // fiberDegree a = 3} = Nat.card k := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [← Finset.card_univ (α := k)]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases fiberDegree_cases a with h|h|h <;> simp [h]
  have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hs : swapCount k ≤ 1 := by unfold swapCount; split <;> decide
  have h1 := count_degree_one (k := k)
  have h2 := count_degree_two k
  omega

end Applications.Matroid.FourPoint
