import Applications.Matroid.FourPointDegree

/-! # The Frobenius exchange equation on ordered four-point parameters -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Polynomial FiniteField Equiv MulAction
attribute [local instance] parameterAction
variable (k : Type*) [Field k] [Fintype k] {K : Type*} [Field K] [Algebra k K]

/-- Its roots have relative trace one in the quadratic extension. -/
def exchangePolynomial : k[X] := X ^ Fintype.card k + X - 1

private theorem count_trace (hs : ((exchangePolynomial k).map (algebraMap k K)).Splits) :
    Nat.card {z : K // z ^ Fintype.card k = 1 - z} = Nat.card k := by
  classical
  let p : K[X] := X ^ Fintype.card k + X - 1
  have hp : p.Splits := by simpa [exchangePolynomial,p] using hs
  have hq := Fintype.one_lt_card (α := k)
  have hd : p.natDegree = Fintype.card k := by
    unfold p
    rw [← C_1,natDegree_sub_C,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact hq
  have hn : p ≠ 0 := fun h => by simp [h] at hd; omega
  have hz : (Fintype.card k : K) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap k K) (cast_card_eq_zero k)
  have hsep : p.Separable := by
    simp [separable_def,p,derivative_X_pow,hz]
    exact isCoprime_one_right
  have he : {z : K | z ^ Fintype.card k = 1 - z} = ↑p.roots.toFinset := by
    ext z
    rw [Set.mem_ofPred_eq,Finset.mem_coe,Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp only [p,eval_sub,eval_add,eval_pow,eval_X,eval_one,sub_eq_zero,eq_sub_iff_add_eq]
  rw [← Set.coe_ofPred,he,Nat.card_coe_set_eq,Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hp.natDegree_eq_card_roots,
    hd,Nat.card_eq_fintype_card]

/-- Ordered parameters for which Frobenius acts by exchanging the two ratios. -/
def exchangeSolutions (K : Type*) [Field K] [Algebra k K] :=
  {x : Parameter K | next k x = exchange • x}

theorem count_exchange (hs : ((exchangePolynomial k).map (algebraMap k K)).Splits) :
    Nat.card (exchangeSolutions k K) = Nat.card k := by
  rw [← count_trace k hs]
  have he (x : Parameter K) : x ∈ exchangeSolutions k K ↔
      x.val ^ Fintype.card k = 1 - x.val := by
    change next k x = transform exchange⁻¹ x ↔ _
    rw [show exchange⁻¹ = exchange by decide,Subtype.ext_iff,next_val,transform_exchange]
  let f : exchangeSolutions k K → {z : K // z ^ Fintype.card k = 1 - z} :=
    fun x => ⟨x.val.val,(he x.val).mp x.property⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · exact fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  rintro ⟨z,hz⟩
  have h0 : z ≠ 0 := by
    intro h
    simp [h,zero_pow Fintype.card_pos.ne'] at hz
  have h1 : z ≠ 1 := by
    intro h
    simp [h] at hz
  exact ⟨⟨⟨z,h0,h1⟩,(he _).mpr hz⟩,rfl⟩

variable [Finite K]

theorem degree_one_iff_next (x : Parameter K) : degree k x = 1 ↔ next k x = x := by
  rw [← Nat.dvd_one,← fix_iff,pow_one,Subtype.ext_iff,next_val]

theorem count_exchange_fixed (K : Type*) [Field K] [Algebra k K] [Finite K] :
    Nat.card {x : exchangeSolutions k K // degree k x.val = 1} = swapCount k := by
  have ha : exchange = swap (1 : Fin 3) 2 * reciprocal * (swap 1 2)⁻¹ := by decide
  have hs : Nat.card (fixedBy (Parameter k) exchange) = swapCount k := by
    rw [ha,card_fixed_conjugate]
  rw [← hs]
  let g := extend (algebraMap k K)
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext ((algebraMap k K).injective (Subtype.mk.inj h))
  have hc (x : Parameter k) : g (exchange • x) = exchange • g x :=
    extend_transform _ _ _
  have hr (x : Parameter k) : degree k (g x) = 1 :=
    (degree_one k _).mpr ⟨x.val,rfl⟩
  let f : fixedBy (Parameter k) exchange → {x : exchangeSolutions k K // degree k x.val = 1} :=
    fun x => ⟨⟨g x,((degree_one_iff_next k _).mp (hr x)).trans
      ((congrArg g x.property.symm).trans (hc x))⟩,hr x⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · exact fun _ _ h => Subtype.ext (hg (Subtype.mk.inj (Subtype.mk.inj h)))
  rintro ⟨⟨x,hx⟩,hd⟩
  change degree k x = 1 at hd
  obtain ⟨y,rfl⟩ := (extend_range _ x).mpr ((degree_one k x).mp hd)
  refine ⟨⟨y,hg ?_⟩,rfl⟩
  exact (hc y).trans (Eq.trans (Eq.symm hx) ((degree_one_iff_next k _).mp hd))

omit [Finite K] in
/-- If two points of an orbit satisfy the exchange equation they coincide up to
exchange, even if a three-cycle fixes the first point. -/
theorem exchange_pair (x y : exchangeSolutions k K) (h : invariant x.val = invariant y.val) :
    y.val = x.val ∨ y.val = exchange • x.val := by
  obtain ⟨σ,hσ⟩ := (invariant_eq_iff _ _).mp h
  let τ := σ⁻¹
  have hy : y.val = τ • x.val := by
    change y.val = transform (σ⁻¹)⁻¹ _
    rw [inv_inv,hσ]
  have hc : (τ * exchange) • x.val = (exchange * τ) • x.val := by
    rw [mul_smul,mul_smul,← show next k x.val = exchange • x.val from x.property,
      ← next_comm,← hy]
    exact y.property
  let c := (exchange * τ)⁻¹ * (τ * exchange)
  have hf : c • x.val = x.val := by
    unfold c
    rw [mul_smul,hc,inv_smul_smul]
  have hτ : τ = 1 ∨ τ = exchange ∨ τ = c ∨ τ = c*c ∨
      τ = exchange*c ∨ τ = exchange*(c*c) := by
    unfold c
    rcases six_cases τ with h|h|h|h|h|h <;> rw [h] <;> decide
  rw [hy]
  rcases hτ with h|h|h|h|h|h <;> rw [h] <;> simp only [one_smul,mul_smul,hf] <;> simp

/-- A degree-two fibre admits an ordering on which Frobenius acts by exchange. -/
theorem find_exchange (hd : 2 ∣ Module.finrank k K) {a : k} (ha : fiberDegree a = 2) :
    ∃ x : exchangeSolutions k K, invariant x.val = algebraMap k K a := by
  obtain ⟨y,hy⟩ := (mem_range_unlabelledInvariant _).mp
    ((realizes_iff a K).mpr (ha.symm ▸ hd))
  obtain ⟨t,_,ht⟩ := (root_iff _ y).mp hy
  obtain ⟨σ,hσ⟩ := (rational_iff k t).mp ⟨a,ht.symm⟩
  have hn : σ^3 ≠ 1 := by
    intro he
    have hm : degree k t ∣ 3 := (stabilizer_return k t hσ _).mpr
      (by rw [he]; exact Subgroup.one_mem _)
    rw [← fiberDegree_eq t ht,ha] at hm
    omega
  obtain ⟨τ,hτ⟩ : ∃ τ : Perm (Fin 3), τ * σ = exchange * τ := by
    rcases six_cases σ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hn (by decide)).elim
    · exact ⟨1,by decide⟩
    · exact ⟨swap 1 2,by decide⟩
    · exact (hn (by decide)).elim
    · exact (hn (by decide)).elim
    · exact ⟨reciprocal,by decide⟩
  have hx : next k (τ • t) = exchange • (τ • t) := by
    rw [next_comm,hσ,← mul_smul,hτ,mul_smul]
  refine ⟨⟨τ • t,hx⟩,Eq.trans ?_ ht⟩
  exact ((invariant_eq_iff _ _).mpr ⟨τ⁻¹,rfl⟩).symm

end Applications.Matroid.FourPoint
