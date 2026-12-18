import Applications.Matroid.FourPointFrobenius
import Applications.Matroid.FourPointFinite
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Realization over a different finite extension and exceptional fibres -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Equiv IntermediateField Module FiniteField
attribute [local instance] parameterAction
variable (k : Type*) [Field k] {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem degree_extend [Finite K] (f : K →ₐ[k] L) (x : Parameter K) :
    degree k (extend f.toRingHom x) = degree k x := by
  have hi := Algebra.IsIntegral.isIntegral (R := k) x.val
  change finrank k (adjoin k {f x.val}) = _
  rw [degree,adjoin.finrank (hi.map f),adjoin.finrank hi,minpoly.algHom_eq _ f.injective]

variable [Finite K] [Finite L]

theorem same_degree {a : k} (x : Parameter K) (y : Parameter L)
    (hx : invariant x = algebraMap k K a) (hy : invariant y = algebraMap k L a) :
    degree k x = degree k y := by
  let f : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let g : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have he : invariant (extend f.toRingHom x) = invariant (extend g.toRingHom y) := by
    rw [extend_invariant,extend_invariant,hx,hy]
    exact (f.commutes a).trans (g.commutes a).symm
  rw [← degree_extend k f x,← degree_extend k g y,degree,degree,extension_eq k he]

variable [Fintype k]

theorem degree_dvd_ambient (x : Parameter K) : degree k x ∣ finrank k K := by
  let := Fintype.ofFinite K
  rw [← fix_iff,← Module.card_eq_pow_finrank,pow_card]

/-- This criterion compares extensions without assuming a chosen
embedding between them. -/
theorem root_iff_dvd (L : Type*) [Field L] [Algebra k L] [Finite L]
    {a : k} (x : Parameter K) (ha : invariant x = algebraMap k K a) :
    (∃ y, (fiberPolynomial (algebraMap k L a)).IsRoot y) ↔ degree k x ∣ finrank k L := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,_,ht⟩ := (root_iff _ _).mp hy
    rw [same_degree k x t ha ht]
    exact degree_dvd_ambient _ _
  intro hd
  let S := adjoin k {x.val}
  obtain ⟨f⟩ : Nonempty (S →ₐ[k] L) := nonempty_algHom_of_finrank_dvd hd
  have hx : x.val ∈ S := subset_adjoin k _ (Set.mem_singleton _)
  obtain ⟨t,ht⟩ := (extend_range S.toSubfield.subtype x).mpr ⟨⟨x.val,hx⟩,rfl⟩
  have he : invariant t = algebraMap k S a := by
    apply S.toSubfield.subtype.injective
    rw [← extend_invariant,ht,ha]
    rfl
  refine ⟨_,(root_iff _ _).mpr ⟨extend f.toRingHom t,rfl,?_⟩⟩
  rw [extend_invariant,he]
  exact f.commutes a

omit [Finite K] [Fintype k] in
theorem harmonic_degree (x : Parameter K) (h : Harmonic x) : degree k x = 1 := by
  rw [degree_one]
  rcases h with h|h|h
  · exact ⟨-1,by simp [h]⟩
  · exact ⟨2,by rw [map_ofNat,h]⟩
  exact ⟨2⁻¹,by rw [map_inv₀,map_ofNat]; exact (inv_eq_of_mul_eq_one_right h)⟩

theorem equianharmonic_degree (x : Parameter K) (h : Equianharmonic x) :
    degree k x = 1 ∨ degree k x = 2 := by
  have he := (equianharmonic_iff x).mp h
  obtain ⟨σ,hσ⟩ := (rational_iff k x).mp ⟨0,by rw [map_zero,he]⟩
  apply (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
  rw [stabilizer_return k x hσ,mem_substitutionStabilizer]
  have hp : σ^2 = 1 ∨ σ^2 = exchange * reciprocal ∨ σ^2 = reciprocal * exchange := by
    rcases six_cases σ with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases hp with hv|hv|hv <;> rw [hv]
  · exact transform_one _
  · exact (fixed_cycle x).mpr h
  exact (fixed_cycle_reverse x).mpr h

theorem generic_degree (x : Parameter K) (hh : ¬ Harmonic x) (he : ¬ Equianharmonic x)
    {σ : Perm (Fin 3)} (h : next k x = σ • x) : degree k x = orderOf σ := by
  have hs : Nat.card (substitutionStabilizer x) = 1 := by
    have ht := congrArg Prod.fst (sizes_eq x)
    simpa only [sizes,ite_eq_right hh,ite_eq_right he] using ht
  have := (Nat.card_eq_one_iff_unique.mp hs).1
  apply Nat.dvd_antisymm
  · rw [stabilizer_return k x h,pow_orderOf_eq_one]
    exact Subgroup.one_mem _
  rw [orderOf_dvd_iff_pow_eq_one]
  have hm := (stabilizer_return k x h _).mp dvd_rfl
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_,hm⟩ : substitutionStabilizer x) 1)

section
open Polynomial
variable {k}

omit [Fintype k] in
private theorem exists_parameter (a : k) :
    ∃ x : Parameter (fiberPolynomial a).SplittingField,
      invariant x = algebraMap k _ a := by
  let F := (fiberPolynomial a).SplittingField
  have hs : (fiberPolynomial (algebraMap k F a)).Splits := by
    have he : ((fiberPolynomial a).map (algebraMap k F)).Splits := SplittingField.splits _
    simpa only [fiberPolynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_one,Polynomial.map_X] using he
  obtain ⟨y,hy⟩ := hs.exists_eval_eq_zero (by
    intro he
    have hd := natDegree_fiberPolynomial (algebraMap k F a)
    simp [natDegree,he] at hd)
  obtain ⟨t,_,ht⟩ := (root_iff _ y).mp hy
  exact ⟨t,ht⟩

/-- Defined for every base scalar, whether or not its fibre has a rational point. -/
def fiberDegree (a : k) := degree k (exists_parameter a).choose

theorem fiberDegree_eq {a : k} (x : Parameter K) (ha : invariant x = algebraMap k K a) :
    fiberDegree a = degree k x := by
  have := Module.finite_of_finite k (M := (fiberPolynomial a).SplittingField)
  exact same_degree k _ x (exists_parameter a).choose_spec ha

theorem fiberDegree_cases (a : k) :
    fiberDegree a = 1 ∨ fiberDegree a = 2 ∨ fiberDegree a = 3 := by
  have := Module.finite_of_finite k (M := (fiberPolynomial a).SplittingField)
  exact degree_cases k _ ⟨a,(exists_parameter a).choose_spec.symm⟩

theorem realizes_iff (a : k) (L : Type*) [Field L] [Algebra k L] [Finite L] :
    algebraMap k L a ∈ Set.range unlabelledInvariant ↔ fiberDegree a ∣ finrank k L := by
  have := Module.finite_of_finite k (M := (fiberPolynomial a).SplittingField)
  rw [mem_range_unlabelledInvariant]
  exact root_iff_dvd k L _ (exists_parameter a).choose_spec

omit [Fintype k] in
theorem fiberDegree_one (a : k) : fiberDegree a = 1 ↔ a ∈ Set.range unlabelledInvariant :=
  rational_fiber k _ (exists_parameter a).choose_spec

theorem count_degree_one :
    6 * Nat.card {a : k // fiberDegree a = 1} =
      Nat.card k - 2 + 3 * swapCount k + 2 * cycleCount k := by
  simpa only [fiberDegree_one] using count_invariants k

end
end Applications.Matroid.FourPoint
