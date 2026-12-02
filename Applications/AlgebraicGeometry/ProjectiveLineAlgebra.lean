import Mathlib.Algebra.Polynomial.Laurent

/-! The two polynomial subrings of the Laurent overlap meet in the constants. -/
noncomputable section
namespace OrdinaryProjectiveLine
open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
universe u
variable {R : Type u} [CommRing R]

@[simp] theorem coeff_toLaurent_nat (p : R[X]) (n : ℕ) :
    p.toLaurent.coeff n = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ n

theorem coeff_toLaurent_neg (p : R[X]) {n : ℤ} (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  change (m : ℤ) = n at hm
  omega

theorem polynomial_eq_constant_of_overlap {p q : R[X]}
    (h : p.toLaurent = LaurentPolynomial.invert q.toLaurent) : p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hc := congrArg (fun l : R[T;T⁻¹] => l.coeff (n+1 : ℕ)) h
    rw [coeff_toLaurent_nat, LaurentPolynomial.invert_apply,
      coeff_toLaurent_neg q (by omega)] at hc
    simpa using hc

theorem overlap_iff_constants (p q : R[X]) :
    p.toLaurent = LaurentPolynomial.invert q.toLaurent ↔
      ∃ r : R, p = Polynomial.C r ∧ q = Polynomial.C r := by
  constructor
  · intro h
    have hp := polynomial_eq_constant_of_overlap h
    have hi := congrArg (LaurentPolynomial.invert (R := R)) h
    have hq : q.toLaurent = LaurentPolynomial.invert p.toLaurent := by
      rw [LaurentPolynomial.involutive_invert] at hi
      exact hi.symm
    have hq' := polynomial_eq_constant_of_overlap hq
    have hc := congrArg (fun l : R[T;T⁻¹] => l.coeff 0) h
    simp only [LaurentPolynomial.invert_apply, neg_zero] at hc
    have hc' : p.coeff 0 = q.coeff 0 := by
      simpa only [← Int.natCast_zero, coeff_toLaurent_nat] using hc
    exact ⟨p.coeff 0, hp, hc' ▸ hq'⟩
  · rintro ⟨r, rfl, rfl⟩
    simp

theorem incompatible_coordinates [Nontrivial R] :
    (X : R[X]).toLaurent ≠ LaurentPolynomial.invert (X : R[X]).toLaurent := by
  intro h
  obtain ⟨r, hr, _⟩ := (overlap_iff_constants _ _).mp h
  have := congrArg (fun p : R[X] => p.coeff 1) hr
  simp at this
end OrdinaryProjectiveLine
