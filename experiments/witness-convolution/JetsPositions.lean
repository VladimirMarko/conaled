import Applications.Convolution.Shuffle
import Applications.AD.Jets
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A position-subset formula and the exact existing Jets formula.
The all-length equivalence with Shuffle.Coloring is not proved in this probe. -/

namespace AlternativesJetsProbe

open scoped BigOperators

theorem subset_binomial {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, f (n - s.card) * g s.card) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (f (n - k) * g k) := by
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  simpa [nsmul_eq_mul] using
    Finset.sum_powersetCard k (Finset.univ : Finset (Fin n)) (fun j => f (n - j) * g j)

theorem jet_subsets (p q : Applications.AD.Jets.Poly) (n : ℕ) (x : ℝ) :
    Applications.AD.Jets.jet (p * q) n x =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        Applications.AD.Jets.jet p (n - s.card) x *
          Applications.AD.Jets.jet q s.card x := by
  rw [subset_binomial (fun k => Applications.AD.Jets.jet p k x)
    (fun k => Applications.AD.Jets.jet q k x) n]
  exact Applications.AD.Jets.jet_leibniz p q n x

theorem shuffle_length_two {R : Type*} [Semiring R] (f g : ℕ → R) :
    Convolution.Shuffle.convolution
      (fun w : List Unit => f w.length) (fun w => g w.length) [(), ()] =
        f 2 * g 0 + (2 : R) * (f 1 * g 1) + f 0 * g 2 := by
  change (∑ d : Bool × Bool × PUnit,
    f (Convolution.Shuffle.subword false [(), ()] d).length *
      g (Convolution.Shuffle.subword true [(), ()] d).length) = _
  simp [Convolution.Shuffle.subword, Fintype.sum_prod_type,
    two_mul, add_assoc, add_comm, add_left_comm]

#check @subset_binomial
#check @jet_subsets
#check @shuffle_length_two
#print axioms subset_binomial
#print axioms jet_subsets
#print axioms shuffle_length_two

end AlternativesJetsProbe
