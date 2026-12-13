import Applications.AD.NilpotentJets
import Applications.AD.CubicStage
import Applications.Convolution.Factorial
import Examples.ShuffleJets
import Applications.AD.SmoothSecondStage
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.ZMod.Basic

/-! Taylor coefficients along the path t ↦ p(x + t). -/
noncomputable section
namespace Examples.NormalizedJets
open Applications.AD.Jets Applications.AD.SecondStage
open Convolution.Factorial
open Convolution.Factorial renaming normalize → scaleJet

def coefficients (p : Poly) (x : ℝ) := scaleJet (fun n => jet p n x)

theorem analytic (p : Poly) (x : ℝ) (n : ℕ) :
    coefficients p x n = iteratedDeriv n (fun y => p.eval y) x / n.factorial := by
  rw [coefficients, scaleJet, jet_correct, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

theorem along_path (p : Poly) (x : ℝ) (n : ℕ) :
    coefficients p x n = iteratedDeriv n (fun t => p.eval (x+t)) 0 / n.factorial := by
  rw [analytic, iteratedDeriv_comp_const_add n (fun y => p.eval y) x]
  simp

theorem product (p q : Poly) (x : ℝ) :
    coefficients (p*q) x = cauchy (coefficients p x) (coefficients q x) := by
  have h : (fun n => jet (p*q) n x) =
      binomial (fun n => jet p n x) (fun n => jet q n x) := by
    funext n
    simpa only [Convolution.Shuffle.convolution_length (fun k => jet p k x)
      (fun k => jet q k x), List.length_replicate, binomial] using
      ShuffleJets.jet_mul_shuffle p q (List.replicate n ()) x
  unfold coefficients
  rw [h]
  exact normalize_all (fun n => rational_units ℝ n n le_rfl) _ _

def quadratic (p : Poly) (x : ℝ) : stageAlgebra :=
  ofCoeff (coefficients p x 0) (coefficients p x 1) (coefficients p x 2)

theorem quadratic_coeff (p : Poly) (x : ℝ) :
    coeff (quadratic p x) = (p.eval x, deriv (fun t => p.eval (x+t)) 0,
      (1/2 : ℝ) * iteratedDeriv 2 (fun t => p.eval (x+t)) 0) := by
  rw [quadratic, coeff_ofCoeff, along_path, along_path, along_path]
  norm_num [Nat.factorial, iteratedDeriv_one]
  ring

theorem quadratic_mul (p q : Poly) (x : ℝ) :
    quadratic (p*q) x = quadratic p x * quadratic q x := by
  apply Applications.AD.SecondStage.ext
  simp only [quadratic, coeff_mul, coeff_ofCoeff, product, cauchy_eq]
  norm_num [Finset.sum_range_succ]
  constructor <;> ring

example (x : ℝ) : quadratic (Polynomial.X ^ 2) x = ofCoeff (x^2) (2*x) 1 := by
  simp only [quadratic, coefficients, scaleJet, jet_monomial, Ring.inverse_eq_inv]
  norm_num [Nat.factorial, Nat.descFactorial]

example {R : Type*} [Semiring R] (f g : ℕ → R) :
    scaleJet (binomial f g) 0 = cauchy (scaleJet f) (scaleJet g) 0 :=
  normalize_binomial (N := 0) (by intro n hn; simp [Nat.eq_zero_of_le_zero hn]) f g le_rfl

example (f g : ℕ → ℝ) : scaleJet (binomial f g) 2 =
    cauchy (scaleJet (fun i => if i ≤ 2 then f i else 0))
      (scaleJet (fun i => if i ≤ 2 then g i else 0)) 2 :=
  restrict_mul (rational_units ℝ 3) (M := 2) (by decide)
    (fun _ hi => (ite_eq_left hi).symm) (fun _ hi => (ite_eq_left hi).symm) le_rfl

private def spike {R : Type*} [Semiring R] (a : R) (n : ℕ) := if n = 1 then a else 0

example : binomial (spike (1 : ZMod 2)) (spike 1) 2 = 0 ∧
    cauchy (spike (1 : ZMod 2)) (spike 1) 2 = 1 ∧
    ¬ UnitsThrough (ZMod 2) 2 := by
  rw [cauchy_eq]
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact (h 2 le_rfl).ne_zero (by decide)

private def upper : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

example : scaleJet (binomial (spike upper) (spike lower)) 2 ≠
    scaleJet (binomial (spike lower) (spike upper)) 2 := by
  rw [normalize_binomial (rational_units _ 2) _ _ le_rfl,
    normalize_binomial (rational_units _ 2) _ _ le_rfl, cauchy_eq, cauchy_eq]
  intro h
  have hh := congrArg (fun m => m 0 0) h
  norm_num [Finset.sum_range_succ, scaleJet, spike, upper, lower, Matrix.mul_apply,
    Fin.sum_univ_two] at hh


section Nilpotent
open Polynomial Applications.AD.CubicStage

theorem normalized_expansion {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Poly) (x : ℝ) (d : A) (N : ℕ) :
    expansion p x d N = ∑ k ∈ Finset.range (N+1), coefficients p x k • d^k := by
  simp only [expansion, coefficients, scaleJet, Ring.inverse_eq_inv, div_eq_mul_inv]
  simp only [mul_comm]

theorem cubic : expansion (X^3) 0 ε 3 = ε^3 := by
  rw [expansion_eq _ _ _ fourth]
  simp

example : expansion (X^3) 0 ε 3 ≠ 0 := cubic ▸ cubic_ne

example : truncate (expansion (X^3) 0 ε 3) = 0 := by
  rw [cubic, map_pow, truncate, evaluate_ε, Applications.AD.SecondStage.epsilon_cube]

theorem mixed :
    expansion (X^2) 0 (ε + ε^2) 3 = ε^2 + 2*ε^3 := by
  have h : reparam 1 1 0 ε = ε + ε^2 := by simp
  rw [← h, ← expansion_natural, expansion_eq _ _ _ fourth]
  simp only [map_pow, aeval_X, map_zero, zero_add, h]
  linear_combination fourth

example : expansion (X^3) 0 ε 5 = expansion (X^3) 0 ε 3 := by
  rw [expansion_eq _ _ _ (pow_eq_zero_of_le (show 4 ≤ 5+1 by decide) fourth),
    expansion_eq _ _ _ fourth]

example (p : Poly) (x : ℝ) (a b c : ℝ) :
    truncate (reparam a b c (expansion p x ε 3)) =
      expansion p x (Applications.AD.SecondStage.reparam a b (truncate ε)) 3 := by
  rw [← AlgHom.comp_apply, truncate_reparam]
  exact expansion_natural (B := Applications.AD.SecondStage.stageAlgebra) ((Applications.AD.SecondStage.reparam a b).comp truncate) p x ε 3

example : (jet (X^3) 3 0) • ε^3 ≠ expansion (X^3) 0 ε 3 := by
  have h : jet (X^3) 3 0 = 6 := by norm_num [jet_monomial]
  rw [h, cubic]
  intro he
  have hz : (5 : ℝ) • ε^3 = 0 := by
    rw [show (5 : ℝ) = 6 - 1 by norm_num, sub_smul, one_smul, he, sub_self]
  exact cubic_ne ((smul_eq_zero.mp hz).resolve_left (by norm_num))

example : expansion X 0 (0 : ℝ) 1 = expansion 0 0 (0 : ℝ) 1 ∧
    coefficients X 0 1 ≠ coefficients 0 0 1 := by
  constructor
  · simp [expansion_eq _ _ _ (show (0 : ℝ)^(1+1) = 0 by norm_num)]
  · norm_num [coefficients, scaleJet, jet, derivativeN]

end Nilpotent
end Examples.NormalizedJets
