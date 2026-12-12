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

end Examples.NormalizedJets
