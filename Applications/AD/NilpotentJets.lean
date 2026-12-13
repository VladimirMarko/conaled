import Applications.AD.Jets
import SquareKit.SmoothNilpotent
import Mathlib.Algebra.Polynomial.Taylor

/-! Evaluate a compiled polynomial jet in a real algebra at a nilpotent increment. -/
noncomputable section
namespace Applications.AD.Jets
open Polynomial SquareKit.SmoothAlgebra Nilpotent

theorem normalized_eq_taylor (p : Poly) (x : ℝ) (n : ℕ) :
    jet p n x / n.factorial = (taylor x p).coeff n := by
  rw [taylor_coeff, jet, derivativeN, ← factorial_smul_hasseDeriv, LinearMap.smul_apply,
    eval_smul, nsmul_eq_mul]
  field_simp

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def expansion (p : Poly) (x : ℝ) (d : A) (N : ℕ) : A :=
  ∑ k ∈ Finset.range (N+1), (jet p k x / k.factorial) • d^k

/-- Terms beyond the chosen cutoff vanish even if the polynomial degree is larger. -/
theorem expansion_eq (p : Poly) (x : ℝ) (d : A) {N : ℕ} (hd : d^(N+1) = 0) :
    expansion p x d N = aeval (algebraMap ℝ A x + d) p := by
  have h : aeval d (taylor x p) = aeval (algebraMap ℝ A x + d) p := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  rw [← h, aeval_eq_sum_range' (n := (taylor x p).natDegree + N + 1) (by omega), expansion]
  simp_rw [normalized_eq_taylor]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)) hd, smul_zero]

def smoothPolynomial : Poly →ₐ[ℝ] freeAlgebra 1 := aeval (generator (0 : Fin 1))

theorem smooth_expansion (a : Augmentation A) (p : Poly) (x : ℝ) (d : A)
    {N : ℕ} (hd : d^(N+1) = 0) :
    a.eval (fun _ : Fin 1 => algebraMap ℝ A x + d) (smoothPolynomial p) =
      expansion p x d N := by
  rw [expansion_eq p x d hd]
  change ((a.eval _).comp smoothPolynomial) p = _
  congr 1
  apply Polynomial.algHom_ext
  simp [smoothPolynomial]

theorem expansion_natural (φ : A →ₐ[ℝ] B) (p : Poly) (x : ℝ) (d : A) (N : ℕ) :
    φ (expansion p x d N) = expansion p x (φ d) N := by
  simp [expansion, map_smul]

theorem compiled_expansion (a : Augmentation A) (e : Expr) (x : ℝ) (d : A)
    {N : ℕ} (hd : d^(N+1) = 0) :
    a.eval (fun _ : Fin 1 => algebraMap ℝ A x + d) (smoothPolynomial (compile e)) =
      ∑ k ∈ Finset.range (N+1), (iteratedDeriv k (denote e) x / k.factorial) • d^k := by
  rw [smooth_expansion a _ _ _ hd, expansion]
  simp_rw [compile_jet_correct]

/-- The augmentation bound supplies a cutoff without a chosen basis. -/
theorem expansion_at (a : Augmentation A) (p : Poly) (z : A) :
    a.eval (fun _ : Fin 1 => z) (smoothPolynomial p) =
      expansion p (a.residue z) (z - algebraMap ℝ A (a.residue z)) a.order := by
  have h := Ideal.pow_mem_pow (a.displacement z) (a.order+1)
  rw [a.nilpotent, Ideal.mem_bot] at h
  simpa only [add_sub_cancel] using
    smooth_expansion a p (a.residue z) _ h

/-- A change of algebra can also change the truncation order. -/
theorem change_algebra (a : Augmentation A) (b : Augmentation B) (φ : A →ₐ[ℝ] B)
    (p : Poly) (z : A) :
    φ (expansion p (a.residue z) (z - algebraMap ℝ A (a.residue z)) a.order) =
      expansion p (b.residue (φ z)) (φ z - algebraMap ℝ B (b.residue (φ z))) b.order := by
  rw [← expansion_at, ← expansion_at]
  exact congrArg (fun f : freeAlgebra 1 →ₐ[ℝ] B => f (smoothPolynomial p))
    (a.natural b φ (fun _ : Fin 1 => z)).symm

end Applications.AD.Jets
