import SquareKit.SmoothNilpotent
import Applications.AD.SmoothAlgebras
import Mathlib.RingTheory.AdjoinRoot

/-! Cubic jets with the actual truncated polynomial algebra. -/
noncomputable section
namespace Applications.AD.CubicStage
open Polynomial SquareKit.SmoothAlgebra Nilpotent

abbrev Stage := AdjoinRoot (X ^ 4 : ℝ[X])

def ε : Stage := AdjoinRoot.root _

theorem fourth : ε ^ 4 = 0 := by
  rw [ε, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem cubic_ne : ε ^ 3 ≠ 0 := by
  rw [ε, ← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff]
  intro h
  simpa using h 3 (by decide)

def evaluate {A : Type*} [CommRing A] [Algebra ℝ A] (t : A) (ht : t^4 = 0) : Stage →ₐ[ℝ] A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℝ A) t (by simp [ht])

@[simp] theorem evaluate_ε {A : Type*} [CommRing A] [Algebra ℝ A] (t : A) (ht : t^4 = 0) :
    evaluate t ht ε = t := AdjoinRoot.liftAlgHom_root _ _ _ _

def residue : Stage →ₐ[ℝ] ℝ := evaluate 0 (by norm_num)

theorem ker_le : RingHom.ker residue ≤ Ideal.span {ε} := by
  intro z hz
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [RingHom.mem_ker, residue, evaluate, AdjoinRoot.liftAlgHom_mk] at hz
  have hc : p.coeff 0 = 0 := by
    change p.eval 0 = 0 at hz
    simpa [coeff_zero_eq_eval_zero] using hz
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hc
  rw [map_mul, AdjoinRoot.mk_X]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton ε))

def augmentation : Augmentation Stage where
  residue := residue
  order := 3
  nilpotent := by
    apply le_bot_iff.mp
    refine (Ideal.pow_right_mono ker_le _).trans ?_
    rw [Ideal.span_singleton_pow, show 3+1 = 4 by rfl, fourth, Ideal.span_singleton_zero]

def truncate : Stage →ₐ[ℝ] SecondStage.stageAlgebra :=
  evaluate SecondStage.epsilon (by rw [pow_succ, SecondStage.epsilon_cube, zero_mul])

def reparam (a b c : ℝ) : Stage →ₐ[ℝ] Stage :=
  evaluate (a • ε + b • ε^2 + c • ε^3) (by
    have h : a • ε + b • ε^2 + c • ε^3 =
        ε * (algebraMap ℝ Stage a + algebraMap ℝ Stage b * ε + algebraMap ℝ Stage c * ε^2) := by
      simp only [Algebra.smul_def]
      ring
    rw [h, mul_pow, fourth, zero_mul])

@[simp] theorem reparam_ε (a b c : ℝ) :
    reparam a b c ε = a • ε + b • ε^2 + c • ε^3 := evaluate_ε _ _

theorem truncate_reparam (a b c : ℝ) :
    truncate.comp (reparam a b c) = (SecondStage.reparam a b).comp truncate := by
  apply AdjoinRoot.algHom_ext
  change truncate (reparam a b c ε) = SecondStage.reparam a b (truncate ε)
  rw [reparam_ε, map_add, map_add, map_smul, map_smul, map_smul, map_pow, map_pow,
    truncate, evaluate_ε, SecondStage.epsilon_cube, smul_zero, add_zero, SecondStage.reparam_epsilon]
  simp only [Algebra.smul_def]

theorem no_eval_one {A : Type*} [CommRing A] [Algebra ℝ A] [Nontrivial A]
    (φ : Stage →ₐ[ℝ] A) : φ ε ≠ 1 := by
  intro h
  have e := congrArg φ fourth
  simp [h] at e

end Applications.AD.CubicStage
