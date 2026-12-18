import Applications.Matroid.PluckerChartRing
import SquareKit.GradedQuotient
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The integral Plücker quadric from its homogeneous equation, before any
choice of chart. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial SquareKit
namespace Applications.Matroid.PluckerCharts.Ordinary
open IntegralChart

abbrev polynomialGrading := homogeneousSubmodule Coordinate ℤ
local instance : GradedRing polynomialGrading := MvPolynomial.gradedAlgebra

abbrev quadricIdeal := Ideal.span ({equation} : Set (MvPolynomial Coordinate ℤ))
abbrev ConeRing := MvPolynomial Coordinate ℤ ⧸ quadricIdeal

lemma homogeneous : quadricIdeal.IsHomogeneous polynomialGrading := by
  apply Ideal.homogeneous_span
  rintro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  refine ⟨2, ?_⟩
  exact ((IsHomogeneous.mul (isHomogeneous_X ℤ _) (isHomogeneous_X ℤ _)).sub
    ((isHomogeneous_X ℤ _).mul (isHomogeneous_X ℤ _))).add
      ((isHomogeneous_X ℤ _).mul (isHomogeneous_X ℤ _))

abbrev grading := GradedQuotient.piece polynomialGrading quadricIdeal
instance : GradedRing grading := GradedQuotient.grading _ _ homogeneous

def variableClass (i : Coordinate) : ConeRing := Ideal.Quotient.mk quadricIdeal (X i)

lemma degree (i : Coordinate) : variableClass i ∈ grading 1 :=
  (GradedQuotient.mem _ _).mpr ⟨_, isHomogeneous_X ℤ i, rfl⟩

lemma relation : variableClass .p12 * variableClass .p34 -
    variableClass .p13 * variableClass .p24 + variableClass .p14 * variableClass .p23 = 0 := by
  have h : Ideal.Quotient.mk quadricIdeal equation = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simpa only [equation, map_add, map_sub, map_mul, variableClass] using h

abbrev quadricScheme := Proj grading
abbrev patch (j : Coordinate) := Proj.basicOpen grading (variableClass j)

theorem covers : ⨆ j, patch j = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' grading variableClass (fun i => ⟨1, degree i⟩)
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [show (C n : MvPolynomial Coordinate ℤ) = n by simp, map_intCast]
    exact intCast_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

end Applications.Matroid.PluckerCharts.Ordinary
