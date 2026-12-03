import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Analysis.Complex.Basic
/-! The standard étale algebra t² = x with 2t(t + 1) inverted, its fiber at x = 1,
and the rational-function obstruction to a generic section. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial
namespace AlgebraicGeometry.Nisnevich.Quadratic

/-- The equation t² = x with its derivative and t + 1 inverted. -/
def pair : StandardEtalePair (Polynomial ℚ) where
  f := X ^ 2 - C X
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := derivative (X ^ 2 - C X) * (X + 1)
  cond := ⟨X + 1, 0, 1, by simp⟩

/-- Odd degree prevents x from being a square in the rational function field. -/
lemma no_generic_root (x : RatFunc ℚ) : x ^ 2 ≠ RatFunc.X := by
  intro h
  have hx : x ≠ 0 := by
    intro hx
    have hz : (RatFunc.X : RatFunc ℚ) = 0 := by simpa [hx] using h.symm
    have := congrArg RatFunc.intDegree hz
    norm_num at this
  have hd := RatFunc.intDegree_mul hx hx
  rw [← pow_two, h] at hd
  simp only [RatFunc.intDegree_X] at hd
  omega

lemma no_generic_map (x : RatFunc ℚ) : ¬ pair.HasMap x := by
  intro h
  apply no_generic_root x
  simpa [pair] using (sub_eq_zero.mp (show x ^ 2 - RatFunc.X = 0 by
    simpa [pair] using h.1))

/-- In the fiber over x = 1, inverting t + 1 removes the other root. -/
lemma fiber_root {A : Type*} [CommRing A] [Algebra ℚ A] (x : A)
    (h : (pair.map (Polynomial.evalRingHom (1 : ℚ))).HasMap x) : x = 1 := by
  have hs : x ^ 2 - 1 = 0 := by simpa [pair, StandardEtalePair.HasMap] using h.1
  have hu : IsUnit (x + 1) := by
    have hg := h.2
    simp [pair] at hg
    exact hg.2
  have he : (x - 1) * (x + 1) = 0 := by linear_combination hs
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp he)

def fiberPair := pair.map (Polynomial.evalRingHom (1 : ℚ))
lemma fiber_one : fiberPair.HasMap (1 : ℚ) := by
  constructor <;> norm_num [fiberPair, pair, StandardEtalePair.HasMap]

def fiberEquiv : fiberPair.Ring ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofAlgHom (fiberPair.lift 1 fiber_one) (Algebra.ofId ℚ fiberPair.Ring)
    (by ext)
    (by
      apply fiberPair.hom_ext
      simp only [AlgHom.comp_apply, StandardEtalePair.lift_X, AlgHom.id_apply,
        map_one]
      exact (fiber_root fiberPair.X fiberPair.hasMap_X).symm)

def presentation : StandardEtalePresentation (Polynomial ℚ) pair.Ring where
  P := pair
  x := pair.X
  hasMap := pair.hasMap_X
  lift_bijective := by simpa using Function.bijective_id

section Fiber
local instance : Algebra (Polynomial ℚ) ℚ :=
  (Polynomial.evalRingHom (1 : ℚ)).toAlgebra
open scoped TensorProduct

/-- The actual tensor-product fiber algebra over x = 1 is Q. -/
def tensorFiberEquiv : (ℚ ⊗[Polynomial ℚ] pair.Ring) ≃ₐ[ℚ] ℚ :=
  (presentation.baseChange (T := ℚ)).equivRing.trans fiberEquiv
end Fiber
end AlgebraicGeometry.Nisnevich.Quadratic
