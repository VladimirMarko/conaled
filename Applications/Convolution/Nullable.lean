import Applications.Convolution.Proper
import Mathlib.Data.ENat.Monoid

/-! Nullable word closure from a selected scalar star and existing proper closure.
The recursive specification does not assume uniqueness of nullable fixed points. -/
namespace Convolution
open scoped Computability
variable {α R T : Type*} [Semiring R]

/-- A coefficient concentrated at the empty word. -/
def constantSeries (r : R) : Series α R := scale r 1

@[simp] theorem constantSeries_nil (r : R) : (constantSeries r : Series α R) [] = r := by
  simp [constantSeries, scale]
@[simp] theorem constantSeries_cons (r : R) (a : α) (w : List α) :
    constantSeries r (a :: w) = 0 := by simp [constantSeries, scale]

theorem scale_mul (r : R) (f g : Series α R) : scale r f * g = scale r (f*g) :=
  Series.ext_coeff (conv_scale_left r f.coeff g.coeff)

theorem constantSeries_mul (r : R) (f : Series α R) : constantSeries r * f = scale r f := by
  rw [constantSeries, scale_mul, one_mul]

@[simp] theorem constantSeries_one : constantSeries (1 : R) = (1 : Series α R) := by
  apply Series.ext_coeff
  intro w
  simp [constantSeries, scale]

/-- Remove exactly the nullable coefficient, without requiring subtraction. -/
def properPart (f : Series α R) : Series α R :=
  ⟨fun w => match w with | [] => 0 | a :: w => f (a :: w)⟩

@[simp] theorem properPart_nil (f : Series α R) : properPart f [] = 0 := rfl
@[simp] theorem properPart_cons (f : Series α R) (a : α) (w : List α) :
    properPart f (a :: w) = f (a :: w) := rfl

theorem properPart_eq (f : Series α R) (hf : Proper f) : properPart f = f := by
  apply Series.ext_coeff
  intro w
  cases w with
  | nil => exact hf.symm
  | cons => rfl

section Star
variable [KStar R]

/-- The primitive scalar law sufficient for left unfolding. No idempotence is imposed. -/
class LeftStarUnfold (R : Type*) [Semiring R] [KStar R] : Prop where
  unfold_left (r : R) : r∗ = 1 + r * r∗

/-- Consuming factors with all preceding empty factors absorbed into their coefficient. -/
def nullableBody (f : Series α R) : Series α R := constantSeries ((f [])∗) * properPart f

theorem nullableBody_proper (f : Series α R) : Proper (nullableBody f) := by
  simp [Proper, nullableBody]

/-- The chosen nullable closure, constructed from finite proper closure. -/
def nullableStar (f : Series α R) : Series α R :=
  properStar (nullableBody f) * constantSeries ((f [])∗)

@[simp] theorem nullableStar_nil (f : Series α R) : nullableStar f [] = (f [])∗ := by
  simp [nullableStar]

theorem nullableStar_solution (f : Series α R) :
    nullableStar f = nullableBody f * nullableStar f + constantSeries ((f [])∗) :=
  properStar_solution _ _ (nullableBody_proper f)

theorem nullableStar_cons (f : Series α R) (a : α) (w : List α) :
    nullableStar f (a :: w) = (f [])∗ * (derivative a f * nullableStar f) w := by
  have h := congrArg (fun s : Series α R => s (a :: w)) (nullableStar_solution f)
  rw [nullableBody, mul_assoc, constantSeries_mul] at h
  change nullableStar f (a :: w) =
    (f [])∗ * convolution (fun v => f (a :: v)) (nullableStar f).coeff w
  simpa [scale, mul_cons, derivative] using h

/-- The scalar factor remains on the left for noncommutative coefficients. -/
theorem derivative_nullableStar (f : Series α R) (a : α) :
    derivative a (nullableStar f) = scale ((f [])∗) (derivative a f * nullableStar f) :=
  Series.ext_coeff (nullableStar_cons f a)

theorem nullableStar_unfold_left [LeftStarUnfold R] (f : Series α R) :
    nullableStar f = 1 + f * nullableStar f := by
  apply Series.ext_coeff
  intro w
  cases w with
  | nil => simpa using LeftStarUnfold.unfold_left (f [])
  | cons a w =>
    simp only [add_apply, one_cons, zero_add, mul_cons]
    rw [nullableStar_cons]
    change (f [])∗ * (derivative a f * nullableStar f) w =
      f [] * ((f [])∗ * (derivative a f * nullableStar f) w) +
        (derivative a f * nullableStar f) w
    conv_lhs => rw [LeftStarUnfold.unfold_left]
    simp only [add_mul, one_mul, mul_assoc, add_comm]

theorem nullableStar_eq_properStar (f : Series α R) (hf : Proper f) (hzero : (0 : R)∗ = 1) :
    nullableStar f = properStar f := by
  simp [nullableStar, nullableBody, show f [] = 0 from hf, hzero, properPart_eq f hf]

theorem scalar_star_zero [LeftStarUnfold R] : (0 : R)∗ = 1 := by
  simpa using LeftStarUnfold.unfold_left (0 : R)

theorem nullableStar_eq_properStar_of_unfold [LeftStarUnfold R]
    (f : Series α R) (hf : Proper f) : nullableStar f = properStar f :=
  nullableStar_eq_properStar f hf scalar_star_zero

/-- Uniqueness is for the normalized consuming equation, not arbitrary nullable unfolding. -/
theorem nullable_solution_unique (f x : Series α R)
    (hx : x = nullableBody f * x + constantSeries ((f [])∗)) : x = nullableStar f :=
  eq_properStar_mul _ _ _ (nullableBody_proper f) hx

end Star

section Transport
variable [Semiring T]

@[simp] theorem map_constantSeries (φ : R →+* T) (r : R) :
    mapCoefficients φ (constantSeries r : Series α R) = constantSeries (φ r) := by
  apply Series.ext_coeff
  intro w
  cases w <;> simp [mapCoefficients, constantSeries, scale]

@[simp] theorem map_properPart (φ : R →+* T) (f : Series α R) :
    mapCoefficients φ (properPart f) = properPart (mapCoefficients φ f) := by
  apply Series.ext_coeff
  intro w
  cases w <;> simp [mapCoefficients, properPart]

/-- A semiring map must also preserve the selected scalar star. -/
theorem map_nullableStar [KStar R] [KStar T] (φ : R →+* T)
    (hstar : ∀ r, φ (r∗) = (φ r)∗) (f : Series α R) :
    mapCoefficients φ (nullableStar f) = nullableStar (mapCoefficients φ f) := by
  simp only [nullableStar, nullableBody, map_mul, map_properStar, map_constantSeries,
    map_properPart, hstar]
  rfl
end Transport

/-- Existing idempotent Kleene algebras are one specialization, not the counting interface. -/
instance (R : Type*) [KleeneAlgebra R] : LeftStarUnfold R where
  unfold_left _ := one_add_mul_kstar.symm

namespace ExtendedCount

/-- Scalar closure of extended counts: any positive loop has infinitely many iterations. -/
def star (n : ℕ∞) : ℕ∞ := if n = 0 then 1 else ⊤

scoped instance : KStar ℕ∞ := ⟨star⟩

scoped instance : LeftStarUnfold ℕ∞ where
  unfold_left n := by
    change star n = 1 + n * star n
    by_cases hn : n = 0 <;> simp [star, hn, ENat.mul_top]

@[simp] theorem star_zero : (0 : ℕ∞)∗ = 1 := by rfl
@[simp] theorem star_nonzero {n : ℕ∞} (hn : n ≠ 0) : n∗ = ⊤ := by
  exact ite_eq_right hn

/-- Concrete Conway sum identity; this does not assert a general series lifting. -/
theorem star_add (a b : ℕ∞) : (a + b)∗ = a∗ * (b * a∗)∗ := by
  by_cases ha : a = 0
  · subst a; simp
  · by_cases hb : b = 0
    · subst b; simp
    · simp [star_nonzero ha, add_eq_zero, ha, hb, ENat.mul_top hb]

/-- Concrete Conway product identity. -/
theorem star_mul (a b : ℕ∞) : (a * b)∗ = 1 + a * (b * a)∗ * b := by
  by_cases ha : a = 0
  · subst a; simp
  · by_cases hb : b = 0
    · subst b; simp
    · simp [star_nonzero (mul_ne_zero ha hb), star_nonzero (mul_ne_zero hb ha),
        ENat.mul_top ha, ENat.top_mul hb]

/-- Unfolding does not justify replacing an arbitrary solution by the selected one. -/
theorem nonunique_unfold_solution :
    (1 : ℕ∞) = 1 * 1 + 0 ∧ (1 : ℕ∞) ≠ (1 : ℕ∞)∗ * 0 := by simp

/-- The scalar coefficient algebra still distinguishes one and two choices. -/
theorem not_idempotent : (1 : ℕ∞) + 1 ≠ 1 := by decide

/-- Forget counts to the zero/one subsemiring of languages. -/
def supportCoefficient : ℕ∞ →+* Language Unit where
  toFun n := if n = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [ha, hb, add_eq_zero]
  map_mul' a b := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [ha, hb, mul_eq_zero]

theorem supportCoefficient_star (n : ℕ∞) : supportCoefficient (n∗) = (supportCoefficient n)∗ := by
  by_cases hn : n = 0 <;> simp [supportCoefficient, hn]

end ExtendedCount
end Convolution
