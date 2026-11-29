import Applications.Convolution.Nullable
import Applications.Languages.Witnesses
import Examples.GeneralizedConvolution
import Mathlib.SetTheory.Cardinal.Finite

/-! Nullable counts, proper recovery, coefficient transport and infinite empty parses. -/
namespace Examples.NullableConvolution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Convolution
open scoped Computability Convolution.ExtendedCount

/-- One empty choice and two ways to consume `false`. -/
def nullable : Series Bool ℕ∞ := ⟨fun w => match w with
  | [] => 1
  | [false] => 2
  | _ => 0⟩

theorem empty_count : nullableStar nullable [] = ⊤ := by
  rw [nullableStar_nil]
  exact ExtendedCount.star_nonzero (by decide)

theorem letter_count : nullableStar nullable [false] = ⊤ := by
  rw [nullableStar_cons]
  change (1 : ℕ∞)∗ * (2 * nullableStar nullable []) = ⊤
  rw [empty_count]
  simp

theorem rejected_letter : nullableStar nullable [true] = 0 := by
  rw [nullableStar_cons]
  change (1 : ℕ∞)∗ * (0 * nullableStar nullable []) = 0
  simp

theorem two_letter_count : nullableStar nullable [false, false] = ⊤ := by
  rw [nullableStar_cons]
  change (1 : ℕ∞)∗ * (2 * nullableStar nullable [false] + 0 * nullableStar nullable []) = ⊤
  rw [letter_count]
  simp

example : derivative false (nullableStar nullable) =
    scale ((nullable [])∗) (derivative false nullable * nullableStar nullable) :=
  derivative_nullableStar _ _

/-- The first proper client retains its finite count, even after extending coefficients. -/
def extendedProper : Series Unit ℕ∞ :=
  mapCoefficients (Nat.castRingHom ℕ∞) GeneralizedConvolution.ambiguous

theorem extendedProper_proper : Proper extendedProper := rfl

theorem proper_count_seven : nullableStar extendedProper [(), ()] = 7 := by
  rw [nullableStar_eq_properStar_of_unfold _ extendedProper_proper]
  rw [extendedProper, ← map_properStar]
  change (properStar GeneralizedConvolution.ambiguous [(), ()] : ℕ∞) = 7
  rw [GeneralizedConvolution.ambiguous_count]
  rfl

/-- Forgetting counts preserves the selected closure through the public map contract. -/
theorem support_transport :
    mapCoefficients ExtendedCount.supportCoefficient (nullableStar nullable) =
      nullableStar (mapCoefficients ExtendedCount.supportCoefficient nullable) :=
  map_nullableStar _ ExtendedCount.supportCoefficient_star _

theorem support_letter :
    mapCoefficients ExtendedCount.supportCoefficient (nullableStar nullable) [false] = 1 := by
  change ExtendedCount.supportCoefficient (nullableStar nullable [false]) = 1
  rw [letter_count]
  simp [ExtendedCount.supportCoefficient]

/-- A single empty parse already gives arbitrarily many star parses. -/
def emptyWitness : LanguageWitnesses.Language Bool
  | [] => Unit
  | _ :: _ => Empty

def emptyStarParse (n : ℕ) : LanguageWitnesses.Star emptyWitness [] :=
  (LanguageWitnesses.nullableStarIso emptyWitness).backward (List.replicate n ())

theorem emptyStarParse_injective : Function.Injective emptyStarParse := by
  intro m n h
  have h' := congrArg (fun p =>
    ((LanguageWitnesses.nullableStarIso emptyWitness).forward p).length) h
  simpa only [emptyStarParse, LanguageWitnesses.Iso.forward_backward,
    List.length_replicate] using h'

/-- This particular witness type has infinite extended cardinality, not finite cardinality. -/
theorem empty_witness_count : ENat.card (LanguageWitnesses.Star emptyWitness []) =
    nullableStar nullable [] := by
  let := Infinite.of_injective emptyStarParse emptyStarParse_injective
  rw [ENat.card_eq_top_of_infinite, empty_count]

example (P : LanguageWitnesses.Language Bool) (a : Bool) (w : List Bool) :
    LanguageWitnesses.Iso (LanguageWitnesses.Star P (a :: w))
      (List (P []) × LanguageWitnesses.Concat (LanguageWitnesses.derivative P a)
        (LanguageWitnesses.Star P) w) := LanguageWitnesses.derivativeStarIso P a w

/-- The existing obstruction is retained over natural coefficients. -/
example (f s : Series Bool ℕ) (hf : f [] = 1) : s ≠ 1 + f*s :=
  no_nat_nullable_star f s hf

example : (1 : ℕ∞) = 1 * 1 + 0 ∧ (1 : ℕ∞) ≠ (1 : ℕ∞)∗ * 0 :=
  ExtendedCount.nonunique_unfold_solution

section NoncommutativeControl
open GeneralizedConvolution

/-- An intentionally non-unfolding operation tests the distinction between operation and laws. -/
local instance : KStar Mat := ⟨fun _ => upper⟩

def factorProbe : Series Unit Mat := ⟨fun w => match w with
  | [_] => lower
  | _ => 0⟩

theorem scalar_factor_order : (nullableStar factorProbe [()]) 0 1 = 1 := by
  rw [nullableStar_cons]
  change (upper * (lower * nullableStar factorProbe [])) 0 1 = 1
  rw [nullableStar_nil]
  decide

theorem moving_scalar_changes_result :
    ((derivative () factorProbe * nullableStar factorProbe) [] * (factorProbe [])∗) 0 1 = 0 := by
  change ((lower * nullableStar factorProbe []) * upper) 0 1 = 0
  rw [nullableStar_nil]
  decide

theorem operation_does_not_supply_unfold : ¬ LeftStarUnfold Mat := by
  intro h
  let := h
  have hz : (0 : Mat)∗ = 1 := scalar_star_zero
  have bad : (0 : ℕ) = 1 := congrArg (fun m : Mat => m 0 0) hz
  exact Nat.zero_ne_one bad
end NoncommutativeControl

end Examples.NullableConvolution
