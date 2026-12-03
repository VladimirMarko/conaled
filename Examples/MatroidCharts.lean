import Applications.Matroid.PluckerCharts
import Examples.MatroidCoefficients
import Mathlib.Tactic.Ring
import Applications.Matroid.BandLocalization
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Consumers of constructed band presentations and Plücker charts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCharts
open Applications.Matroid Applications.Matroid.Coefficients PluckerCharts

/-- An integral chart family with a freely varying coordinate and four zero coordinates. -/
def integralTuple (n : ℤ) : Coordinate → ℤ
  | .p12 => 1
  | .p13 => n
  | _ => 0

def integralPoint (n : ℤ) : Chart .p12 ℤ :=
  ⟨integralTuple n, rfl, by simp [quadric, integralTuple, IsNull]⟩

/-- The point is realized by the public presentation equivalence. -/
def integralMap (n : ℤ) : Hom (Algebra .p12) ℤ := (homEquiv .p12).symm (integralPoint n)

@[simp] theorem integralMap_coordinate (n : ℤ) (i : Coordinate) :
    integralMap n (coordinate .p12 i) = integralTuple n i := homEquiv_symm_coordinate _ _ _

/-- The loop stratum allows zero coordinates. -/
theorem loop_coordinates :
    integralMap 0 (coordinate .p12 .p12) = 1 ∧
    integralMap 0 (coordinate .p12 .p13) = 0 ∧
    integralMap 0 (coordinate .p12 .p14) = 0 ∧
    integralMap 0 (coordinate .p12 .p23) = 0 ∧
    integralMap 0 (coordinate .p12 .p24) = 0 ∧
    integralMap 0 (coordinate .p12 .p34) = 0 := by simp [integralTuple]

/-- A normalized chart contains nonzero nonunits. -/
theorem integral_two_nonunit :
    integralMap 2 (coordinate .p12 .p13) ≠ 0 ∧
    ¬ IsUnit (integralMap 2 (coordinate .p12 .p13)) := by
  norm_num [integralTuple, Int.isUnit_iff]

def modTwo : Hom ℤ (ZMod 2) := Hom.ofRingHom (Int.castRingHom (ZMod 2))

/-- Coefficient change can kill a nonzero coordinate while preserving normalization. -/
theorem modTwo_changes_support :
    integralMap 2 (coordinate .p12 .p13) ≠ 0 ∧
    (modTwo.comp (integralMap 2)) (coordinate .p12 .p13) = 0 ∧
    (homEquiv .p12 (modTwo.comp (integralMap 2))).val .p12 = 1 := by
  norm_num [integralTuple, modTwo, Hom.comp_apply, Hom.ofRingHom]
  exact ZMod.natCast_self 2

/-- The one-element coefficient ring still has a normalized chart point. -/
def trivialPoint : Chart .p12 (ZMod 1) :=
  ⟨fun _ => 0, Subsingleton.elim _ _, by simp [quadric, IsNull]⟩

theorem trivial_represented :
    homEquiv .p12 ((homEquiv .p12).symm trivialPoint) = trivialPoint :=
  (homEquiv .p12).apply_symm_apply trivialPoint

/-- A second quotient imposes the closed support condition q34 = 0. -/
def supportRelation (s : Multiset (Algebra .p12)) : Prop := s = {coordinate .p12 .p34}

abbrev SupportAlgebra := (NullIdeal.generated supportRelation).Quotient

def supportMap : Hom (Algebra .p12) SupportAlgebra :=
  (NullIdeal.generated supportRelation).projection

theorem supportMap_zero : supportMap (coordinate .p12 .p34) = 0 := by
  apply (Band.null_singleton_iff _).mp
  exact (NullIdeal.generated supportRelation).null_map_iff {coordinate .p12 .p34} |>.mpr
    (NullIdeal.generated_contains rfl)

/-- The support quotient genuinely identifies two different free monomials. -/
theorem support_identifies :
    supportMap (coordinate .p12 .p13) * supportMap (coordinate .p12 .p24) =
      supportMap (coordinate .p12 .p14) * supportMap (coordinate .p12 .p23) :=
  support_equation supportMap supportMap_zero

/-- Zero denominators are accepted and produce the trivial localized band. -/
theorem zero_localization : Subsingleton (BandLocalization.Carrier (Submonoid.powers (0 : ℤ))) :=
  (BandLocalization.subsingleton_iff _).mpr (Submonoid.mem_powers _)

/-- A noncancellative ring localization can collapse after an extra denominator power. -/
theorem nilpotent_localization :
    Subsingleton (BandLocalization.Carrier (Submonoid.powers (2 : ZMod 4))) :=
  (BandLocalization.subsingleton_iff _).mpr ⟨2, by decide⟩

/-- Six minors of the retained rational four-column family. -/
def rationalTuple (a : ℚ) : Coordinate → ℚ
  | .p12 => 1
  | .p13 => 1
  | .p14 => a
  | .p23 => -1
  | .p24 => -1
  | .p34 => a-1

def rationalPoint (a : ℚ) : Chart .p12 ℚ :=
  ⟨rationalTuple a, rfl, by
    simp only [quadric, rationalTuple, IsNull, ringNullRelation,
      Multiset.sum_cons, Multiset.sum_zero, ring_negative]
    ring⟩

def rationalMap (a : ℚ) : Hom (Algebra .p12) ℚ := (homEquiv .p12).symm (rationalPoint a)

@[simp] theorem rationalMap_coordinate (a : ℚ) (i : Coordinate) :
    rationalMap a (coordinate .p12 i) = rationalTuple a i := homEquiv_symm_coordinate _ _ _

/-- Distinct parameter values remain distinct represented coefficient maps. -/
theorem rational_maps_distinct : rationalMap 2 ≠ rationalMap 3 := by
  intro h
  have he := congrArg (fun f : Hom (Algebra .p12) ℚ => f (coordinate .p12 .p14)) h
  norm_num [rationalTuple] at he

def pairIndices : Coordinate → (Fin 2 → Fin 4)
  | .p12 => ![0,1]
  | .p13 => ![0,2]
  | .p14 => ![0,3]
  | .p23 => ![1,2]
  | .p24 => ![1,3]
  | .p34 => ![2,3]

/-- Chart evaluation recovers the original alternating minors, with the stated signs. -/
theorem rational_recovers_four (a : ℚ) (i : Coordinate) :
    rationalMap a (coordinate .p12 i) =
      MatroidCoefficients.fourCoordinates a (pairIndices i) := by
  rw [rationalMap_coordinate]
  cases i <;> simp [rationalTuple, pairIndices, MatroidCoefficients.fourCoordinates,
    Applications.Matroid.FieldPlucker.rankTwo, Applications.Matroid.FieldPlucker.minorTwo,
    MatroidCoefficients.fourColumns]

/-- Field chart reconstruction agrees with the newly represented coordinate map. -/
theorem rational_field_chart_recovers (a : ℚ) (i : Coordinate) :
    FieldPlucker.minor (FieldPlucker.chart (MatroidCoefficients.fourCoordinates a) ![0,1])
        (pairIndices i) = rationalMap a (coordinate .p12 i) := by
  rw [MatroidCoefficients.four_chart_recovers, rational_recovers_four]

/-- The support quotient identifies monomials that were unequal before restriction. -/
theorem support_monomials_previously_distinct :
    coordinate .p12 .p13 * coordinate .p12 .p24 ≠
      coordinate .p12 .p14 * coordinate .p12 .p23 := by
  intro h
  have he := congrArg (rationalMap 2) h
  norm_num [Hom.map_mul, rationalTuple] at he

end Examples.MatroidCharts
