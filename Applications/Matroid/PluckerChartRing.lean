import Applications.Matroid.PluckerCharts
import Applications.Matroid.CoefficientRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-! # Integral rings of normalized Plücker charts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCharts.IntegralChart
open Coefficients MvPolynomial

/-- The ordinary integral Plücker equation. -/
def equation : MvPolynomial Coordinate ℤ :=
  X .p12 * X .p34 - X .p13 * X .p24 + X .p14 * X .p23

/-- The normalization and quadric equations generate the chart ideal. -/
def relations (j : Coordinate) : Ideal (MvPolynomial Coordinate ℤ) :=
  Ideal.span {X j - 1, equation}

/-- An independent polynomial presentation of the integral chart. -/
abbrev Carrier (j : Coordinate) := MvPolynomial Coordinate ℤ ⧸ relations j

/-- Coordinate classes in the polynomial quotient. -/
def coordinate (j i : Coordinate) : Carrier j := Ideal.Quotient.mk (relations j) (X i)

@[simp] theorem coordinate_self (j : Coordinate) : coordinate j j = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (relations j) (X j) - 1 = 0
  rw [← map_one (Ideal.Quotient.mk (relations j)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

variable {R : Type*} [CommRing R]

theorem null_quadric_iff (q : Coordinate → R) :
    IsNull (quadric q) ↔ q .p12 * q .p34 - q .p13 * q .p24 + q .p14 * q .p23 = 0 := by
  simp [ring_null_iff, quadric, ring_negative, sub_eq_add_neg, add_assoc]

theorem coordinate_equation (j : Coordinate) :
    coordinate j .p12 * coordinate j .p34 - coordinate j .p13 * coordinate j .p24 +
      coordinate j .p14 * coordinate j .p23 = 0 := by
  have h : Ideal.Quotient.mk (relations j) equation = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [equation, map_add, map_sub, map_mul, coordinate] using h

/-- The quotient's coordinate tuple is an independently specified chart point. -/
def point (j : Coordinate) : Chart j (Carrier j) :=
  ⟨coordinate j, coordinate_self j, (null_quadric_iff _).mpr (coordinate_equation j)⟩

/-- Evaluation factors through both defining equations. -/
def evaluate {j : Coordinate} (q : Chart j R) : Carrier j →+* R :=
  Ideal.Quotient.lift (relations j) (eval₂Hom (Int.castRingHom R) q.val) (by
    change relations j ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · change eval₂Hom (Int.castRingHom R) q.val (X j - 1) = 0
      simp [q.property.1]
    · have he : p = equation := Set.mem_singleton_iff.mp hp
      subst p
      change eval₂Hom (Int.castRingHom R) q.val equation = 0
      simpa [equation] using (null_quadric_iff _).mp q.property.2)

@[simp] theorem evaluate_coordinate {j : Coordinate} (q : Chart j R) (i : Coordinate) :
    evaluate q (coordinate j i) = q.val i := by
  simp [evaluate, coordinate]

@[ext] theorem hom_ext {j : Coordinate} {f g : Carrier j →+* R}
    (h : ∀ i, f (coordinate j i) = g (coordinate j i)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro n
    simp
  · exact h

/-- The presentation represents normalized chart points over every commutative ring. -/
def homEquiv (j : Coordinate) : (Carrier j →+* R) ≃ Chart j R where
  toFun f := (point j).map (Hom.ofRingHom f)
  invFun := evaluate
  left_inv f := by apply hom_ext; intro i; exact evaluate_coordinate _ _
  right_inv q := by apply Subtype.ext; funext i; exact evaluate_coordinate q i

@[simp] theorem homEquiv_apply (j : Coordinate) (f : Carrier j →+* R) (i : Coordinate) :
    (homEquiv j f).val i = f (coordinate j i) := rfl


variable {S : Type*} [CommRing S]

/-- Evaluation is natural in the target ring, including maps that kill coordinates. -/
theorem homEquiv_natural (j : Coordinate) (f : Carrier j →+* R) (g : R →+* S) :
    homEquiv j (g.comp f) = (homEquiv j f).map (Hom.ofRingHom g) := rfl

/-- The universal ring of the coordinate band has the same independently defined points. -/
def universalHomEquiv (j : Coordinate) :
    (UniversalRing.Extension (Algebra j) →+* R) ≃ Chart j R :=
  UniversalRing.homEquiv.trans (PluckerCharts.homEquiv j)

@[simp] theorem universalHomEquiv_apply (j : Coordinate)
    (f : UniversalRing.Extension (Algebra j) →+* R) (i : Coordinate) :
    (universalHomEquiv j f).val i = f (UniversalRing.unit (Algebra j)
      (PluckerCharts.coordinate j i)) := rfl

/-- The comparison sends each band coordinate to its polynomial class. -/
def fromUniversal (j : Coordinate) : UniversalRing.Extension (Algebra j) →+* Carrier j :=
  (universalHomEquiv j).symm (point j)

/-- The reverse comparison is obtained by evaluating the polynomial presentation. -/
def toUniversal (j : Coordinate) : Carrier j →+* UniversalRing.Extension (Algebra j) :=
  evaluate (R := UniversalRing.Extension (Algebra j))
    (universalHomEquiv (R := UniversalRing.Extension (Algebra j)) j (RingHom.id _))

@[simp] theorem fromUniversal_coordinate (j i : Coordinate) :
    fromUniversal j (UniversalRing.unit (Algebra j) (PluckerCharts.coordinate j i)) =
      coordinate j i := by
  exact congrArg (fun q : Chart j (Carrier j) => q.val i)
    ((universalHomEquiv j).apply_symm_apply (point j))

@[simp] theorem toUniversal_coordinate (j i : Coordinate) :
    toUniversal j (coordinate j i) =
      UniversalRing.unit (Algebra j) (PluckerCharts.coordinate j i) :=
  evaluate_coordinate _ _

/-- The independent integral presentation agrees with extension of the coordinate band. -/
def universalRingEquiv (j : Coordinate) :
    UniversalRing.Extension (Algebra j) ≃+* Carrier j :=
  RingEquiv.ofRingHom (fromUniversal j) (toUniversal j)
    (by
      apply hom_ext
      intro i
      simp)
    (by
      apply (universalHomEquiv (R := UniversalRing.Extension (Algebra j)) j).injective
      apply Subtype.ext
      funext i
      simp)


/-- Four free coordinates on chart 12, with coordinate 34 eliminated. -/
def fourCoordinates : Coordinate → MvPolynomial (Fin 4) ℤ
  | .p12 => 1
  | .p13 => X 0
  | .p14 => X 1
  | .p23 => X 2
  | .p24 => X 3
  | .p34 => X 0 * X 3 - X 1 * X 2

/-- The free tuple satisfies the normalized quadric. -/
def fourPoint : Chart .p12 (MvPolynomial (Fin 4) ℤ) :=
  ⟨fourCoordinates, rfl, (null_quadric_iff _).mpr (by
    simp only [fourCoordinates, one_mul]
    ring)⟩

/-- Elimination of the sixth coordinate. -/
def toFour : Carrier .p12 →+* MvPolynomial (Fin 4) ℤ := evaluate fourPoint

/-- The four remaining coordinate classes generate chart 12 freely. -/
def fromFour : MvPolynomial (Fin 4) ℤ →+* Carrier .p12 :=
  eval₂Hom (Int.castRingHom _) ![coordinate .p12 .p13, coordinate .p12 .p14,
    coordinate .p12 .p23, coordinate .p12 .p24]

@[simp] theorem toFour_coordinate (i : Coordinate) :
    toFour (coordinate .p12 i) = fourCoordinates i := evaluate_coordinate _ _

@[simp] theorem fromFour_X (i : Fin 4) :
    fromFour (X i) = ![coordinate .p12 .p13, coordinate .p12 .p14,
      coordinate .p12 .p23, coordinate .p12 .p24] i := by
  simp [fromFour]

theorem coordinate_p34 : coordinate .p12 .p34 =
    coordinate .p12 .p13 * coordinate .p12 .p24 -
      coordinate .p12 .p14 * coordinate .p12 .p23 := by
  have h := coordinate_equation .p12
  simp only [coordinate_self, one_mul] at h
  linear_combination h

/-- Chart 12 is the actual integral polynomial ring in four variables. -/
def fourRingEquiv : Carrier .p12 ≃+* MvPolynomial (Fin 4) ℤ :=
  RingEquiv.ofRingHom toFour fromFour
    (by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        fin_cases i <;> simp [fourCoordinates])
    (by
      apply hom_ext
      intro i
      cases i <;> simp [fourCoordinates, coordinate_p34])

@[simp] theorem fourRingEquiv_coordinate (i : Coordinate) :
    fourRingEquiv (coordinate .p12 i) = fourCoordinates i := toFour_coordinate i

end Applications.Matroid.PluckerCharts.IntegralChart
