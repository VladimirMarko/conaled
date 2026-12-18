import Applications.Geometry.PluckerAway
import Applications.Geometry.PluckerBandGeometry

/-! Compare the ordinary principal localizations with the extension of the
band overlaps. The direction of every transition is contravariant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HomogeneousLocalization
namespace Applications.Matroid.PluckerCharts.Ordinary
open Coefficients

variable (j k l : Coordinate)

abbrev Extended (j k : Coordinate) := UniversalRing.Extension (OverlapAlgebra j k)
abbrev rotate := UniversalRing.map (tripleTransition j k l)
abbrev changePivot := UniversalRing.map (transition j k)

lemma self : changePivot j j = RingHom.id _ := by
  rw [changePivot, transition_self, UniversalRing.map_id]

lemma back : (changePivot j k).comp (changePivot k j) = RingHom.id _ := by
  rw [changePivot, changePivot, ← UniversalRing.map_comp, transition_inverse, UniversalRing.map_id]

lemma triple :
    ((rotate j k l).comp (rotate k l j)).comp (rotate l j k) = RingHom.id _ := by
  unfold rotate
  rw [← UniversalRing.map_comp, ← UniversalRing.map_comp, tripleTransition_cocycle,
    UniversalRing.map_id]

lemma restriction : (rotate j k l).comp (UniversalRing.map (otherPairToTriple k l j)) =
    (UniversalRing.map (pairToTriple j k l)).comp (changePivot j k) := by
  rw [rotate, changePivot, ← UniversalRing.map_comp, ← UniversalRing.map_comp, transition_restriction]

def baseEquiv := (IntegralChart.universalRingEquiv j).trans (chartEquiv j)

lemma base_coord (i : Coordinate) :
    baseEquiv j (UniversalRing.unit _ (coordinate j i)) = ratio j i := by
  change chartMap j (IntegralChart.fromUniversal j (UniversalRing.unit _ (coordinate j i))) = _
  rw [IntegralChart.fromUniversal_coordinate, chartMap_coord]

abbrev den := Submonoid.powers (coordinate j k)

lemma denominators :
    (BandLocalization.ringDenominators (den j k)).map (baseEquiv j).toMonoidHom =
      Submonoid.powers (ratio j k) := by
  unfold BandLocalization.ringDenominators den
  rw [Submonoid.map_powers, Submonoid.map_powers]
  exact congrArg Submonoid.powers (base_coord j k)

variable {x : ConeRing} (e : x = variableClass j * variableClass k)

private def extendEquiv {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    (M : Submonoid R) (T : Submonoid P) (b : R ≃+* P) (u : M.map b.toMonoidHom = T)
    (f : P →+* Q) (hf : letI := f.toAlgebra; IsLocalization T Q) :
    {E : Localization M ≃+* Q // ∀ a, E (algebraMap R (Localization M) a) = f (b a)} := by
  letI := f.toAlgebra
  exact ⟨IsLocalization.ringEquivOfRingEquiv (M := M) (T := T) _ _ b u,
    fun a => IsLocalization.ringEquivOfRingEquiv_eq u a⟩

def overlapSection (i : Coordinate) : Extended j k :=
  UniversalRing.unit _ (overlapCoordinate j k i)

/-- Extend the chart comparison at the powers of the new pivot. -/
def overlapComparison (e : x = variableClass j * variableClass k) :
    {E : Extended j k ≃+* Away grading x //
      ∀ i, E (overlapSection j k i) = awayMap grading (degree k) e (ratio j i)} := by
  let E := extendEquiv (R := UniversalRing.Extension (Algebra j)) (P := PatchRing j)
    (BandLocalization.ringDenominators (den j k)) (Submonoid.powers (ratio j k))
    (baseEquiv j) (denominators j k) (awayMap grading (degree k) e)
    (Away.isLocalization_mul (degree j) (degree k) e one_ne_zero)
  refine ⟨(BandLocalization.ringEquiv (den j k)).trans E.val, fun i => ?_⟩
  have h := BandLocalization.extensionToLocalization_unit_of (den j k) (coordinate j i)
  exact (congrArg E.val h).trans ((E.property (UniversalRing.unit _ (coordinate j i))).trans
    (congrArg (awayMap grading (degree k) e) (base_coord j i)))

def overlapEquiv (e : x = variableClass j * variableClass k) := (overlapComparison j k e).val

lemma overlap_coord (i : Coordinate) :
    overlapEquiv j k e (overlapSection j k i) = awayMap grading (degree k) e (ratio j i) :=
  (overlapComparison j k e).property i

lemma pivotUnit : IsUnit (overlapSection j k k) :=
  (overlapHomEquiv j k (Hom.id _)).property.map
    (UniversalRing.unit (OverlapAlgebra j k)).toMonoidWithZeroHom

lemma pivot_mul (i : Coordinate) :
    changePivot j k (overlapSection k j i) * overlapSection j k k = overlapSection j k i := by
  unfold changePivot overlapSection
  rw [UniversalRing.map_unit, ← map_mul, transition_coordinate, mul_assoc]
  let u := (overlapHomEquiv j k (Hom.id _)).property.unit
  change UniversalRing.unit _ (_ * (↑u⁻¹ * (u : OverlapAlgebra j k))) = _
  rw [Units.inv_mul, mul_one]

/-- Both restrictions to D₊(xⱼxₖ) satisfy the same ratio law. -/
lemma ratio_change (i : Coordinate) :
    awayMap grading (degree j) (mul_comm (variableClass j) (variableClass k)) (ratio k i) *
      awayMap grading (degree k) (rfl : variableClass j * variableClass k = _) (ratio j k) =
    awayMap grading (degree k) (rfl : variableClass j * variableClass k = _) (ratio j i) := by
  unfold ratio Away.isLocalizationElem
  rw [awayMap_mk, awayMap_mk, awayMap_mk]
  apply val_injective (𝒜 := grading) (Submonoid.powers (variableClass j * variableClass k))
  rw [val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul]
  simp only [pow_one]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_iff_exists.mpr
  exact ⟨1, by simp; ring⟩

theorem compare_pivot (i : Coordinate) :
    overlapEquiv j k rfl (changePivot j k (overlapSection k j i)) =
      overlapEquiv k j (mul_comm (variableClass j) (variableClass k)) (overlapSection k j i) := by
  apply ((pivotUnit j k).map (overlapEquiv j k rfl)).mul_right_cancel
  rw [← map_mul, pivot_mul, overlap_coord, overlap_coord, overlap_coord, ratio_change]

/-- Equality on normalized coordinates determines the entire localized ring map. -/
theorem transition_comparison :
    (overlapEquiv j k rfl).toRingHom.comp (changePivot j k) =
      (overlapEquiv k j (mul_comm (variableClass j) (variableClass k))).toRingHom := by
  apply (UniversalRing.homEquiv (B := OverlapAlgebra k j)).injective
  apply (overlapHomEquiv k j).injective
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact compare_pivot j k i

theorem geometric_comparison (a : OverlapAlgebra k j) :
    overlapEquiv j k rfl (UniversalRing.unit _ (BandScheme.globalHom (transitionMap j k) a)) =
      overlapEquiv k j (mul_comm (variableClass j) (variableClass k)) (UniversalRing.unit _ a) := by
  rw [← ring_transition_comparison]
  exact DFunLike.congr_fun (transition_comparison j k) (UniversalRing.unit _ a)

def restrictChart : IntegralChart.Carrier j →+* Extended j k :=
  (UniversalRing.map (BandLocalization.unit (den j k))).comp (IntegralChart.toUniversal j)

lemma restrict_coord (i : Coordinate) :
    restrictChart j k (IntegralChart.coordinate j i) = overlapSection j k i := by
  rw [restrictChart, RingHom.comp_apply, IntegralChart.toUniversal_coordinate, UniversalRing.map_unit]
  rfl

end Applications.Matroid.PluckerCharts.Ordinary
