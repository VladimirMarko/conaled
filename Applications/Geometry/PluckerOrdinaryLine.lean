import Applications.Geometry.PluckerSections
import Applications.Geometry.RingLine

/-! The six sections of the Plücker line on the ordinary quadric. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace Applications.Matroid.PluckerCharts.Ordinary

abbrev scalars := RingLine.scalars quadricScheme.sheaf

/-- Ratios change frames on all subopens, including triple overlaps. -/
def cocycle : BandLine.Cocycle scalars patch where
  transition j k _V h g :=
    ⟨coeff h k, coeff g j, (coeff_mul h g j).trans (coeff_self h),
      (coeff_mul g h k).trans (coeff_self g)⟩
  transition_restrict _j k {_V _W} a h _ := Units.ext (coeff_restrict a h k)
  identity _j _V h := Units.ext (coeff_self h)
  cocycle _j _k l _V h g _ := Units.ext (coeff_mul h g l)

theorem covered (x : quadricScheme) : ∃ j, x ∈ patch j :=
  TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, patch i by rw [covers]; exact trivial)

def line := cocycle.line covered

abbrev Sections (V : quadricScheme.Opens) := RingLine.Sections cocycle V

def universalSection (i : Coordinate) : Sections ⊤ :=
  show cocycle.Carrier ⊤ from
  ⟨fun j => coeff (show ⊤ ⊓ patch j ≤ patch j from inf_le_right) i, by
    intro j k V h hj hk
    exact (coeff_restrict (le_inf h hj) inf_le_right i).trans
      ((coeff_mul hj hk i).symm.trans
        (congrArg (coeff hj k * ·) (coeff_restrict (le_inf h hk) inf_le_right i).symm))⟩

variable {V : quadricScheme.Opens} {j : Coordinate}

def inChart (h : V ≤ patch j) (i : Coordinate) : Γ(quadricScheme, V) :=
  (RingLine.frame cocycle j V h).symm
    (RingLine.restriction cocycle le_top (universalSection i))

theorem section_coeff (h : V ≤ patch j) (i : Coordinate) : inChart h i = coeff h i := by
  change BandLine.Cocycle.res (O := scalars) (le_inf le_rfl h)
    (BandLine.Cocycle.res (O := scalars) (inf_le_inf le_top le_rfl)
      (coeff (show ⊤ ⊓ patch j ≤ patch j from inf_le_right) i)) = _
  rw [BandLine.Cocycle.res_res]
  exact coeff_restrict (le_inf le_top h) inf_le_right i

theorem frame_one (h : V ≤ patch j) : inChart h j = 1 :=
  (section_coeff h j).trans (coeff_self h)

theorem generates : line.Generates universalSection := by
  intro x
  obtain ⟨i, hi⟩ := covered x
  refine ⟨i, patch i, le_top, hi, cocycle.frame i, ?_⟩
  apply ((cocycle.frame i).equiv (patch i) le_rfl).symm.injective
  erw [Equiv.symm_apply_apply]
  exact (frame_one (j := i) le_rfl).symm

/-- The equation in the tensor square, tested in every one of the covering frames. -/
theorem signed_relation (h : V ≤ patch j) :
    inChart h .p12 * inChart h .p34 - inChart h .p13 * inChart h .p24 +
      inChart h .p14 * inChart h .p23 = 0 := by
  simp only [section_coeff, coeff, ← map_mul, ← map_sub, ← map_add,
    IntegralChart.coordinate_equation, map_zero]

variable {R S : Type} [CommRing R] [CommRing S]

theorem affine_point (f : IntegralChart.Carrier j →+* R) (i : Coordinate) :
    pointMap f (inChart (j := j) le_rfl i) = (IntegralChart.homEquiv j f).val i := by
  rw [section_coeff, point_coeff]

theorem change_scalars (f : IntegralChart.Carrier j →+* R) (g : R →+* S) (i : Coordinate) :
    pointMap (g.comp f) (inChart (j := j) le_rfl i) =
      g (pointMap f (inChart (j := j) le_rfl i)) := by
  rw [section_coeff, scalar_change]

theorem normalized_point (q : Chart j R) (i : Coordinate) :
    pointMap (IntegralChart.evaluate q) (inChart (j := j) le_rfl i) = q.val i := by
  rw [affine_point, IntegralChart.homEquiv_apply, IntegralChart.evaluate_coordinate]

/-- Evaluation in the original band coordinates, via their universal ring. -/
theorem band_point
    (f : Coefficients.UniversalRing.Extension (Algebra j) →+* R) (i : Coordinate) :
    pointMap (f.comp (IntegralChart.toUniversal j)) (inChart (j := j) le_rfl i) =
      (IntegralChart.universalHomEquiv j f).val i := by
  rw [affine_point, IntegralChart.homEquiv_apply, RingHom.comp_apply,
    IntegralChart.toUniversal_coordinate]
  rfl

end Applications.Matroid.PluckerCharts.Ordinary
