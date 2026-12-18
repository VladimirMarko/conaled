import Applications.Geometry.Nisnevich.OpenEntailment
import Applications.Geometry.PluckerOrdinaryLine
import Examples.PluckerOrdinary
import SquareKit.SheafifiedRepresentable
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Classify simultaneous and single Plücker frames on smooth tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Motivic.SmoothSite.Nisnevich
open OpenEntailment SquareKit.Internal Applications.Matroid.PluckerCharts Ordinary
namespace Examples.PluckerEntailment

local instance : CompactSpace quadricScheme := by
  let : Finite cover.I₀ := inferInstanceAs (Finite Coordinate)
  let : ∀ i, CompactSpace (cover.X i) := fun i => Scheme.compactSpace_of_isAffine (affine i)
  exact cover.compactSpace

variable (j k : Coordinate)

local instance : CompactSpace (shared j k) := Scheme.compactSpace_of_isAffine _

local instance : IsOpenImmersion (first j k) := by
  rw [← (overlap_pullback j k).isoPullback_hom_fst]
  infer_instance

abbrev both := patch j ⊓ patch k
lemma implies : both j k ≤ patch j := inf_le_left

def comparison :
    (original (implies j k)).precomp (change (inclusion j)) ≅
      changed (inclusion j) (implies j k) :=
  overBase (inclusion j) (implies j k)

theorem single : inclusion j ⁻¹ᵁ patch j = ⊤ := by
  rw [← image, Scheme.Hom.preimage_opensRange]

theorem pair : inclusion j ⁻¹ᵁ both j k = PrimeSpectrum.basicOpen (IntegralChart.coordinate j k) := by
  change (inclusion j ⁻¹ᵁ patch j) ⊓ (inclusion j ⁻¹ᵁ patch k) = _
  rw [single, top_inf_eq, principal]

theorem on_overlap : (first j k ≫ inclusion j) ⁻¹ᵁ both j k = ⊤ := by
  change ((first j k ≫ inclusion j) ⁻¹ᵁ patch j) ⊓
    ((first j k ≫ inclusion j) ⁻¹ᵁ patch k) = _
  rw [Scheme.Hom.comp_preimage, single, (overlap_pullback j k).w,
    Scheme.Hom.comp_preimage, single]
  simp

example := OpenEntailment.identity (implies j k)
example := successive (inclusion j) (first j k) (implies j k)
example := twiceOverBase (inclusion j) (first j k) (implies j k)
example := overBase (𝟙 quadricScheme) (implies j k)

/-- On a smooth test in chart j, the pulled premise is the frame locus of section k. -/
theorem frame_locus (U : Motivic.SmoothSite (affine j)) :
    U.hom ⁻¹ᵁ (inclusion j ⁻¹ᵁ both j k) =
      U.left.basicOpen (testMap U.hom (inChart (j := j) le_rfl k)) := by
  rw [pair, section_coeff, test_coeff,
    ← AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (IntegralChart.Carrier j))]
  exact Scheme.preimage_basicOpen_top U.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (IntegralChart.Carrier j))).inv (IntegralChart.coordinate j k))

open Opposite SquareKit.SheafPredicate

theorem transported_premise (U : Motivic.SmoothSite (affine j))
    (x : (⊤_ (Sh quadricScheme)).obj.obj (op ((postcompose (inclusion j)).obj U))) :
    (transport (change (inclusion j)).inverseImage _
      (overOpen_closed (⊤_ (Sh quadricScheme)) (both j k))).obj (op U) x ↔
      ∀ t : U.left, IsUnit (U.left.presheaf.germ ⊤ t trivial
        (testMap U.hom (inChart (j := j) le_rfl k))) := by
  rw [transport_overOpen]
  change (∀ t : U.left, t ∈ U.hom ⁻¹ᵁ (inclusion j ⁻¹ᵁ both j k)) ↔ _
  rw [frame_locus]
  exact forall_congr' fun t => Scheme.mem_basicOpen_top _ _ _

open SquareKit.SheafifiedRepresentable Limits

/-- The full 12-chart is a smooth test. The first split point lies outside its 13-open. -/
theorem proper_pair : inclusion .p12 ⁻¹ᵁ both .p12 .p13 ≠ ⊤ := by
  rw [pair]
  let f := IntegralChart.evaluate PluckerOrdinary.left
  intro h
  have e := SpecMap_preimage_basicOpen (CommRingCat.ofHom f) (IntegralChart.coordinate .p12 .p13)
  rw [h] at e
  change (⊤ : TopologicalSpace.Opens (PrimeSpectrum (ZMod 4))) =
    PrimeSpectrum.basicOpen (f (IntegralChart.coordinate .p12 .p13)) at e
  rw [IntegralChart.evaluate_coordinate] at e
  change _ = PrimeSpectrum.basicOpen (0 : ZMod 4) at e
  rw [PrimeSpectrum.basicOpen_zero] at e
  let : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (ZMod 4)
  let x : PrimeSpectrum (ZMod 4) := ⟨I, hI.isPrime⟩
  have hx : x ∈ (⊤ : TopologicalSpace.Opens (PrimeSpectrum (ZMod 4))) := trivial
  rw [e] at hx
  exact hx

abbrev test := Motivic.SmoothSite.mk (𝟙 (affine .p12))

/-- A section of Q on the chart cannot be sent to a section of P. -/
theorem irreversible :
    IsEmpty (proposition (inclusion .p12 ⁻¹ᵁ patch .p12) ⟶
      proposition (inclusion .p12 ⁻¹ᵁ both .p12 .p13)) := by
  constructor
  intro f
  let J := topology (affine .p12)
  let x := sections J test (⊤_ (Sh (affine .p12))) (terminal.from _)
  have hx : (overOpen _ (inclusion .p12 ⁻¹ᵁ patch .p12)).obj (op test) x := by
    rw [single]
    exact fun _ => trivial
  let y := f.hom.left.hom.app (op test) ⟨x, hx⟩
  exact proper_pair (top_unique (fun t _ => y.property t))

end Examples.PluckerEntailment
