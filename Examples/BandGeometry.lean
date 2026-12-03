import Applications.Geometry.PluckerBandGeometry
import Examples.MatroidCharts
import Applications.Matroid.Krasner
import Applications.Matroid.FusionClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Band sheaf and recovery controls

The cases distinguish null preservation from bijectivity and unit reflection,
and exercise empty opens, nilpotent localization, and exact nonfusion nullity.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Applications.Matroid.Coefficients
open PointedMonoidSheaf PointedMonoidSpectrum
open CategoryTheory TopologicalSpace
namespace Examples.BandGeometry

/-- The support map is bijective only for this two-element field. -/
def support : Hom (ZMod 2) Krasner := Krasner.support (ZMod 2)

theorem support_bijective : Function.Bijective support := by
  constructor
  · intro x y h
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hy : y = 0 ∨ y = 1 := by
      fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact False.elim (zero_ne_one (by simpa only [Hom.map_zero, Hom.map_one] using h))
    · exact False.elim (one_ne_zero (by simpa only [Hom.map_zero, Hom.map_one] using h))
    · rfl
  · intro y
    rcases Krasner.eq_zero_or_one y with rfl | rfl
    · exact ⟨0,Hom.map_zero support⟩
    · exact ⟨1,Hom.map_one support⟩

theorem support_reflects_units (x : ZMod 2) : IsUnit (support x) → IsUnit x := by
  intro h
  apply isUnit_iff_ne_zero.mpr
  intro hx
  subst x
  exact not_isUnit_zero (by simpa only [Hom.map_zero] using h)

/-- A null triple separates the source and target despite bijectivity/locality. -/
theorem krasner_has_no_band_hom : ¬ Nonempty (Hom Krasner (ZMod 2)) := by
  rintro ⟨g⟩
  have h : IsNull ((1 : Krasner) ::ₘ 1 ::ₘ 1 ::ₘ 0) := by
    simp [Krasner.null_iff,nonzeroCount_cons]
  have hn := g.map_null h
  change IsNull (g 1 ::ₘ g 1 ::ₘ g 1 ::ₘ 0) at hn
  simp only [Hom.map_one] at hn
  change (1 : ZMod 2) + (1 + (1 + 0)) = 0 at hn
  exact (by decide : ¬ ((1 : ZMod 2) + (1 + (1 + 0)) = 0)) hn

/-- Squaring is a multiplicative local map but cannot preserve ring nullity. -/
def square : ℚ →*₀ ℚ where
  toFun x := x * x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp only [mul_left_comm, mul_comm]

theorem square_reflects_units (x : ℚ) : IsUnit (square x) → IsUnit x := by
  intro h
  apply isUnit_iff_ne_zero.mpr
  intro hx
  subst x
  exact h.ne_zero (map_zero square)

theorem square_not_null_preserving :
    ¬ ∀ s : Multiset ℚ, IsNull s → IsNull (s.map square) := by
  intro h
  have hn := h (1 ::ₘ -1 ::ₘ 0) (by simp [IsNull])
  norm_num [square,IsNull] at hn

/-- Recovery proves all finite section sums null when zero is inverted. -/
theorem zero_open_null (s : Multiset (Sections ℤ (principalOpen ℤ 0))) : IsNull s := by
  let : Subsingleton (BandLocalization.Carrier (Submonoid.powers (0 : ℤ))) :=
    (BandLocalization.subsingleton_iff _).mpr (Submonoid.mem_powers _)
  exact (BandCat.null_iff_iso (BandScheme.principalIso ℤ 0) s).mpr
    (BandScheme.null_of_subsingleton _)

/-- Nilpotent denominators use the same null-reflecting recovery, without cancellation. -/
theorem nilpotent_open_null (s : Multiset (Sections (ZMod 4) (principalOpen (ZMod 4) 2))) :
    IsNull s := by
  let : Subsingleton (BandLocalization.Carrier (Submonoid.powers (2 : ZMod 4))) :=
    (BandLocalization.subsingleton_iff _).mpr ⟨2,by decide⟩
  exact (BandCat.null_iff_iso (BandScheme.principalIso (ZMod 4) 2) s).mpr
    (BandScheme.null_of_subsingleton _)

/-- The actual principal open is empty in the nilpotent case. -/
theorem nilpotent_open_empty : principalOpen (ZMod 4) 2 = ⊥ := by
  ext p
  constructor
  · intro hp
    have h2 : (2 : ZMod 4) ∉ p := hp
    have hz : (2 : ZMod 4) * 2 ∈ p := by
      rw [show (2 : ZMod 4) * 2 = 0 by decide]
      exact p.zero_mem'
    exact ((mul_mem_iff p 2 2).mp hz).elim h2 h2
  · exact False.elim

/-- Distinct coefficients become equal after the necessary extra multiplier. -/
theorem noncancellative_sections :
    (1 : ZMod 6) ≠ 4 ∧
      sectionOf (ZMod 6) (principalOpen (ZMod 6) 2) 1 =
        sectionOf (ZMod 6) (principalOpen (ZMod 6) 2) 4 := by
  refine ⟨by decide,?_⟩
  apply (principalEquiv (ZMod 6) 2).injective
  rw [principalEquiv_sectionOf,principalEquiv_sectionOf]
  exact (Localization.monoidOf (Submonoid.powers (2 : ZMod 6))).eq_iff_exists.mpr
    ⟨⟨2,Submonoid.mem_powers _⟩,by decide⟩

open FusionCounterexample in
/-- Global recovery retains the exact ordinary null ideal, not its fusion closure. -/
theorem global_nonfusion :
    IsNull ((positive ::ₘ positive ::ₘ negative ::ₘ 0).map (BandScheme.globalIso Carrier).inv) ∧
    ¬ IsNull ((positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map
      (BandScheme.globalIso Carrier).inv) := by
  constructor
  · exact (BandScheme.globalIso Carrier).inv.map_null mixed_positive_null
  · intro h
    exact four_not_null ((BandCat.null_iff_iso (BandScheme.globalIso Carrier).symm _).mpr h)

/-- The trivial coefficient band still has null-reflecting global recovery. -/
example (s : Multiset (Sections (ZMod 1) ⊤)) : IsNull s :=
  (BandCat.null_iff_iso (BandScheme.globalIso (ZMod 1)) s).mpr
    (BandScheme.null_of_subsingleton _)

section ClosedStalk
universe u
variable (C : Type u) [CommMonoidWithZero C] [NullRelation C] [Band C] [Nontrivial C]

/-- Constants followed by native germs at the nonunit closed point. -/
def toClosedStalk : Hom C (BandSpace.Stalk (BandSpace.affineEnrichment C) (closedPoint (A := C))) :=
  (BandSpace.germHom (BandSpace.affineEnrichment C) ⊤ (closedPoint (A := C)) (by trivial)).comp
    (BandSheaf.constant ⊤)

/-- The stalk recovery and localization universal property recover the coefficients. -/
def fromClosedStalk : Hom
    (BandSpace.Stalk (BandSpace.affineEnrichment C) (closedPoint (A := C))) C :=
  (BandLocalization.lift (closedPoint (A := C)).complement (Hom.id C)
    (fun d => not_not.mp d.property)).comp (BandScheme.stalkIso C (closedPoint (A := C))).hom

@[simp] theorem from_to_closedStalk (a : C) : fromClosedStalk C (toClosedStalk C a) = a := by
  change BandLocalization.lift (closedPoint (A := C)).complement (Hom.id C) _
    (PointedMonoidSheaf.stalkEquiv C _ (germ C ⊤ _ (by trivial) (sectionOf C ⊤ a))) = a
  rw [stalkEquiv_germ]
  exact BandLocalization.lift_of _ _ _ a
end ClosedStalk

open FusionCounterexample in
/-- Native stalk recovery also retains the missing fusion sum. -/
theorem closed_stalk_nonfusion :
    letI : Nontrivial Carrier := coefficient_injective.nontrivial
    IsNull ((positive ::ₘ positive ::ₘ negative ::ₘ 0).map (toClosedStalk Carrier)) ∧
    ¬ IsNull ((positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map (toClosedStalk Carrier)) := by
  let : Nontrivial Carrier := coefficient_injective.nontrivial
  constructor
  · exact (toClosedStalk Carrier).map_null mixed_positive_null
  · intro h
    have hn := (fromClosedStalk Carrier).map_null h
    change IsNull (((positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map
      (toClosedStalk Carrier)).map (fromClosedStalk Carrier)) at hn
    exact four_not_null (by simpa only [Multiset.map_cons, Multiset.map_zero, from_to_closedStalk] using hn)

/-- The local monoid affine squaring map has no null-preserving geometric lift. -/
theorem square_has_no_band_space_map :
    ¬ ∃ f : BandScheme.affine ℚ ⟶ BandScheme.affine ℚ,
      f.hom = PointedMonoidSheaf.affineMap square := by
  rintro ⟨f, hf⟩
  have he : (BandScheme.globalHom f).toMonoidWithZeroHom = square := by
    rw [BandScheme.globalHom_toMonoid, hf, PointedMonoidSheaf.globalMap_affineMap]
  apply square_not_null_preserving
  intro s hs
  have hn := (BandScheme.globalHom f).map_null hs
  change IsNull (s.map (BandScheme.globalHom f).toMonoidWithZeroHom) at hn
  rw [he] at hn
  exact hn

open Applications.Matroid.PluckerCharts MatroidCharts

/-- The accepted integral family passes through intrinsic affine recovery. -/
theorem integral_geometry_recovery (n : ℤ) (i : Coordinate) :
    BandScheme.globalHom (BandScheme.specMap (integralMap n)) (coordinate .p12 i) =
      integralTuple n i := by simp

/-- Killing the coordinate after reduction mod two remains a valid geometric map. -/
theorem modTwo_geometry_kills :
    BandScheme.globalHom (BandScheme.specMap modTwo ≫ BandScheme.specMap (integralMap 2))
      (coordinate .p12 .p13) = 0 := by
  rw [BandScheme.globalHom_comp, BandScheme.globalHom_specMap, BandScheme.globalHom_specMap]
  exact modTwo_changes_support.2.1

/-- The nonunit integral coordinate prevents precisely the corresponding overlap lift. -/
theorem integral_two_no_overlap :
    ¬ ∃ g : BandScheme.affine ℤ ⟶ overlapSpace .p12 .p13,
      g ≫ overlapι .p12 .p13 = BandScheme.specMap (integralMap 2) := by
  rw [factors_overlap_iff]
  change ¬ IsUnit (BandScheme.globalHom (BandScheme.specMap _) (coordinate .p12 .p13))
  rw [BandScheme.globalHom_specMap]
  exact integral_two_nonunit.2

/-- After the denominator is killed, it still cannot be inverted in a nontrivial target. -/
theorem modTwo_no_overlap :
    ¬ ∃ g : BandScheme.affine (ZMod 2) ⟶ overlapSpace .p12 .p13,
      g ≫ overlapι .p12 .p13 = BandScheme.specMap (modTwo.comp (integralMap 2)) := by
  rw [factors_overlap_iff]
  change ¬ IsUnit (BandScheme.globalHom (BandScheme.specMap _) (coordinate .p12 .p13))
  rw [BandScheme.globalHom_specMap, modTwo_changes_support.2.1]
  exact not_isUnit_zero

/-- Loop coordinates are retained by geometric recovery. -/
theorem loop_geometry_recovery :
    geometricPointEquiv .p12 ℤ (BandScheme.specMap (integralMap 0)) = integralPoint 0 := by
  change homEquiv .p12 (BandScheme.globalHom (BandScheme.specMap _)) = _
  rw [BandScheme.globalHom_specMap]
  exact (homEquiv .p12).apply_symm_apply _

/-- Every rational parameter value is recovered, including degenerate minors. -/
theorem rational_geometry_recovery (a : ℚ) :
    geometricPointEquiv .p12 ℚ (BandScheme.specMap ((homEquiv .p12).symm (rationalPoint a))) =
      rationalPoint a := by
  change homEquiv .p12 (BandScheme.globalHom (BandScheme.specMap _)) = _
  rw [BandScheme.globalHom_specMap]
  exact (homEquiv .p12).apply_symm_apply _

/-- The trivial coefficient band is retained, including the overlap factorization. -/
theorem trivial_geometry_overlap :
    ∃ g : BandScheme.affine (ZMod 1) ⟶ overlapSpace .p12 .p13,
      g ≫ overlapι .p12 .p13 = BandScheme.specMap ((homEquiv .p12).symm trivialPoint) := by
  rw [factors_overlap_iff]
  exact isUnit_of_subsingleton _

/-- Two and three miss the closed nonunit point of the band m-spectrum. -/
theorem integer_m_spectrum_not_covered :
    (closedPoint (A := ℤ)) ∉ basicOpen (2 : ℤ) ∪ basicOpen (3 : ℤ) := by
  change ¬ (¬ ¬ IsUnit (2 : ℤ) ∨ ¬ ¬ IsUnit (3 : ℤ))
  norm_num [Int.isUnit_iff]

/-- On ordinary ring Spec the same principal opens do cover, by the additive equation. -/
theorem integer_ring_spectrum_covered (p : PrimeSpectrum ℤ) :
    p ∈ PrimeSpectrum.basicOpen (2 : ℤ) ∨ p ∈ PrimeSpectrum.basicOpen (3 : ℤ) := by
  simp only [PrimeSpectrum.mem_basicOpen]
  by_contra h
  have h₂ : (2 : ℤ) ∈ p.asIdeal := not_not.mp (fun hn => h (Or.inl hn))
  have h₃ : (3 : ℤ) ∈ p.asIdeal := not_not.mp (fun hn => h (Or.inr hn))
  have h₁ : (1 : ℤ) ∈ p.asIdeal := by
    convert p.asIdeal.sub_mem h₃ h₂ using 1
    norm_num
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h₁ isUnit_one)

/-- A concrete larger-universe coefficient band exercises the common-universe comparison. -/
abbrev HigherIntegers := BandUniverse.Lift.{0,1} ℤ

theorem higher_universe_integral_recovery :
    BandUniverse.down (BandScheme.globalHom
      ((liftedGeometricPointEquiv .p12 HigherIntegers).symm
        ((integralPoint 2).map BandUniverse.up))
      (BandUniverse.up (coordinate .p12 .p13))) = (BandUniverse.up (2 : ℤ) : HigherIntegers) :=
  lifted_coordinate_recovery .p12 ((integralPoint 2).map BandUniverse.up) .p13

end Examples.BandGeometry
