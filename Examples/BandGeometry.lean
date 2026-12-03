import Applications.Geometry.BandScheme
import Applications.Matroid.Krasner
import Applications.Matroid.FusionClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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

end Examples.BandGeometry
