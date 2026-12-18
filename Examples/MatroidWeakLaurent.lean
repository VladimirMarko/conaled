import Applications.Geometry.FoundationPullback
import Examples.MatroidSixSupport

/-! # The same unit parameters with different foundation points -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWeakLaurent
open Applications.Matroid Coefficients ExchangeNormalization PluckerBand.Realization
open CategoryTheory

section Four
open MatroidUniversalIdyll MatroidRescaling
variable {i : Fin M.eRank.toNat → Fin 4} (hi : i ∈ bases M) (c : Choice M M.eRank.toNat)

local notation "h" => StrongCoefficientMatroid.native_ground (four 2)

theorem four_inverse :
    ∃ a : Hom (StrongFoundation.Carrier h hi c) (WeakFoundation.Carrier h hi c),
      a.comp (WeakFoundation.comparisonBase h hi c) = Hom.id _ ∧
      (WeakFoundation.comparisonBase h hi c).comp a = Hom.id _ :=
  (WeakFoundation.invertible_iff h hi c).mp (MatroidWeakIdyll.four_point i hi)

end Four

section Six
open MatroidWeakIdyll
variable {i : Fin M.eRank.toNat → Fin 6} (hi : i ∈ bases M) (c : Choice M M.eRank.toNat)
local notation "h" => strong.native_ground

def square : Limits.IsLimit (WeakFoundation.cone h hi c) :=
  WeakFoundation.pullbackLimit h hi c

theorem six_no_inverse :
    ¬ ∃ a : Hom (StrongFoundation.Carrier h hi c) (WeakFoundation.Carrier h hi c),
      a.comp (WeakFoundation.comparisonBase h hi c) = Hom.id _ ∧
      (WeakFoundation.comparisonBase h hi c).comp a = Hom.id _ :=
  fun he ↦ failure hi ((WeakFoundation.invertible_iff h hi c).mpr he)

/-- The obstruction already holds on the foundation, even before any
of the independent unit values are specified. -/
theorem six_points :
    Nonempty (Hom (WeakFoundation.Carrier h hi c) (ShortNull ℚ)) ∧
    IsEmpty (Hom (StrongFoundation.Carrier h hi c) (ShortNull ℚ)) := by
  refine ⟨⟨(WeakFoundation.homEquivAt h hi c rank).symm
    (WeakRescalingClasses.ofRep lifted support)⟩,⟨fun f ↦ ?_⟩⟩
  let g := f.comp (StrongFoundation.project h hi c)
  apply MatroidSixSupport.rational.2.2 M.eRank.toNat
  exact ⟨StrongCoefficientMatroid.map g (universal h hi).val,
    (StrongCoefficientMatroid.native_map g _).trans (universal h hi).property⟩

theorem free_units (t : c.Nonroot → (ShortNull ℚ)ˣ) :
    ∃ f : Hom (PluckerBand.WeakRealization.Universal h hi) (ShortNull ℚ),
      ∀ x, f.onUnits ((WeakFoundation.presentation h hi c).unit x) = t x := by
  obtain ⟨g⟩ := (six_points hi c).1
  obtain ⟨f,hf⟩ := ((WeakFoundation.presentation h hi c).split
    (.of (ShortNull ℚ))).surjective (g,t)
  exact ⟨f,fun x ↦ congrFun (congrArg Prod.snd hf) x⟩

end Six
end Examples.MatroidWeakLaurent
