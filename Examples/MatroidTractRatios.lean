import Applications.Matroid.TractRatios
import Applications.Matroid.InitialCoefficients
import Examples.MatroidWeakIdyll

/-! # Extending coefficients and testing descent of rescaling classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidTractRatios
open Applications.Matroid Coefficients ExchangeNormalization

section Signed
open InitialTract
attribute [local instance] LongNull.tractOfTract

/-- Two copies of the sign pair give an obstruction to the comparison. -/
theorem no_comparison :
    ¬ ∃ f : Hom (ShortNull Carrier) Carrier, ∀ x : Carrier, f x = x := by
  intro h
  have hp := ShortNull.Generated.short (Tract.null_one_epsilon (F := Carrier))
    (by simp [nonzeroCount_cons,tract_epsilon])
  have hc := SignedPairNull.nonzeroCount_le_two (ShortNull.comparison_iff.mp h _ (.add hp hp))
  simp [nonzeroCount_cons,tract_epsilon] at hc

/-- The map to the rationals still reflects label rescaling. -/
theorem signed_injective {E : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
    (L : BasisListing M r) :
    Function.Injective (WeakRescalingClasses.map (M := M) (r := r) (hom (F := ℚ))) := by
  apply WeakRescalingClasses.map_injective L
  intro a b
  rcases cases_sign a with rfl|rfl|rfl <;> rcases cases_sign b with rfl|rfl|rfl <;>
    norm_num [hom_epsilon]

end Signed

section Six
open MatroidWeakIdyll

theorem outside_image : WeakRescalingClasses.ofRep lifted support ∉
    Set.range (RescalingClasses.toWeak (M := M) (r := 3) (F := ShortNull ℚ)) :=
  fun h ↦ missing_long ((RescalingClasses.mem_range_toWeak lifted support).mp h)

theorem rational_image :
    WeakRescalingClasses.map (ShortNull.forget ℚ) (WeakRescalingClasses.ofRep lifted support) =
      (RescalingClasses.ofRep strong (M := M) rfl).toWeak := by
  rw [WeakRescalingClasses.map_ofRep,RescalingClasses.toWeak_ofRep]
  rfl

/-- Every loop value lifts, even though the strong orbit does not. -/
theorem same_loops (L : BasisListing M 3) {x : Fin 6} (p : Path M x x) :
    RescalingClasses.holonomy L (RescalingClasses.ofRep strong rfl) p =
      (ShortNull.forget ℚ).onUnits
        (WeakRescalingClasses.holonomy L (WeakRescalingClasses.ofRep lifted support) p) := by
  rw [← WeakRescalingClasses.holonomy_map,rational_image,RescalingClasses.holonomy_toWeak]

theorem no_strong_descent :
    RescalingClasses.ofRep strong (M := M) rfl ∉
      Set.range (RescalingClasses.map (M := M) (r := 3) (ShortNull.forget ℚ)) := by
  obtain ⟨L⟩ : Nonempty (BasisListing M 3) := rank ▸ BasisListing.exists_listing M
  rintro ⟨a,ha⟩
  apply outside_image
  refine ⟨a,WeakRescalingClasses.map_injective L (ShortNull.forget ℚ)
    (fun _ _ h ↦ h) ?_⟩
  rw [← RescalingClasses.toWeak_map,ha,rational_image]

end Six
end Examples.MatroidTractRatios
