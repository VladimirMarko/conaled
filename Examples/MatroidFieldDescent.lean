import Applications.Matroid.FourPointInvariant
import Applications.Matroid.WeakDescent
import Applications.Matroid.SubspaceDescent
import Examples.MatroidTractRatios
import Examples.MatroidRescaling

/-! # Projective descent, orbit descent and the obstruction from long relations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFieldDescent
open Applications.Matroid Coefficients ExchangeNormalization RescalingClasses
  MatroidRescaling MatroidCoefficients

def inclusion := Hom.ofRingHom (Rat.castHom ℂ)

theorem imaginary : Complex.I ∉ Set.range inclusion := by
  rintro ⟨q,hq⟩
  have h := congrArg Complex.im hq
  simp [inclusion] at h

def weights : Fin 2 → ℂˣ := ![1,Units.mk0 Complex.I Complex.I_ne_zero]

def point := weights • StrongCoefficientMatroid.map inclusion (line 1)

theorem support : point.native = (line 1).native := by
  rw [point,StrongCoefficientMatroid.native_smul,StrongCoefficientMatroid.native_map]

/-- The orbit comes from the rational line, so its field of definition is
contained in the image of the rationals. -/
theorem line_descends (L : BasisListing (line 1).native 1) :
    fieldOfDefinition L (ofRep point support) ≤ (Rat.castHom ℂ).fieldRange := by
  rw [← field_descent_iff]
  refine ⟨ofRep (line 1) rfl,?_⟩
  rw [map_ofRep]
  exact (eq_iff.mpr ⟨weights,rfl⟩).symm

/-- Even allowing a common projective scalar does not suffice. -/
theorem point_outside : point ∉ Set.range (StrongCoefficientMatroid.map inclusion) := by
  rintro ⟨P,hP⟩
  induction P using Quotient.inductionOn with
  | _ p =>
    change StrongCoefficientMatroid.map inclusion (StrongCoefficientMatroid.mk p.val p.property) =
      weights • StrongCoefficientMatroid.map inclusion
        (StrongCoefficientMatroid.mk (lineCoordinates 1) (line_strong 1)) at hP
    rw [StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.map_mk,
      StrongCoefficientMatroid.smul_mk,StrongCoefficientMatroid.mk_eq_mk] at hP
    obtain ⟨u,hu⟩ := hP
    have h0 := congrArg (fun q : PluckerCoordinates ℂ (Fin 2) 1 ↦ q ![0]) hu
    have h1 := congrArg (fun q : PluckerCoordinates ℂ (Fin 2) 1 ↦ q ![1]) hu
    simp [weights,lineCoordinates,PluckerCoordinates.rankOne] at h0 h1
    apply imaginary
    refine ⟨p.val ![1] / p.val ![0],?_⟩
    change Rat.castHom ℂ _ = _
    rw [map_div₀]
    change inclusion _ / inclusion _ = _
    rw [h0,h1,mul_div_cancel_left₀ _ u.ne_zero]

def parameter : FourPoint.Parameter ℂ :=
  ⟨Complex.I,Complex.I_ne_zero,fun h ↦ imaginary ⟨1,inclusion.map_one.trans h.symm⟩⟩

/-- Despite the obstruction below, the unlabelled invariant is rational. -/
theorem rational_invariant : FourPoint.invariant parameter = inclusion (1/2) := by
  change (Complex.I^2 - Complex.I + 1)^3 / (Complex.I^2 * (1 - Complex.I)^2) =
    Rat.castHom ℂ (1/2)
  rw [Complex.I_sq]
  have h : (1 - Complex.I)^2 = -2 * Complex.I := by
    rw [sub_sq,Complex.I_sq]
    ring
  rw [h]
  norm_num
  field_simp
  ring_nf
  simp

def fourPoint := StrongCoefficientMatroid.mk (FourPoint.coordinates parameter.val)
  (FourPoint.strong parameter.val)

/-- The ordinary ordered cross ratio prevents even orbit descent. -/
theorem four_obstruction (L : BasisListing fourPoint.native 2) :
    ¬ fieldOfDefinition L (ofRep fourPoint rfl) ≤ (Rat.castHom ℂ).fieldRange := by
  rw [← field_descent_iff]
  rintro ⟨a,ha⟩
  induction a using Quotient.inductionOn with
  | _ P =>
    change map inclusion (ofRep P.val P.property) = _ at ha
    rw [map_ofRep,eq_iff] at ha
    obtain ⟨t,ht⟩ := ha
    have h := congrArg
      (fun p : StrongCoefficientMatroid ℂ (Fin 4) 2 ↦ p.crossRatio 0 1 2 3) ht
    have he : fourPoint.crossRatio 0 1 2 3 = some Complex.I :=
      FourPoint.ratio_coordinates _
    rw [StrongCoefficientMatroid.crossRatio_smul,he,StrongCoefficientMatroid.crossRatio_map] at h
    cases hx : P.val.crossRatio 0 1 2 3 with
    | none => rw [hx] at h; contradiction
    | some x => rw [hx] at h; exact imaginary ⟨x,(Option.some.inj h).symm⟩

section Six
open MatroidWeakIdyll MatroidTractRatios

/-- The identity on elements preserves and reflects short sums. Every
ratio lifts, but the four-term relation prevents strong descent. -/
theorem short_only (L : BasisListing M 3) :
    (∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      crossRatio L (ofRep strong rfl) Q ∈ (ShortNull.forget ℚ).onUnits.range) ∧
    (ofRep strong (M := M) rfl).toWeak ∈ Set.range (WeakRescalingClasses.map (ShortNull.forget ℚ)) ∧
    ofRep strong (M := M) rfl ∉ Set.range (map (ShortNull.forget ℚ)) := by
  have hi : Function.Injective (ShortNull.forget ℚ) := fun _ _ h ↦ h
  have h : ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      crossRatio L (ofRep strong rfl) Q ∈ (ShortNull.forget ℚ).onUnits.range :=
    fun Q _ ↦ ⟨_,(same_loops L Q.loop).symm⟩
  refine ⟨h,?_,?_⟩
  · apply (WeakRescalingClasses.mem_range_iff_ratios L _ hi
      (fun s hs ↦ (ShortNull.short_iff s hs).mpr) _).mpr
    intro Q hQ
    rw [WeakRescalingClasses.crossRatio,holonomy_toWeak]
    exact h Q hQ
  rw [mem_range_iff_long L _ hi _ lifted MatroidWeakIdyll.support rational_image]
  exact missing_long

end Six
end Examples.MatroidFieldDescent
