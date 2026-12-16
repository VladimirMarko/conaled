import Applications.Matroid.FourPointSign
import Examples.MatroidFourPointTract

/-! # Rational sign orbits and the obstruction in characteristic two -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFieldOrder
open Applications.Matroid Applications.Matroid.Coefficients Applications.Matroid.FourPoint
open SignTract

def minusOne : Parameter ℚ := ⟨-1, by norm_num⟩
def half : Parameter ℚ := ⟨1/2, by norm_num⟩

example : (signs minusOne).val = (-1,1) := (signs_left _).mpr (by norm_num [minusOne])

example : signs half = MatroidFourPointTract.positive :=
  Subtype.ext ((signs_middle half).mpr (by norm_num [half]))

example : signs MatroidFourPoint.two = MatroidFourPointTract.mixed :=
  Subtype.ext ((signs_right _).mpr (by norm_num [MatroidFourPoint.two]))

/-- The rational field order pulled back along an ordered field inclusion. -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℚ) :
    x ∈ (orderingEquiv ((signMap K).comp (Hom.ofRingHom (Rat.castHom K)))).val ↔ 0 ≤ x := by
  rw [mem_pullback]
  change (Rat.castHom K) x ∈ (orderingEquiv (orderingEquiv.symm (nonnegative K))).val ↔ _
  rw [Equiv.apply_symm_apply]
  change (0 : K) ≤ (x : K) ↔ _
  exact Rat.cast_nonneg

example (o : StrongOrbits ℚ) :
    mapStrong (Krasner.support SignType) (mapStrong (signMap ℚ) o) =
      mapStrong (Krasner.support ℚ) o := by
  rw [← mapStrong_comp, support_comp]

theorem no_sign_map {K : Type*} [Field K] [CharP K 2] : IsEmpty (Hom K SignType) := by
  constructor
  intro f
  have h := SignTract.map_neg f 1
  rw [CharTwo.neg_eq, f.map_one] at h
  exact absurd h (by decide)

theorem no_binary_ordering : IsEmpty (SignTract.Ordering (ZMod 2)) :=
  ⟨fun P ↦ no_sign_map.false (orderingEquiv.symm P)⟩

end Examples.MatroidFieldOrder
