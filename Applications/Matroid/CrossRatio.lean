import Applications.Matroid.Rescaling

/-! # An ordered cross ratio over tracts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Applications.Matroid
open Coefficients
variable {F G E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

namespace PluckerCoordinates

open Classical in
def ratio (n d : F) : Option F := if d = 0 then none else some (n / d)

omit [Tract F] [NullRelation F] in
theorem ratio_mul (u : Fˣ) (n d : F) :
    ratio ((u : F) * n) ((u : F) * d) = ratio n d := by
  by_cases h : d = 0
  · simp [ratio, h]
  · simp [ratio, h, mul_ne_zero u.ne_zero h, mul_div_mul_left _ _ u.ne_zero]

omit [Tract F] [Tract G] in
theorem ratio_map (f : Hom F G) (n d : F) :
    ratio (f n) (f d) = (ratio n d).map f := by
  by_cases h : d = 0
  · simp [ratio, h]
  · simp [ratio, h, show f (n / d) = f n / f d from map_div₀ f.toMonoidWithZeroHom n d]

variable (p : PluckerCoordinates F E 2) (a b c d : E)

/-- Ordered as [ad][bc]/([ac][bd]). A zero numerator is meaningful. -/
def crossRatio : Option F := ratio (p ![a,d] * p ![b,c]) (p ![a,c] * p ![b,d])

theorem crossRatio_eq_none :
    p.crossRatio a b c d = none ↔ p ![a,c] = 0 ∨ p ![b,d] = 0 := by
  simp [crossRatio, ratio, mul_eq_zero]
  tauto

theorem crossRatio_scale (u : Fˣ) :
    (p.scale u).crossRatio a b c d = p.crossRatio a b c d := by
  unfold crossRatio
  rw [← ratio_mul (u * u) (p ![a,d] * p ![b,c])]
  simp only [scale_apply, Units.val_mul]
  congr 1 <;> ac_rfl

theorem crossRatio_rescale (t : E → Fˣ) :
    (p.rescale t).crossRatio a b c d = p.crossRatio a b c d := by
  unfold crossRatio
  rw [← ratio_mul (t a * t b * t c * t d) (p ![a,d] * p ![b,c])]
  simp [Fin.prod_univ_two]
  congr 1 <;> ac_rfl

theorem crossRatio_map (f : Hom F G) :
    (p.map f).crossRatio a b c d = (p.crossRatio a b c d).map f := by
  simp only [crossRatio, map_apply, ← f.map_mul, ratio_map]

end PluckerCoordinates

namespace WeakCoefficientMatroid

def crossRatio (M : WeakCoefficientMatroid F E 2) (a b c d : E) : Option F :=
  Quotient.lift (fun p ↦ p.val.crossRatio a b c d) (by
    rintro p q ⟨u, h⟩
    rw [h, PluckerCoordinates.crossRatio_scale]) M

variable (M : WeakCoefficientMatroid F E 2) (a b c d : E)

@[simp] theorem crossRatio_smul (t : E → Fˣ) :
    (t • M).crossRatio a b c d = M.crossRatio a b c d := by
  induction M using Quotient.inductionOn with
  | _ p => exact p.val.crossRatio_rescale a b c d t

theorem crossRatio_map (f : Hom F G) :
    (map f M).crossRatio a b c d = (M.crossRatio a b c d).map f := by
  induction M using Quotient.inductionOn with
  | _ p => exact p.val.crossRatio_map a b c d f

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid

variable (M : StrongCoefficientMatroid F E 2) (a b c d : E)
def crossRatio := M.toWeak.crossRatio a b c d

@[simp] theorem crossRatio_smul (t : E → Fˣ) :
    (t • M).crossRatio a b c d = M.crossRatio a b c d := by
  simp [crossRatio]

theorem crossRatio_map (f : Hom F G) :
    (map f M).crossRatio a b c d = (M.crossRatio a b c d).map f := by
  rw [crossRatio, StrongCoefficientMatroid.toWeak_map, WeakCoefficientMatroid.crossRatio_map]
  rfl

end StrongCoefficientMatroid
end Applications.Matroid
