import Applications.Matroid.Coefficients

/-! # Normalization by a unit in a monoid -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.UnitRatio
variable {B C : Type*} [Monoid B] [Monoid C] {b c : B}

/-- Multiply on the right by the inverse of a unit pivot. -/
def value (a : B) (h : IsUnit b) : B := a * (↑h.unit⁻¹ : B)

theorem unit (hb : IsUnit b) (hc : IsUnit c) : IsUnit (value c hb) :=
  hc.mul hb.unit⁻¹.isUnit

theorem self (hb : IsUnit b) : value b hb = 1 := hb.mul_val_inv

theorem one (a : B) (h : IsUnit b) (he : b = 1) : value a h = a := by
  subst b
  simp [value]

theorem trans (a : B) (hb : IsUnit b) (hc : IsUnit c) :
    value (value a hb) (unit hb hc) = value a hc := by
  have hu : (unit hb hc).unit = hc.unit * hb.unit⁻¹ := Units.ext rfl
  rw [value,hu,value,value,mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,
    ← mul_assoc (↑hb.unit⁻¹ : B) (↑hb.unit : B),Units.inv_mul,one_mul]

theorem map (f : B →* C) (a : B) (hb : IsUnit b) :
    f (value a hb) = value (f a) (hb.map f) := by
  have hu : (hb.map f).unit = Units.map f hb.unit := Units.ext rfl
  rw [value,value,hu,map_mul]
  rfl

end Applications.Matroid.UnitRatio
