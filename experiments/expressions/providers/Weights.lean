import Project

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull.LibraryChoice

/-- An affine observation evolves by a scalar affine map if both column
weights and the constant term agree. -/
theorem weighted_update (w r s : Row) (k b : Nat)
    (hx : k * w.x = w.x * r.x + w.y * s.x)
    (hy : k * w.y = w.x * r.y + w.y * s.y)
    (hc : k * w.bias + b = w.x * r.bias + w.y * s.bias + w.bias)
    (z : Nat × Nat) :
    k * w.value z + b = w.value (r.value z, s.value z) := by
  calc
    _ = (k * w.x) * z.1 + (k * w.y) * z.2 + (k * w.bias + b) := by
      simp only [Row.value, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    _ = _ := by
      rw [hx, hy, hc]
      simp only [Row.value, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      ac_rfl

def weight : Row := ⟨1, 2, 0⟩

def scalar (a : Nat × Nat) (gate : Demand) : Loop .base where
  seed := num (weight.value a)
  read := .var .here
  update := offset (scale (.var .here) 2) 2
  policy := gate

def offer (a : Nat × Nat) (gate : Demand) : Reduction (source a gate) .base where
  target := scalar a gate
  project := weight.value
  seed := rfl
  step := by
    intro z
    have read : applyTo (source a gate).read z = weight.value z := weight.sound z
    have ident : applyTo (scalar a gate).read (weight.value z) = weight.value z := rfl
    have step : applyTo (scalar a gate).update (weight.value z) =
        weight.value (applyTo (source a gate).update z) := by
      change FirstOrderCompiler.eval denote
          (offset (scale (.var .here : Fn .base .base) 2) 2) ((), weight.value z) =
        weight.value (applyTo (Row.term ⟨0,2,0⟩) z, applyTo (Row.term ⟨1,1,1⟩) z)
      rw [offset_eq, scale_eq, Row.sound, Row.sound]
      exact weighted_update weight ⟨0,2,0⟩ ⟨1,1,1⟩ 2 2 rfl rfl rfl z
    simp only [Loop.tick, Loop.source, Progress.Sequence.through, read, ident, step,
      show (scalar a gate).policy = gate from rfl, show (source a gate).policy = gate from rfl]
    cases gate.more (weight.value z) <;> cases h : gate.keep (weight.value z) <;> simp [h]

end StreamBlocks.Pull.LibraryChoice
