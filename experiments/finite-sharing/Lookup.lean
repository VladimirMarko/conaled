import Producer

/-! Same values, different result boundaries. -/
set_option autoImplicit false
set_option warningAsError true

namespace FiniteProbe

@[noinline] def stored (seed : Nat) : Vector Nat 8 :=
  Vector.ofFn (produce seed)

@[noinline] def projected (seed : Nat) : Row :=
  (Vector.ofFn (produce seed)).get

@[noinline] def promised (seed : Nat) : Row :=
  let t := Vector.ofFn (produce seed)
  t.get

@[noinline] def expanded (seed : Nat) : Row :=
  fun i => (Vector.ofFn (produce seed)).get i

@[inline] def inlineProjected (seed : Nat) : Row :=
  (Vector.ofFn (produce seed)).get

@[noinline] def captured (seed : Nat) : Row × Nat :=
  let t := Vector.ofFn (produce seed)
  (t.get,seed)

@[noinline] def deferred (seed : Nat) : Row × Nat :=
  (fun i => (Vector.ofFn (produce seed)).get i,seed)

theorem same (seed : Nat) (i : Index) :
    (stored seed).get i = produce seed i ∧ projected seed i = produce seed i ∧
    expanded seed i = produce seed i ∧ inlineProjected seed i = produce seed i ∧
    (captured seed).1 i = produce seed i ∧ (deferred seed).1 i = produce seed i ∧
    promised seed i = produce seed i := by
  simp [Vector.get,stored,projected,expanded,inlineProjected,captured,deferred,promised]
  rfl

end FiniteProbe
