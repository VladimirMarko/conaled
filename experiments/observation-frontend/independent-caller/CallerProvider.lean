import SquareKit.ExecutableRealization

namespace IndependentCaller

structure Bundle where
  nested : (Nat × Nat) × Unit
  mathematical : Nat

noncomputable def unavailableNat : Nat :=
  Classical.choice (inferInstance : Nonempty Nat)

noncomputable def producer (n : Nat) : Bundle :=
  ⟨((2 * n + 3, n + 5), ()), unavailableNat⟩

structure DependentBundle where
  index : Nat
  payload : Fin (index + 1)
  tag : Nat

noncomputable def dependentProducer (n : Nat) : DependentBundle :=
  ⟨unavailableNat, ⟨0, Nat.zero_lt_succ _⟩, n + 11⟩

end IndependentCaller
