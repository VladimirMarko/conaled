import SquareKit.ObservationFrontend
import Examples.ExecutableRealization
import Applications.Sorting.Head

/-! Reusable producer evidence. Clients import this module without opening
opaque implementations or writing extraction proofs. -/
namespace Examples.ObservationFrontend.Providers
open SquareKit.ExecutableRealization

/-- An existing selected realization supplies a producer's implementation
equation without exposing its erased full model to callers. -/
@[observation_rule] theorem recovered_impl {A B : Squares.Rep} (r : Top A B) :
    r.recover.impl = r.value := r.correct.symm

noncomputable def chosen (n : Nat) : Nat :=
  Classical.choose (show ∃ m, m = n + 2 from ⟨n + 2, rfl⟩)

theorem chosen_eq (n : Nat) : chosen n = n + 2 :=
  Classical.choose_spec (show ∃ m, m = n + 2 from ⟨n + 2, rfl⟩)

noncomputable def pair (n : Nat) : Nat × Nat := (n + 1, chosen n)
def first {α β : Type} (p : α × β) : α := p.1
def twice (f : Nat → Nat) : Nat → Nat := f ∘ f
noncomputable def named : Nat → Nat := first ∘ pair

structure Dependent where
  index : Nat
  payload : Fin (index + 1)

noncomputable def dependent (n : Nat) : Dependent :=
  ⟨chosen n, ⟨0, Nat.zero_lt_succ _⟩⟩

/-- A sealed producer with a public selected-observation contract. Its definition
is unavailable to default-transparency normalization, but the provider proves
its interface equation once. -/
@[irreducible] noncomputable def sealed (n : Nat) : Nat × Nat :=
  Classical.choose (show ∃ p : Nat × Nat, p.1 = n + 1 from ⟨pair n, rfl⟩)

@[observation_rule] theorem sealed_first (n : Nat) : (sealed n).1 = n + 1 := by
  unfold sealed
  exact Classical.choose_spec
    (show ∃ p : Nat × Nat, p.1 = n + 1 from ⟨pair n, rfl⟩)

/-- There is deliberately no public observation equation for this package. -/
noncomputable opaque unavailable : Nat × Nat :=
  Classical.choice (show Nonempty (Nat × Nat) from ⟨(3, 7)⟩)

/-- A supplied primitive equation is a setting boundary, not an extraction
proof required separately for each composed program. -/
@[observation_rule] theorem primitive_chosen (n : Nat) : chosen n = n + 2 :=
  chosen_eq n

/-- Full-record equality, including first-on-ties identity. -/
@[observation_rule] theorem sorted_head {α : Type} (key : α → Int) (xs : List α) :
    (Applications.Sorting.Head.mathematicalSort key xs).head? =
      Applications.Sorting.Head.select key id xs := by
  simpa using (Applications.Sorting.Head.select_decode key id xs).symm

@[observation_rule] theorem model_head {α : Type} (key : α → Int) (xs : List α) :
    (Applications.Sorting.Head.headModel (id : α → α)).spec
      ((Applications.Sorting.Head.sortingModel key id).spec xs) =
        Applications.Sorting.Head.select key id xs :=
  sorted_head key xs

end Examples.ObservationFrontend.Providers
