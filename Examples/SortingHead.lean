import Applications.Sorting.Head

/-! A public client of sorting/head composition, with full-record tie observations. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.SortingHead

open Applications.Sorting Applications.Sorting.Head

/-- Payloads need no equality or order for the component contracts. -/
structure Record (Payload : Type) where
  key : Int
  payload : Payload
  deriving Repr, DecidableEq, BEq

def winner {Payload : Type} (xs : List (Record Payload)) : Option (Record Payload) :=
  run Record.key id xs

theorem winner_spec {Payload : Type} (xs : List (Record Payload)) :
    FirstMaximum Record.key xs (winner xs) :=
  run_representation_spec Record.key id xs

theorem empty : winner ([] : List (Record String)) = none := rfl

theorem singleton {Payload : Type} (a : Record Payload) :
    winner [a] = some a := rfl

/-- Both maximal-key records survive sorting, in their original order. -/
theorem descending_ties {Payload : Type} (a b c : Payload) :
    insertion Record.key [⟨2, a⟩, ⟨3, b⟩, ⟨3, c⟩, ⟨2, a⟩] =
      [⟨3, b⟩, ⟨3, c⟩, ⟨2, a⟩, ⟨2, a⟩] := by
  simp [insertion, DecodedInsertion.sort_cons, DecodedInsertion.sort_nil,
    DecodedInsertion.insert_cons, DecodedInsertion.insert_nil]

theorem first_tie {Payload : Type} (a b c : Payload) :
    winner [⟨2, a⟩, ⟨3, b⟩, ⟨3, c⟩, ⟨2, a⟩] = some ⟨3, b⟩ := by
  change (insertion Record.key [⟨2, a⟩, ⟨3, b⟩, ⟨3, c⟩, ⟨2, a⟩]).head? = _
  rw [descending_ties]
  rfl

def duplicates : List (Record String) :=
  [⟨-3, "low"⟩, ⟨5, "first"⟩, ⟨5, "second"⟩, ⟨4, "below"⟩, ⟨5, "first"⟩]

theorem duplicates_expected : winner duplicates = some ⟨5, "first"⟩ := by decide

/-- A noninjective, nonidentity representation: discard a cache tag and undo
the stored key offset. Selection still returns the original represented record. -/
def decode (x : Nat × Record String) : Record String :=
  ⟨x.2.key - 10, x.2.payload⟩

def representedWinner (xs : List (Nat × Record String)) : Option (Nat × Record String) :=
  run Record.key decode xs

def represented : List (Nat × Record String) :=
  [(9, ⟨7, "low"⟩), (17, ⟨15, "first"⟩), (23, ⟨15, "second"⟩),
    (99, ⟨15, "first"⟩)]

theorem represented_expected :
    representedWinner represented = some (17, ⟨15, "first"⟩) := by decide

theorem represented_decoded_expected :
    (representedWinner represented).map decode = some ⟨5, "first"⟩ := by decide

/-- The nonidentity client uses the public composed-square correctness theorem. -/
theorem represented_spec (xs : List (Nat × Record String)) :
    FirstMaximum Record.key (xs.map decode) ((representedWinner xs).map decode) :=
  run_spec Record.key decode xs

theorem decoded_example_spec :
    FirstMaximum Record.key (represented.map decode) (some ⟨5, "first"⟩) := by
  rw [← represented_decoded_expected]
  exact represented_spec represented

theorem decode_not_injective : ¬ Function.Injective decode := by
  intro h
  have he := h (a₁ := (0, ⟨15, "same"⟩)) (a₂ := (1, ⟨15, "same"⟩)) rfl
  have := congrArg Prod.fst he
  contradiction

/-- Sortedness and permutation alone admit the wrong first maximal record.
The full stable contract rejects that reversal. -/
theorem sorted_permutation_does_not_fix_ties :
    let xs : List (Record String) := [⟨5, "first"⟩, ⟨5, "second"⟩]
    let ys : List (Record String) := [⟨5, "second"⟩, ⟨5, "first"⟩]
    KeySorted (fun x => -x.key) ys ∧ ys.Perm xs ∧
      ys.head? ≠ winner xs ∧ ¬ DescendingStable Record.key xs ys := by
  dsimp
  refine ⟨by decide, List.Perm.swap _ _ [], by decide, ?_⟩
  intro h
  have ht := h.stable (-5)
  change [Record.mk 5 "second", Record.mk 5 "first"] =
    [Record.mk 5 "first", Record.mk 5 "second"] at ht
  have := congrArg (fun xs => xs.head?.map Record.payload) ht
  contradiction

#guard winner ([] : List (Record String)) == none
#guard winner [Record.mk (-7) "only"] == some ⟨-7, "only"⟩
#guard winner duplicates == some ⟨5, "first"⟩
#guard representedWinner represented == some (17, ⟨15, "first"⟩)

end Examples.SortingHead
