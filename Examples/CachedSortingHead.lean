import Examples.SortingHead
import Applications.Resources.CachedSortingHead

/-! Checked uses of cached selection, including representation tags and tie controls. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.CachedSortingHead

open Applications.Sorting.Head
open Examples.SortingHead

def winner {Payload : Type} (xs : List (Record Payload)) : Option (Record Payload) :=
  cachedSelect Record.key id xs

theorem empty : winner ([] : List (Record String)) = none := rfl

theorem singleton {Payload : Type} (a : Record Payload) :
    winner [a] = some a := rfl

theorem duplicates_expected : winner duplicates = some ⟨5, "first"⟩ :=
  (cachedSelect_eq_run Record.key id duplicates).trans SortingHead.duplicates_expected

theorem adversarial_expected (n : Nat) :
    winner (adversarial n) = some ⟨(n : Int), "first"⟩ :=
  (cachedSelect_eq_select Record.key id _).trans (direct_adversarial n)

theorem represented_expected :
    cachedSelect Record.key decode represented = some (17, ⟨15, "first"⟩) :=
  (cachedSelect_eq_run Record.key decode _).trans SortingHead.represented_expected

/-- Distinct tags can decode to exactly the same record, not merely equal keys. -/
theorem discarded_tag_retained :
    cachedSelect Record.key decode [(17, ⟨15, "same"⟩), (99, ⟨15, "same"⟩)] =
      some (17, ⟨15, "same"⟩) := by decide

/-- This decoder is neither injective nor surjective. The public theorem needs neither. -/
def magnitude (x : Nat × Int) : Int := Int.ofNat x.2.natAbs

theorem magnitude_expected :
    cachedSelect id magnitude [(7, -9), (8, 9), (1, 2)] = some (7, -9) := by
  rw [cachedSelect_eq_fold]
  decide

theorem magnitude_spec (xs : List (Nat × Int)) :
    FirstMaximum magnitude xs (cachedSelect id magnitude xs) :=
  cachedSelect_representation_spec id magnitude xs

theorem magnitude_not_surjective : ¬ Function.Surjective magnitude := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  have hp : 0 ≤ magnitude x := Int.natCast_nonneg _
  omega

theorem magnitude_not_injective : ¬ Function.Injective magnitude := by
  intro h
  have he := h (a₁ := (7, -9)) (a₂ := (8, 9)) (by decide)
  have := congrArg Prod.fst he
  contradiction

/-- Deliberately wrong: a later equal key replaces the first record. -/
def lastOnTies {α : Type} (score : α → Int) (xs : List α) : Option α :=
  xs.foldl (fun acc x => match acc with
    | none => some x
    | some a => some (if score a ≤ score x then x else a)) none

def ties : List (Record String) := [⟨5, "first"⟩, ⟨5, "second"⟩, ⟨5, "third"⟩]

theorem wrong_tie_control :
    lastOnTies Record.key ties = some ⟨5, "third"⟩ ∧
    winner ties = some ⟨5, "first"⟩ ∧
    ¬ FirstMaximum Record.key ties (lastOnTies Record.key ties) := by
  refine ⟨by decide, by decide, ?_⟩
  change ¬ FirstMaximum Record.key ties (some ⟨5, "third"⟩)
  simp [FirstMaximum, ties]

/-- An actual nonempty instance of the exact machine execution theorem. -/
theorem represented_machine :
    (Resources.CachedSortingHead.measured (Record.key ∘ decode) represented) =
      (some (17, ⟨15, "first"⟩), (4, 3)) := by
  apply Prod.ext
  · exact (Resources.CachedSortingHead.measured_value Record.key decode _).trans
      represented_expected
  · exact Resources.CachedSortingHead.measured_work _ _

theorem empty_machine :
    Resources.CachedSortingHead.measured (fun x : Int => x) [] = (none, (0, 0)) := rfl

theorem singleton_machine :
    Resources.CachedSortingHead.measured (fun x : Int => x) [-7] =
      (some (-7), (1, 0)) := rfl

theorem increasing :
    winner [⟨1, "a"⟩, ⟨2, "b"⟩, ⟨3, "c"⟩] = some ⟨3, "c"⟩ := by decide

theorem decreasing :
    winner [⟨3, "a"⟩, ⟨2, "b"⟩, ⟨1, "c"⟩] = some ⟨3, "a"⟩ := by decide

#guard winner ties == some ⟨5, "first"⟩
#guard winner (adversarial 256) == some ⟨256, "first"⟩
#guard cachedSelect Record.key decode represented == some (17, ⟨15, "first"⟩)
#guard lastOnTies Record.key ties != winner ties

theorem fast_empty (score : Int → Int) :
    cachedSelectFast score id [] = none := rfl

theorem fast_singleton (score : Int → Int) (x : Int) :
    cachedSelectFast score id [x] = some x := rfl

theorem fast_two :
    cachedSelectFast id magnitude [(1, 2), (7, -9)] = some (7, -9) := by
  rw [cachedSelectFast_eq_cachedSelect]
  decide

theorem fast_noninjective_tie :
    cachedSelectFast id magnitude [(7, -9), (8, 9), (1, 2)] = some (7, -9) :=
  (cachedSelectFast_eq_cachedSelect id magnitude _).trans magnitude_expected

theorem fast_wrong_tie_control :
    cachedSelectFast Record.key id ties ≠ lastOnTies Record.key ties := by
  rw [cachedSelectFast_eq_cachedSelect]
  decide

theorem fast_singleton_machine (score : Int → Int) (x : Int) :
    Resources.CachedSortingHead.measuredFast score [x] = (some x, (0, 0)) := rfl

/-- The old singleton count cannot be reused for the new execution. -/
theorem fast_not_old_singleton_tariff :
    (Resources.CachedSortingHead.measuredFast id [(-7 : Int)]).2 ≠ (1, 0) := by decide

theorem fast_represented_machine :
    Resources.CachedSortingHead.measuredFast (Record.key ∘ decode) represented =
      (some (17, ⟨15, "first"⟩), (4, 3)) := by
  apply Prod.ext
  · exact (Resources.CachedSortingHead.measuredFast_value Record.key decode _).trans
      ((cachedSelectFast_eq_cachedSelect Record.key decode _).trans represented_expected)
  · exact Resources.CachedSortingHead.measuredFast_work _ _

#guard cachedSelectFast id magnitude [] == none
#guard cachedSelectFast id magnitude [(7, -9)] == some (7, -9)
#guard cachedSelectFast id magnitude [(1, 2), (7, -9)] == some (7, -9)
#guard cachedSelectFast id magnitude [(7, -9), (8, 9)] == some (7, -9)
#guard cachedSelectFast Record.key id ties != lastOnTies Record.key ties

end Examples.CachedSortingHead
