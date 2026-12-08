import Applications.Sorting.Head
import Applications.Resources.InsertionWork

/-!
# Work of direct selection versus sorting for the head observation

The direct model charges `(key comparisons, visited input cons cells)` along
the existing argmin recurrence. A comparison is one ordered-key test, excluding
key/decoder evaluation and integer bit complexity. Visits count source list
destructuring, not stack space or machine instructions.

Insertion's existing branch-based comparison model supplies the comparison.
Optional head adds no key comparisons. These models do not measure wall time.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Resources.SortingHead

open Applications.Sorting.Head

variable {α ρ σ : Type}

/-- Instrument the shared selector recurrence, retaining its actual selected value. -/
def selectMeasured (score : α → Int) : List α → Measured (Option α) (Nat × Nat)
  | [] => (none, (0, 0))
  | x :: xs =>
    let tail := selectMeasured score xs
    match tail.1 with
    | none => (some x, (tail.2.1, tail.2.2 + 1))
    | some y =>
      (some (if -score x ≤ -score y then x else y), (tail.2.1 + 1, tail.2.2 + 1))

theorem selectMeasured_value (score : α → Int) (xs : List α) :
    (selectMeasured score xs).1 =
      Optimization.Thinning.argmin (fun x => -score x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [selectMeasured, Optimization.Thinning.argmin, ← ih]
    cases (selectMeasured score xs).1 <;> rfl

/-- Exactly one visit per input cell and one comparison after the first candidate. -/
theorem selectMeasured_work (score : α → Int) (xs : List α) :
    (selectMeasured score xs).2 = (xs.length - 1, xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : (selectMeasured score xs).1 with
    | none =>
      have hn : xs = [] := (Optimization.Thinning.argmin_eq_none_iff _ xs).mp
        ((selectMeasured_value score xs).symm.trans he)
      subst xs
      rfl
    | some a =>
      have hn : xs ≠ [] := by
        intro h
        subst xs
        simp [selectMeasured] at he
      have hp := List.length_pos_iff.mpr hn
      simp only [selectMeasured, he, ih, List.length_cons]
      congr 1
      omega

theorem selectMeasured_select (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (selectMeasured (key ∘ decode) xs).1 = select key decode xs :=
  selectMeasured_value _ _

/-- The measured value agrees with the original composed runner on raw records. -/
theorem selectMeasured_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (selectMeasured (key ∘ decode) xs).1 = run key decode xs :=
  (selectMeasured_select key decode xs).trans (select_eq_run key decode xs)

/-- Reuse insertion's existing comparison tariff; head adds no key comparison. -/
abbrev sortingComparisons (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Nat :=
  InsertionSort.sortComparisons (fun a b => -key (decode a) ≤ -key (decode b)) xs

/-- The existing measured sorting computation is the one used by `run`. -/
theorem measuredSorting_head (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (InsertionSort.sortMeasured (fun a b => -key (decode a) ≤ -key (decode b)) xs).1.head? =
      run key decode xs := by
  rw [InsertionSort.sortMeasured_value]
  have he := Applications.Sorting.DecodedInsertion.sort_eq_insertionOn
    (fun x => -key (decode x)) (fun a b => decide (-key (decode a) ≤ -key (decode b)))
    (by intros; simp) xs
  exact congrArg List.head? he.symm

/-- Direct selection never uses more key comparisons than the retained sort route. -/
theorem comparisons_le_sorting (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (selectMeasured (key ∘ decode) xs).2.1 ≤ sortingComparisons key decode xs := by
  rw [selectMeasured_work]
  exact InsertionSort.sortComparisons_lower _ xs

/-- Strictly increasing decoded keys force insertion to traverse every sorted tail. -/
theorem sortingComparisons_ascending (key : σ → Int) (decode : ρ → σ) (xs : List ρ)
    (h : xs.Pairwise (fun a b => key (decode a) < key (decode b))) :
    sortingComparisons key decode xs = xs.length * (xs.length - 1) / 2 := by
  apply InsertionSort.sortComparisons_of_opposite
  exact h.imp (by intro a b hab; omega)

/-- On the ascending family of length at least three the comparison saving is strict. -/
theorem comparisons_lt_sorting_of_ascending (key : σ → Int) (decode : ρ → σ)
    (xs : List ρ) (h : xs.Pairwise (fun a b => key (decode a) < key (decode b)))
    (hn : 3 ≤ xs.length) :
    (selectMeasured (key ∘ decode) xs).2.1 < sortingComparisons key decode xs := by
  have ht := InsertionSort.sortComparisons_double_of_opposite
    (fun a b => -key (decode a) ≤ -key (decode b)) xs
    (h.imp (by intro a b hab; omega))
  rw [selectMeasured_work]
  change xs.length - 1 < sortingComparisons key decode xs
  change 2 * sortingComparisons key decode xs = xs.length * (xs.length - 1) at ht
  have hp : 2 ≤ xs.length - 1 := by omega
  nlinarith

end Resources.SortingHead
