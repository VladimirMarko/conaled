import Applications.Sorting.CachedHead
import Applications.Resources.SortingHead

/-!
# A register machine for cached first-maximum selection

The machine separates decoded-key evaluation from comparison. Its states carry
an input cursor, an optional winning record/key, and (only in `scored`) an incoming
record/key. `execute` is a tail-recursive fuelled interpreter with cumulative
counters, not a retained trace. The erasure theorem links it to `cachedSelect`.

One evaluation is one call of the combined score, regardless of the decoder's
internal work. Slots hold values of arbitrary size. Input/output storage, integer
bit complexity, score-internal space, and backend allocation are separate.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Resources.CachedSortingHead

open Applications.Sorting.Head

variable {α ρ σ : Type}

/-- `(combined-key evaluations, ordered-key comparisons)`. -/
abbrev Work := Nat × Nat

inductive Machine (α : Type) where
  | scan (rest : List α) (acc : Cached.Acc α)
  | scored (rest : List α) (acc : Cached.Acc α) (incoming : α) (key : Int)
  | done (output : Option α)
  deriving Repr, DecidableEq

/-- Each charge occurs at the transition that performs the named operation. -/
def transition (score : α → Int) : Machine α → Measured (Machine α) Work
  | .scan [] acc => (.done (Cached.result acc), (0, 0))
  | .scan (x :: xs) acc => (.scored xs acc x (score x), (1, 0))
  | .scored xs acc x k =>
    (.scan xs (Cached.offer acc x k), (0, if acc.isSome then 1 else 0))
  | .done out => (.done out, (0, 0))

def execute (score : α → Int) : Nat → Machine α → Work → Measured (Machine α) Work
  | 0, state, work => (state, work)
  | fuel + 1, state, work =>
    let next := transition score state
    execute score fuel next.1 (work + next.2)

/-- Exact execution, including termination and both counters, from any accumulator. -/
theorem execute_scan (score : α → Int) (xs : List α) (acc : Cached.Acc α) (work : Work) :
    execute score (2 * xs.length + 1) (.scan xs acc) work =
      (.done (Cached.result (xs.foldl (Cached.step score) acc)),
        (work.1 + xs.length, work.2 + (xs.length - if acc.isSome then 0 else 1))) := by
  induction xs generalizing acc work with
  | nil =>
    simp [execute, transition]
  | cons x xs ih =>
    have hf : 2 * (x :: xs).length + 1 = (2 * xs.length + 1) + 1 + 1 := by
      simp only [List.length_cons]
      omega
    rw [hf]
    change execute score (2 * xs.length + 1) (.scan xs (Cached.step score acc x))
      (work + (1, 0) + (0, if acc.isSome then 1 else 0)) = _
    rw [ih]
    simp only [List.foldl_cons, Cached.step, Cached.offer_isSome, ↓reduceIte,
      Nat.sub_zero, List.length_cons, Prod.fst_add, Prod.snd_add]
    cases acc <;> simp <;> omega

/-- Exactly enough transitions to consume the input and return the selected record. -/
def measured (score : α → Int) (xs : List α) : Measured (Option α) Work :=
  let final := execute score (2 * xs.length + 1) (.scan xs none) (0, 0)
  (match final.1 with | .done out => out | _ => none, final.2)

theorem measured_value (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (measured (key ∘ decode) xs).1 = cachedSelect key decode xs := by
  simp [measured, execute_scan, cachedSelect_eq_fold]

/-- Natural subtraction is `max (n - 1) 0`, including the empty case. -/
theorem measured_work (score : α → Int) (xs : List α) :
    (measured score xs).2 = (xs.length, xs.length - 1) := by
  simp [measured, execute_scan]

theorem measured_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (measured (key ∘ decode) xs).1 = run key decode xs :=
  (measured_value key decode xs).trans (cachedSelect_eq_run key decode xs)

/-- Live candidate slots only; the list cursor and output are accounted separately. -/
def candidateSlots : Machine α → Nat
  | .scan _ acc => if acc.isSome then 2 else 0
  | .scored _ acc _ _ => (if acc.isSome then 2 else 0) + 2
  | .done _ => 0

/-- The machine's control is a program counter, with no return-stack component. -/
def continuationSlots (_ : Machine α) : Nat := 0

theorem slots_bounded (state : Machine α) :
    candidateSlots state ≤ 4 ∧ continuationSlots state = 0 := by
  cases state with
  | scan xs acc => cases acc <;> simp [candidateSlots, continuationSlots]
  | scored xs acc x k => cases acc <;> simp [candidateSlots, continuationSlots]
  | done out => simp [candidateSlots, continuationSlots]

/-- The bound covers every intermediate transition, including key evaluation output. -/
theorem execute_slots (score : α → Int) (fuel : Nat) (state : Machine α) (work : Work) :
    candidateSlots (execute score fuel state work).1 ≤ 4 ∧
      continuationSlots (execute score fuel state work).1 = 0 :=
  slots_bounded _

/-- The fast route's bounded dispatch returns immediately for zero or one input.
For larger inputs it starts the unchanged scoring/comparison machine. -/
def fastStart : List α → Machine α
  | [] => .done none
  | [x] => .done (some x)
  | x :: y :: xs => .scan (x :: y :: xs) none

def fastFuel (xs : List α) : Nat :=
  if xs.length ≤ 1 then 0 else 2 * xs.length + 1

/-- Counters belong to the dispatched execution, not to the old n-score tariff. -/
def measuredFast (score : α → Int) (xs : List α) : Measured (Option α) Work :=
  let final := execute score (fastFuel xs) (fastStart xs) (0, 0)
  (match final.1 with | .done out => out | _ => none, final.2)

theorem measuredFast_value (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (measuredFast (key ∘ decode) xs).1 = cachedSelectFast key decode xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [measuredFast, fastFuel, fastStart]
      rw [ite_eq_right (by simp), execute_scan]
      rfl

/-- Natural subtraction gives `max (n-1, 0)` comparisons. The score tariff changes
only at length one; the length-at-least-two execution is the original machine. -/
theorem measuredFast_work (score : α → Int) (xs : List α) :
    (measuredFast score xs).2 =
      (if xs.length ≤ 1 then 0 else xs.length, xs.length - 1) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [measuredFast, fastFuel, fastStart]
      rw [ite_eq_right (by simp), execute_scan]
      simp

/-- Includes the dispatch result and every subsequent intermediate machine state.
The input cursor and returned record are outside the candidate-slot tariff. -/
theorem measuredFast_slots (score : α → Int) (xs : List α) (fuel : Nat) :
    candidateSlots (execute score fuel (fastStart xs) (0, 0)).1 ≤ 4 ∧
      continuationSlots (execute score fuel (fastStart xs) (0, 0)).1 = 0 :=
  execute_slots _ _ _ _

theorem comparisons_eq_old (score : α → Int) (xs : List α) :
    (measured score xs).2.2 = (SortingHead.selectMeasured score xs).2.1 := by
  rw [measured_work, SortingHead.selectMeasured_work]

/-- Refine the old recurrence: its nonempty-tail branch evaluates two keys. -/
def oldMeasured (score : α → Int) : List α → Measured (Option α) Work
  | [] => (none, (0, 0))
  | x :: xs =>
    let tail := oldMeasured score xs
    match tail.1 with
    | none => (some x, tail.2)
    | some y =>
      let kx := score x
      let ky := score y
      (some (if -kx ≤ -ky then x else y), (tail.2.1 + 2, tail.2.2 + 1))

theorem oldMeasured_eq (score : α → Int) (xs : List α) :
    oldMeasured score xs =
      ((SortingHead.selectMeasured score xs).1,
        (2 * (SortingHead.selectMeasured score xs).2.1,
          (SortingHead.selectMeasured score xs).2.1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [oldMeasured, ih, SortingHead.selectMeasured]
    cases (SortingHead.selectMeasured score xs).1 <;> simp [Nat.mul_add]

theorem oldMeasured_value (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (oldMeasured (key ∘ decode) xs).1 = select key decode xs := by
  rw [oldMeasured_eq]
  exact SortingHead.selectMeasured_select key decode xs

theorem oldMeasured_work (score : α → Int) (xs : List α) :
    (oldMeasured score xs).2 = (2 * (xs.length - 1), xs.length - 1) := by
  rw [oldMeasured_eq, SortingHead.selectMeasured_work]

/-- Reweight the existing sorting trace by the comparator's two score calls.
This tariff excludes negation, allocation and integer bit complexity. -/
def sortingMeasured (score : α → Int) (xs : List α) : Measured (Option α) Work :=
  let sorted := InsertionSort.sortMeasured (fun a b => -score a ≤ -score b) xs
  (sorted.1.head?, (2 * sorted.2.1, sorted.2.1))

theorem sortingMeasured_value (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (sortingMeasured (key ∘ decode) xs).1 = run key decode xs :=
  SortingHead.measuredSorting_head key decode xs

theorem sortingMeasured_work (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (sortingMeasured (key ∘ decode) xs).2 =
      (2 * SortingHead.sortingComparisons key decode xs,
        SortingHead.sortingComparisons key decode xs) := rfl

end Resources.CachedSortingHead
