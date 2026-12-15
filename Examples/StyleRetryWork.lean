import Examples.StyleRetry
import Examples.StyleBatchWork

/-! Count logical comparisons by executing instrumented decision procedures.
This uses structural comparison even when two lists share storage. -/
namespace StyleRepair.Publication.Exact
open Durability Durability.Publication Shared

structure Work where
  identities : Nat := 0
  inputBindings : Nat := 0
  keys : Nat := 0
  rowBindings : Nat := 0
  deriving Repr, DecidableEq

def countedFind {P : Type} (k : Nat × Nat) : List (Record P) → Option (Record P) × Nat
  | [] => (none, 0)
  | e :: es =>
    if e.key = k then (some e, 1)
    else
      let r := countedFind k es
      (r.1, r.2 + 1)

theorem countedFind_eq {P : Type} (k : Nat × Nat) (h : List (Record P)) :
    (countedFind k h).1 = lookup k h := by
  induction h with
  | nil => rfl
  | cons e h ih => by_cases he : e.key = k <;> simp [countedFind, lookup, he, ih]

abbrev find (k : Nat × Nat) (h : Log) := countedFind k h

theorem find_eq (k : Nat × Nat) (h : Log) : (find k h).1 = lookup k h :=
  countedFind_eq k h

def compareInput (p q : Program) : Bool × Nat :=
  if p.lines = q.lines then
    let r := compareScope p.scope q.scope
    (r.1 && decide (p.theme = q.theme ∧ p.service = q.service), r.2)
  else (false, 0)

theorem compareInput_iff (p q : Program) : (compareInput p q).1 ↔ p = q := by
  cases p
  cases q
  simp only [compareInput, Program.mk.injEq]
  split <;> simp [compareScope_iff] <;> grind

def compareKey (x y : Query) : Bool × Nat :=
  match x, y with
  | .lookup a, .lookup b => compareScope a b
  | _, _ => (decide (x = y), 0)

theorem compareKey_iff (x y : Query) : (compareKey x y).1 ↔ x = y := by
  cases x <;> cases y <;> simp [compareKey, compareScope_iff]

def compareRows : List Pair → List Pair → Bool × Work
  | [], [] => (true, {})
  | [], _ | _, [] => (false, {})
  | x :: xs, y :: ys =>
    let k := compareKey x.1 y.1
    if k.1 ∧ x.2 = y.2 then
      let r := compareRows xs ys
      (r.1, { r.2 with keys := r.2.keys + 1, rowBindings := k.2 + r.2.rowBindings })
    else (false, { keys := 1, rowBindings := k.2 })

theorem compareRows_iff (xs ys : List Pair) : (compareRows xs ys).1 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareRows]
    | cons y ys =>
      simp only [compareRows, compareKey_iff, List.cons.injEq]
      split
      · rename_i h
        simp [ih, Prod.ext h.1 h.2]
      · rename_i h
        simp [show x ≠ y from fun eq => h (by rw [eq]; simp)]

def compareSaved (full : Bool) (a b : Saved) : Bool × Work :=
  let i := compareInput a.input b.input
  if full && i.1 then
    let t := compareRows a.rows b.rows
    (t.1, { t.2 with inputBindings := i.2 })
  else (i.1, { inputBindings := i.2 })

theorem compareSaved_iff (full : Bool) (a b : Saved) :
    (compareSaved full a b).1 ↔ a = b := by
  unfold compareSaved
  dsimp only
  split
  · rename_i h
    have eq := Receipt.input_injective ((compareInput_iff _ _).mp (Bool.and_eq_true_iff.mp h).2)
    simp [eq, compareRows_iff]
  · rw [compareInput_iff]
    exact Receipt.input_injective.eq_iff

/-- Count post-admission work. The history is already committed on a
hit. The empty history gives the fresh status for a miss. -/
def classify (full : Bool) (h : Log) (e : Record Saved) (c : Cut) : Status × Work :=
  let hit := find e.key h
  match hit.1 with
  | none => ((Receipt.submitInput [] e c).status, { identities := hit.2 })
  | some old =>
    let r := compareSaved full old.payload e.payload
    (if r.1 then .replayed else .conflict, { r.2 with identities := hit.2 })

theorem classify_eq (full : Bool) (h : Log) (e : Record Saved) (c : Cut) :
    (classify full h e c).1 = (submit h e c).status := by
  simp only [classify, find_eq, Receipt.submitInput_eq, submit]
  cases ht : lookup e.key h with
  | none => cases c <;> rfl
  | some old =>
    have k := (lookup_some ht).2
    have same : old.payload = e.payload ↔ old = e := by
      cases old
      cases e
      simp [Record.key] at k
      simp [k]
    simp [compareSaved_iff, same]

def profile (full : Bool) (h : Log) (q : Record Program) (w : Packet) (c : Cut) :
    Decision × Work :=
  match checker.check q w with
  | .error reason => (.refused reason, {})
  | .ok e =>
    let r := classify full h e c
    (.submitted r.1, r.2)

theorem profile_eq (full : Bool) (h : Log) (q : Record Program) (w : Packet) (c : Cut) :
    (profile full h q w c).1 = (publish h q w c).1 := by
  rw [publish_eq, profile, deliver]
  cases checker.check q w <;> simp only [classify_eq]

structure ReadWork where
  identities : Nat := 0
  lowerings : Nat := 0
  lines : Nat := 0
  issues : Nat := 0
  deriving Repr, DecidableEq

def profileRead (h : Log) (k : Nat × Nat) :=
  let hit := find k h
  match hit.1 with
  | none => (none, { identities := hit.2 : ReadWork })
  | some e =>
    let r := report e.payload.input (blocks e.payload)
    (some r, ReadWork.mk hit.2 e.payload.rows.length e.payload.input.lines.length r.2.length)

theorem profileRead_eq (h : Log) (k : Nat × Nat) : (profileRead h k).1 = replay h k := by
  rw [← read_eq]
  simp only [profileRead, find_eq, read]
  cases lookup k h <;> rfl

end StyleRepair.Publication.Exact
