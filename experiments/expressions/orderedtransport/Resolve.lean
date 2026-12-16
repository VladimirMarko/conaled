import Route

namespace Passage

/-- The file either transports once or calls an earlier two-step definition. -/
inductive Action (L : Type) where
  | single (a : L)
  | via (name : String) (a b : L)
  deriving DecidableEq, Repr

variable {L P : Type}

def Action.labels : Action L → List L
  | .single a => [a]
  | .via _ a b => [a, b]

def Action.available (scope : List String) : Action L → Bool
  | .single _ => true
  | .via name _ _ => decide (name ∈ scope)

structure Line (P L : Type) where
  action : Action L
  endpoint : Option P
  deriving Repr

namespace Chart
variable (c : Chart P L) (scope : List String)

inductive Reads : P → List (Line P L) → P → Prop where
  | stop (i : P) : Reads i [] i
  | step {i k j : P} {line : Line P L} {rest : List (Line P L)} :
    line.action.available scope →
    c.Connects i line.action.labels k →
    (line.endpoint = none ∨ line.endpoint = some k) →
    Reads k rest j → Reads i (line :: rest) j

variable {i k j : P} {line : Line P L} {rest : List (Line P L)}

theorem reads_cons : c.Reads scope i (line :: rest) j ↔
    line.action.available scope ∧ ∃ k, c.Connects i line.action.labels k ∧
      (line.endpoint = none ∨ line.endpoint = some k) ∧ c.Reads scope k rest j := by
  constructor
  · intro h
    cases h with | step ha hc he hr => exact ⟨ha, _, hc, he, hr⟩
  · rintro ⟨ha, _, hc, he, hr⟩
    exact .step ha hc he hr

theorem Connects.append {c : Chart P L} {w z : List L}
    (h : c.Connects i w k) (r : c.Connects k z j) :
    c.Connects i (w ++ z) j := by
  induction h with
  | nil => exact r
  | cons _ ih => exact .cons (ih r)

theorem Reads.flatten {c : Chart P L} {scope : List String} (h : c.Reads scope i rest j) :
    c.Connects i (rest.flatMap fun l => l.action.labels) j := by
  induction h with
  | stop => exact .nil _
  | step _ hc _ _ ih => exact hc.append ih

theorem Reads.append {c : Chart P L} {scope : List String} {after : List (Line P L)}
    (h : c.Reads scope i rest k) (r : c.Reads scope k after j) :
    c.Reads scope i (rest ++ after) j := by
  induction h with
  | stop => exact r
  | step ha hc he _ ih => exact .step ha hc he (ih r)

def resolve [DecidableEq P] (start : P) : List (Line P L) → Option P
  | [] => some start
  | l :: ls => do
    guard (l.action.available scope)
    let target ← c.finish start l.action.labels
    guard (l.endpoint = none ∨ l.endpoint = some target)
    resolve target ls

theorem resolve_iff [DecidableEq P] :
    c.resolve scope i rest = some j ↔ c.Reads scope i rest j := by
  induction rest generalizing i with
  | nil =>
    simp only [resolve, Option.some.injEq]
    constructor
    · rintro rfl
      exact .stop _
    · intro h
      cases h
      rfl
  | cons l ls ih =>
    rw [resolve, reads_cons]
    simp only [← finish_iff, ← ih]
    cases c.finish i l.action.labels with
    | none => cases l.action.available scope <;> simp [guard]
    | some a =>
      by_cases ok : l.action.available scope = true
      · by_cases e : l.endpoint = none ∨ l.endpoint = some a <;> simp [guard, ok, e]
      · simp [guard, ok]
end Chart
end Passage
