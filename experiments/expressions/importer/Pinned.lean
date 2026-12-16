import Ordered

namespace Installation.Ordered
open Applications.Selection.CoordinateQueries

variable {n : Nat} {root : Fin n}

/-- One coherent generation. A known absence also has a ticket. -/
abbrev Pins (n : Nat) := Fin (n+n) → Option Nat

def view (store : Nat → Cell n) (pins : Pins n) : Evidence n :=
  fun i => (pins i).map store

/-- A retained value belongs to one completed run in the same immutable arena. -/
structure Entry (store : Nat → Cell n) (root : Fin n) where
  source : Pins n
  keys : List (Fin (n+n))
  result : Output n
  valid : ∃ budget trace, load root (view store source) budget = some (trace,some result) ∧
    keys = trace.map Prod.fst

namespace Entry
variable {store : Nat → Cell n}

def check (e : Entry store root) (now : Pins n) : Bool :=
  e.keys.all fun i => match now i with
    | none => false
    | some j => decide (e.source i = some j)

theorem pinned (e : Entry store root) (now : Pins n) (accepted : e.check now = true) :
    ∃ trace, load root (view store now) (e.keys.length + 1) = some (trace,some e.result) ∧
      trace.map Prod.fst = e.keys := by
  obtain ⟨k,t,built,eq⟩ := e.valid
  refine ⟨t, reuse root built ?_ (by simp [eq]),eq.symm⟩
  have run := covered (x := fun i => (view store e.source i).getD none) built (by
    intro i a h
    simp [h])
  simp only [check,List.all_eq_true] at accepted
  simp only [agrees,List.all_eq_true,decide_eq_true_eq]
  rintro ⟨i,a⟩ ha
  specialize accepted i (by rw [eq]; exact List.mem_map_of_mem ha)
  rw [run.answers i a ha]
  cases h : now i with
  | none => simp [h] at accepted
  | some j =>
    simp [h] at accepted
    simp [view,h,accepted]
end Entry

end Installation.Ordered
