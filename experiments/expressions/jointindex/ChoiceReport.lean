import Signals

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm

inductive Result (V : Type) where
  | incompatible
  | unavailable
  | determined (term : IndexTerm V)
  | ambiguous (first second : IndexTerm V)

def classify (ts : List (IndexTerm V)) : Result V :=
  match ts.filter ready with
  | [] => if ts.isEmpty then .incompatible else .unavailable
  | [t] => .determined t
  | t :: u :: _ => .ambiguous t u

def inspect (s : Sample Bool) (ss : List (Sample Bool)) :=
  classify (candidates [false, true] s ss)

theorem classify_spec (ts : List (IndexTerm V)) (h : ts.Nodup) :
    match classify ts with
    | .incompatible => ts = []
    | .unavailable => ts ≠ [] ∧ ∀ t ∈ ts, ¬ Productive t
    | .determined t => ∀ u, (u ∈ ts ∧ Productive u) ↔ u = t
    | .ambiguous t u => t ≠ u ∧ t ∈ ts ∧ Productive t ∧ u ∈ ts ∧ Productive u := by
  have hf : ∀ u, u ∈ ts.filter ready ↔ u ∈ ts ∧ Productive u := by
    intro u
    rw [List.mem_filter, ready_iff]
  have hn := h.filter ready
  unfold classify
  cases e : ts.filter ready with
  | nil =>
    rw [e] at hf
    cases ts with
    | nil => rfl
    | cons a as =>
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      exact fun t ht p => List.not_mem_nil ((hf t).mpr ⟨ht,p⟩)
  | cons t xs =>
    rw [e] at hn hf
    cases xs with
    | nil => exact fun u => (hf u).symm.trans List.mem_singleton
    | cons u us =>
      have ht := (hf t).mp (by simp)
      have hu := (hf u).mp (by simp)
      exact ⟨fun htu => (List.nodup_cons.mp hn).1 (by simp [htu]), ht.1, ht.2, hu⟩

end SquareKit.PendingIndex
