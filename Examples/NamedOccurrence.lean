import Applications.Sequences.OccurrenceCompilation
import Examples.CursorLayouts

/-! Run an unchanged named FIFO term in the occurrence model. -/
namespace Examples.NamedOccurrence
open Sequences.AbstractFIFO Sequences.AbstractFIFO.Occurrence
open Sequences.Symmetric SemanticTypeExtension
open NamedCursor (Layout)
open CursorExtension (Program)

def origin (d : Semantic) := d.value[d.position.val]?

def marked (d : Semantic) := start d.value d.position.val

def load (l : Layout) (d : Semantic) : State (SymList Nat) :=
  let c := NamedCursor.load l d
  ⟨c.value, if c.position.val = size c.value then .boundary else .live c.position.val⟩

theorem load_related (l : Layout) (d : Semantic) :
    Related (representation Nat).Rel (origin d) (load l d) (marked d) := by
  have h := NamedCursor.load_related l d
  constructor
  · rw [marked, start_values]
    exact h.1
  · change Tracks _ (if (NamedCursor.load l d).position.val = size (NamedCursor.load l d).value
      then .boundary else .live (NamedCursor.load l d).position.val) _
    rw [h.2, admissible _ _ h.1]
    exact initial _ _ (Nat.le_of_lt_succ d.position.isLt)

def compiled (t : Program Nat) (l : Layout) (d : Semantic) : State (SymList Nat) :=
  execute _ (symmetric_correct Nat) admissible (origin d) t (load l d)

theorem tracks (t : Program Nat) (l : Layout) (d : Semantic) :
    Related (representation Nat).Rel (origin d) (compiled t l d) (reference t (marked d)) :=
  preserves _ (symmetric_correct Nat) admissible _ t (load_related l d)

abbrev View := List Nat × Status

def position : View → Option Nat
  | (xs,.boundary) => some xs.length
  | (_,.deleted) => none
  | (_,.live i) => some i

def observe (r : State (SymList Nat)) : View := (fromSL r.queue, r.status)

def expected (t : Program Nat) (d : Semantic) : View :=
  let m := reference t (marked d)
  (m.values, m.status)

theorem agrees (t : Program Nat) (l : Layout) (d : Semantic) :
    observe (compiled t l d) = expected t d :=
  let h := tracks t l d
  Prod.ext h.1.2 h.2.correct.symm

/-- A surviving ordinal points to the original marked occurrence,
including the exact decomposition of its tagged reference queue. -/
theorem survival (t : Program Nat) (l : Layout) (d : Semantic) (i : Nat)
    (live : (compiled t l d).status = .live i) :
    ∃ pre x post, origin d = some x ∧ i = pre.length ∧
      (reference t (marked d)).entries = plain pre ++ (x,true)::plain post ∧
      (fromSL (compiled t l d).queue)[i]? = some x ∧
      (x,pre ++ post) ∈ Sequences.Occurrences.picks (fromSL (compiled t l d).queue) := by
  have h := tracks t l d
  have ht := h.2
  rw [live] at ht
  rw [h.1.2]
  exact ht.occurrence

def both (src : List String) : Except String (View × View) :=
  (NamedCursor.parse src).map fun (d,t) =>
    (observe (compiled t .front d), observe (compiled t .back d))

theorem replay (src : List String) :
    both src = (NamedCursor.parse src).map fun (d,t) => (expected t d, expected t d) := by
  unfold both
  simp only [agrees]

end Examples.NamedOccurrence
