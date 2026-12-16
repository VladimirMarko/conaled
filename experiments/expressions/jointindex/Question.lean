import ChoiceReport

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm

structure Question where
  initial : Sample Bool
  other : Sample Bool

def Question.Solves (q : Question) (t : IndexTerm Bool) :=
  q.initial.Accepts t ∧ q.other.Accepts t ∧ Productive t

abbrev Question.report (q : Question) := inspect q.initial [q.other]

theorem Question.answer (q : Question) (k : IndexTerm Bool)
    (h : q.report = .determined k) :
    ∀ u, q.Solves u ↔ u = k := by
  have d := distinct (vs := [false,true]) (by decide) q.initial [q.other]
  have p := classify_spec _ d
  unfold Question.report inspect at h
  rw [h] at p
  intro u
  have b : u.base ∈ [false,true] := by cases u.base <;> simp
  simpa [candidates_iff, b,
    and_assoc, Solves] using p u

def display : IndexTerm Bool → String
  | .var false => "x"
  | .var true => "y"
  | .successor t => "S(" ++ display t ++ ")"
  | .double t => "D(" ++ display t ++ ")"

def describe : Result Bool → String
  | .incompatible => "no common syntax"
  | .unavailable => "no uniform payload"
  | .determined t => "unique " ++ display t
  | .ambiguous t u => "ambiguous " ++ display t ++ " or " ++ display u

end SquareKit.PendingIndex
