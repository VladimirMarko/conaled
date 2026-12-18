import Bridge

namespace Surfaces

def edited : Step := fun s x => (s, x.elim (· == s) (· ^^ s))

theorem separates : original false (.inr false) ≠ edited false (.inr false) := by decide

theorem direct (s : Bool) (xs : List Input) :
    execute edited s xs = (Progress.Feedback.run edited s xs).1 ++
      [(Progress.Feedback.run edited s xs).2] := flattened edited edited rfl s xs

end Surfaces
