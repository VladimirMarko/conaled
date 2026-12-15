import Reference
import Examples.ProjectEntry

namespace PostcardReference
open SingleDraw SquareKit.Author

/-- A selected implementation must return the reference packet on every
request. A statement just about the rendered word would lose the tape. -/
theorem entry_eq (e : AuthorProject.Entry Request Reply) (spec : Word → Word → Command)
    (agrees : ∀ r, matchesInput (spec r.left r.right) r (e.execute r))
    (h : ∀ x y t, spec x y t = expected x y t) (r : Request) :
    e.execute r = reply r := by
  have step := agrees r
  unfold matchesInput at step
  rw [h] at step
  exact step.trans (reply_matches r).symm

def sample : List Request :=
  [visible, privateProbe, ⟨[],[],[true,false,true]⟩, ⟨[true],[false],[true,false]⟩]

#eval sample.map fun r => display (reply r)

end PostcardReference
