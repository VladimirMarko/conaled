import Certificate
import Context
import Remember

namespace PolicySearch
open SquareKit.FiniteGeneration

variable {I X : Type} (a : Monitor I X) [Fintype I] [DecidableEq X] [Fintype X]

def report (is : Enumeration I) (xs : Enumeration X) :=
  let cert := certificate a is xs
  (Fintype.card X,(table a).card,match cert with
    | .inl s => (accepts a s,none)
    | .inr w => (a.answer w,some w))

/-- With no witness the displayed flag must pass and every word passes.
Otherwise the displayed word actually fails the monitor. -/
theorem report_ok (is : Enumeration I) (xs : Enumeration X) :
    match (report a is xs).2.2 with
    | (ok, none) => ok = true ∧ ∀ w, a.answer w = true
    | (ok, some w) => ok = false ∧ a.answer w = false := by
  have h := certified a is xs
  unfold report
  cases e : certificate a is xs with
  | inl s =>
    rw [e] at h
    exact ⟨h, safe a s h⟩
  | inr w =>
    rw [e] at h
    exact ⟨h,h⟩

#eval report (joint zeros pulse sticky) bits
  (UnaryBody.product bits (UnaryBody.product phases phases))
#eval report (joint gate pulse sticky) bits
  (UnaryBody.product masks (UnaryBody.product phases phases))
#eval report (joint zeros pulse flipped) bits
  (UnaryBody.product bits (UnaryBody.product phases phases))

end PolicySearch
