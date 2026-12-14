import Lean
import Submitted

/-! Compare stored expressions, including binder names and annotations.
Definitional equality would identify even unrelated proofs at this type. -/
open Lean

run_cmd do
  let .thmInfo pin ← getConstInfo ``ReplayRequest.pinned | throwError "expected a pinned theorem"
  for (name, expected) in [(``Submission.original, "exact"), (``Submission.reordered, "body"),
                          (``Submission.shadow, "body"), (``Submission.changed, "statement")] do
    let .thmInfo t ← getConstInfo name | throwError "expected a theorem at {name}"
    let result :=
      if pin.levelParams != t.levelParams || !pin.type.equal t.type then "statement"
      else if !pin.value.equal t.value then "body"
      else "exact"
    if result != expected then throwError "{name}: expected {expected}, found {result}"
    logInfo m!"{name} {result}"

set_option pp.all true in
#print Submission.original
