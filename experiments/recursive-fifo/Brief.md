# Two representations of a recursive work queue

Freeze for #1468 at conaled 1da217841f9b6f1115e5a2ea6e5442fd798b9b2f.
One fresh independent agent per arm. Direct uses PartialLoop.Body,
cuts and transport. Named uses the unchanged #1462 Forms.Loop and Loop.move.
Use the supplied QueueInput.lean in both. The logical tick includes the
whole queue operation. No performance or unconditional termination claim.

## Identical contract

* For any Policy p, the reference state is a list and earned charge.
  Return that charge at empty. Otherwise remove the oldest x, add x to
  earned charge and append y to the tail if p x = some y.
* Packed holds a valid symmetric queue and a credit. Return the credit
  at empty. Otherwise pop x and perform the same conditional insertion
  with push. Add only the inserted value to credit, zero if absent.
  Use peek, pop and push directly. No decoding, view, list conversion
  or summation inside packed execution. The total policy is a parameter.
* Expose plain (p : Policy) : PartialLoop.Body Raw Int Raw and
  packed (p : Policy) : PartialLoop.Body Packed Int Packed. In Named
  these must be the .body projections of executable Loop records.
* Prove sessions (p : Policy) (ns : List Nat) (s : Packed) with conclusion
  written below, including arbitrary starts, zero cuts and residuals.

~~~lean
ns.foldl (fun z n => run (plain p) n z) (.inr (decode s)) =
  Sum.map id decode (run (packed p) ns.sum (.inr s))
~~~

* Prove equivalence of membership for every answer in the two selected
  least meanings using PartialLoop.adequate. Prove start decodes to
  the given list and charge. Use the general result on special with
  [2,5] and charge 0. Check the projected packed residual after one
  tick ([5,3],2) and delivery of 10 after four ticks across cuts.
* Show on a concrete state why omitting the inserted credit breaks the
  square. Prove for every budget that the policy fun x => some x
  with singleton [0] and charge 0 stays suspended on the reference
  side. Connect it to packed non-delivery using your general result.

## Procedure and scoring

Only use your own folder, supplied sources, ordinary Lean knowledge and
./check for Lean. No outside search, other solutions, delegation, hints,
option changes, proof holes, native decision, unsafe code or postulates.
No access to the other arm. Access restrictions are by instruction.
Write Direct.lean or Named.lean as assigned with matching namespace.
Import QueueInput, additionally Forms for Named. No other imports.
Use at most eight ./check invocations including probes. Each saves
source, compiler output and status. Stop at first complete passing attempt
or exhaustion. Save the last submission unchanged. Record difficulties,
assistance, assumptions, proof work and incomplete items in notes.md.

Assess kernel checking, substantive statement review, failed attempts,
nonblank caller lines including examples and shared preparation separately.
An easier statement is a miss. Favor a form for this task only on evidence
of disappearing caller obligations with full semantic coverage. A single
pair cannot establish general ease of use. The evaluator independently
checks delivered results and residuals against a reference after submission.
