# What survives replay?

**Keep forms as an experiment in authoring Lean. Use ordinary Lean over
the same exports as the baseline for new proofs.** The strongest reason
to retain forms is the combination of a small vocabulary, early scope
errors, inspectable declarations and exact detection of stale output.
A user can write a function, refer to it in a theorem and check a closed
inequality without building proof syntax by hand. The main risk is
mistaking the visible vocabulary for all operations used by the proof.

## Checked observations

* A nested function returning its outer argument passed, including a
  proof that applying it to low and high yields low. Shadowing the
  argument, using a parameter in the next declaration and referring
  forward each failed before Lean. A function and its own argument
  can both be named `echo`. It elaborates as identity. This fits
  nonrecursive scope since the definition enters the environment only
  after its body (scripts/forms.py lines 32–69, 87–98).
* `(use Point Number low)` followed by `(def convert () Number low)`
  passed. The generated term just names low. Lean printed ↑low and
  expanded it to Fin.val with `pp.all`. The reverse function from
  Number to Point returning its argument failed. A client counting
  only names in `use` would miss the observation of a point as its
  numeric index. This matters if another model should be free to
  represent points differently. It is ordinary Lean elaboration.
* The reflexivity proof and the inequality by `compute` each reported
  only propext. The latter printed a generated proof name. Changing
  the argument of reflexivity from low to the application returning
  low preserved the statement and axiom list and passed Lean directly.
  Replay rejected that valid edit and also an extra blank line in the
  source. Unchanged replay passed. Emitting a false equality succeeded,
  but replay of its exact output failed. Lean printed a placeholder
  and sorryAx during error recovery. Consumers must check exit status.

## Boundary and cost

In scripts/forms.py lines 74–125, sourceHex records every input byte.
Replay compares the entire target to fresh output and submits that
output to Lean. Success checks the generated declarations against the
current imports. No environment identity, independent source meaning
or translation theorem follows from this comparison. A systematic
emitter error could recur on replay. Printed types help review the
statement. Axiom dependencies neither identify selected proof leaves
nor enforce the repository allowlist (ADR 0010). For the latter use
the integrated audit. For proof selection compare the explicit
evidence in Examples/SharedPaths.lean and Examples/SharedReplay.lean.

Direct Lean can keep the library, explicit statements, proof terms and
kernel decision procedure. It removes the second parser and generated
file maintenance but loses the small input grammar and paired replay.
No production host changes were needed. The scope probes required
only small forms files. Resolving the coercion took one extra Lean
print command. No timing or comparative productivity claim.

**Next test.** Freeze a model interface exposing points and equality
without a numeric projection. Ask both presentations to check the same
projection-free proof at two representations and reject an attempted
conversion at the abstract interface. If the requirement is to restrict
even concrete proofs to named operations, test an independent check of
elaborated terms against that contract before adding syntax.

## Reproduction and limits

I saw the brief, coordination history and local controls, with no
prior role in this trial or exposure to peer results. Against snapshot
`f9bb8b67` I compared all three trial inputs byte for byte and used
the existing library with Lean 4.35.0. From the repository root run
`direnv exec . bash "$work/run.sh"` with work set to the probe
directory. The script records individual statuses including expected
failures. test.log and extra.log cover the two batches. These are
small examples and code inspection. I did no build, exhaustive audit,
environment mutation, independent formalization or held-out author
comparison. Model effort and resource metadata unavailable.
