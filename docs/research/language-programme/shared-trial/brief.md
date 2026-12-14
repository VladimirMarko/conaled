# How should an author share interpreted programs?

Should #900 retain a structured notation for two successive maps,
assemble ordinary named row fragments, or instead invest in library
definitions? Make it possible to share a suffix and inspect the proofs
and outputs used on each route. Keep open what the core needs to know.
The user values author control, reusable mathematics, visible derivations
and a minimal semantics. Syntax and implementation are experimental.

Use the uncommitted trial snapshot `ddf903cab141cfaa151011494abd8cef417e51de` on
edebe2a93320717c615344572dc083bb5bfcc2b7. It includes
Examples/{InterpretationFile,SharedPaths,SharedReplay}.lean,
scripts/Shared.lean and experiments/interpretations/sharing.
Compare spin.maps and spin.proofs in the parent of sharing as needed.
A private prototype replayed two selected transfers. The original
reader takes two equally sized models. This new reader selects a
single named model. One interface names theories and arrows in order,
the other names the syntax and proofs separately. They share the
same checker after selection. How much does either help an author?

## Running the trial

Use your assigned extension and private output directory. From the
repository root in the project environment, use existing builds only.

```bash
base=experiments/interpretations/sharing
shared_trial() {
  lake env lean --run scripts/Shared.lean "$out"/{source,target,routes,models}."$ext" -- "$@"
}
cp "$base"/*."$ext" "$out/"
shared_trial show forward move goal test
shared_trial show reverse move goal test
```

For `expect` and `emit`, give one or more groups of six words.
Each contains the four arguments after `show`, a colon-separated list
of expected target leaves and a colon-separated list of expected
outputs with the second input varying fastest. Redirect `emit` to
a Lean file and run `lake env lean -EhasSorry -j1 "$out/Trial.lean"`.
Keep each source file small. A prototype single file of 1575 bytes
timed out during proof checking. No changes to resource limits.

## Three independent questions

* Structured author (paths). Do endpoint and proof grouping help
  when adapting both uses of a common suffix?
* Fragment author (rows). How much flexibility and bookkeeping does
  explicit assembly require for the same change?
* Contract. Test what the reader and evidence actually establish about
  names, endpoints, proof use, invalidation and comparison. Probe at
  least one adversarial case, using either or both interfaces. Which
  obligations belong in the library? Could direct application suffice?

Each author uses only the assigned format. Before editing, state a
prediction. Replace the models with one new two-element model in which
the two routes differ at input (0,0). Check both requests together
and replay. Next change the proof used for spinBack in the shared
suffix to the other suitable existing target proof. Try the old
expectations and repair them. Keep the program and goal unchanged.
Record source edits, expectations, bytes, commands, failed attempts,
diagnostics, new host code, replay and timing separately. Preserve
the inputs, commands and outputs in the assigned directory.

Work independently. Do not read other reports, edit the checkout,
run shared builds or contact other sessions or trackers. Save a concise
initial report.md in your assigned directory for publication. Include
a recommendation, strongest reason to keep the design, shortcomings,
smallest alternative and discriminating next test. Give reproducible
observations, prior exposure, limits and relevant source locations.
Separate checked results from proposals. Use primary sources for any
external claims. Readers will have the snapshot contents but no scratch
files. This is a design investigation, separate from acceptance review.
