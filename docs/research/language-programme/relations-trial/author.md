# Inventory dashboard author trial

Retain matrices for small finite comparisons and keep the route explicit. Leave surface syntax open. A binary operation made the cost of a single missing pair visible even when a selected sample looked fine.

## Task and evidence

I recorded intent before writing this file. The dashboard takes the maximum of current and previous inventory bands. On the shelf, the previous reading cannot exceed the current one. Each adjacent calibration permits i or i+1. Even separate label functions with equality could not encode unpack. Both left values share shelf band 1, so equal labels would force them to share shelf band 0 too. See theory-files.md lines 42–46 for the earlier restriction.

Save as author.relations at the root of a scratch copy of trial 2eacccae66a6988bf46b106c980615235dcc7e36.

```
op peak 2
models
model summary 2
limit 2 2
peak 0 1 1 1
model shelf 3
limit 1 2 3
peak 0 1 2 1 1 2 2 2 2
model warehouse 4
limit 4 4 4 4
peak 0 1 2 3 1 1 2 3 2 2 2 3 3 3 3 3

relate unpack summary shelf 1 1 0 0 1 1
relate expand shelf warehouse 1 1 0 0 0 1 1 0 0 0 1 1
via cascade unpack expand
relate span summary warehouse 1 1 1 0 0 1 1 1
relate gap summary warehouse 1 1 1 0 0 1 0 1

program dashboard
return peak:x:v
```

In the project shell with Examples.RelationReplay built, replace ARGS with each table row's request and replay individually.

```sh
lake env lean --run scripts/Relations.lean author.relations ARGS > Proof.lean
lake env lean -EhasSorry Proof.lean
```

| Request | Claim |
|---|---|
| emit cascade dashboard 1 0 1 2 | success 1 2 |
| emit span dashboard 1 0 1 2 | success 1 2 |
| missing cascade dashboard 0 1 0 3 | blocked |
| emit span dashboard 0 1 0 3 | success 1 3 |
| missing cascade dashboard 0 0 3 0 | absent |
| refute gap dashboard 1 0 1 2 | counter 1 2 |

By inspection span is the composite on individual bands, since two increments by zero or one give zero through two. That equality was not a replay goal. For the blocked request only shelf (0,2) connects, exceeding its bound. The direct route skips this constraint. The first success goes through (1,1). The first leg fails universal input transport, witnessed on paper by legal summary (0,1) and illegal shelf (0,1). Transport status is diagnostic, separate from the verified open-term and legal-run conclusions in Examples/RelationReplay.lean, Query.Checks and Query.Meaning.

## Author friction

Changing span to gap removes only (1,2). The state pair (1,1) and choice pair (0,2) survive, yet their coordinatewise maxima do not. With request `check gap dashboard 0 0 0 0` I observed exit 1, “peak failed”, legal route ok and “summary 0 ~ warehouse 0”. scripts/Relations.lean, laws and report, identify the operation but leave the offending tuple to the author. I had designed the failing tuple before running. An author discovering a failure from this report would still need to find it. Add the first failing primitive arguments and output pair to diagnostics, retaining the independent replay command. Test that this request yields a witness such as the one above and that invalid inputs never get advertised as legal counterexamples. Some primitive failures can occur outside legal runs.

## Effort and limits

One file draft, 29 hand-entered operation cells, 9 limits and 34 relation cells including the duplicated direct comparison. All six emissions and six Lean 4.35.0 replays passed first try under 40 seconds per process using prebuilt modules. No Lean or reader edits. The variant needed one bit changed but a second full line to keep the control in the same file. Longer flat rows may invite transcription errors. Test a larger asymmetric relation with unannounced errors and a fresh author before changing syntax.

I saw the shared brief, guide, paths.relations and local implementation before writing. I reused the example sizes and several bit patterns including the direct pair of matrices. The shelf-to-warehouse calibration, binary maximum, limits and distinguishing inputs differ. This measures adaptation with a worked example. I had no prior involvement in this design or access to other assessments. Precise host configuration and effort settings were unavailable. No independent audit, scalability benchmark or claim about general author productivity.
