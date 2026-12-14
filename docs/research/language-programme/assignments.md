# Two proof choices for one map across three clients

Two interpretations can agree on every operation and differ on the
proofs used to transport laws. **Let an author supply proof choices
separately, then check the complete pairing.** This trial found a case
where even a proof unused by the selected derivation needs repair.
It also found that directly applying a Lean function costs less setup
than adding a typed expression layer for this one operation.

## Three clients of one mapping

Use the [earlier source](../../../experiments/interpretations/sharing/source.rows),
[first maps](../../../experiments/interpretations/sharing/routes.rows),
[shared G](../../../experiments/interpretations/sharing/target.rows)
and [models](../../../experiments/interpretations/sharing/models.rows)
unchanged. [One additional file](../../../experiments/interpretations/sharing/alternate.rows)
adds a second assignment for G and a third client. The program
`move` returns `step x`. The law `goal` uses involution and
a fixed point. These are independent requests. Checking the law
does not require all three programs to agree.

| Client | First map | Citation for spinBack in G | Used target laws | Outputs for x = 0, 1, 2 |
|---|---|---|---|---|
| forward | F | flipped | flipBack, stopped | 0, 2, 1 |
| reverse | B | flipped | fixedBack, stopped | 0, 1, 2 |
| third | F | alternate | alternate, stopped | 0, 2, 1 |

Each output holds for all three values of the other input. The
[client checks](../../../experiments/interpretations/sharing/Clients.lean)
fix every second-stage citation, the target leaves and all 27 output
cells. `flipped` reverses the target axiom `flipBack`.
`alternate` names a separate axiom in the desired orientation.
The reverse client uses `twiceBack` rather than `spinBack` in
the middle theory, yet must supply both proofs.

## What the types can enforce

The [adapter](../../../Examples/AssignmentPlan.lean) indexes image
references by two stages and assignment references by an image.
The [expression program](../../../experiments/interpretations/sharing/choice.forms)
uses only `Small`. Its first function fixes the endpoints, both maps,
a first assignment and a runner. It returns a function of the remaining
assignment. The second function applies the two routes at the three
chosen assignments and passes the results to a supplied constructor.

The Lean caller picks the carrier of each parameter and the operation
for building and checking a route. No string syntax or path operation
was added to the translator. The direct Lean definition partially
applies `staged`. Theorems `direct_eq` and `layout` check definitional
agreement with the authored application. Supplying G as the first
map or the backward assignment at F fails type checking.

The indices constrain how references fit together. A client can still
write a misleading key. `mistagged` constructs an assignment at F
naming B's proof rows. Selection succeeds and the report rejects the
assignment. The public row reader checks the assembled program.
The adapter also restores the operation and image boundaries of
[structured paths](shared.md) via a fresh book. It requires distinct
stage, arrow, query and model names. The query path is a new label in
this book. It does not authenticate a route of that name in the file.

The standalone client uses the tokenization proof from row replay.
It proves that each typed plan produces the same report as the
separately selected file route after shortening the ten fragment
names to the five stage and arrow names of a structured path. All
assignment rows, including their proof names, remain in the comparison.
`sound` connects this success to reading the files, running the plan
and [the guarantee](../../../Examples/SharedPaths.lean) for compiled
execution, model satisfaction and proof transport. The claim is about
the emitted functions in Lean. [Independent checking](binding.md)
of the expression translator covers a different fragment.

## Edits and repairs

The [regressions](../../../scripts/test-shared.py) keep all three
requests live.

* Rename `flipped` to `renamed`. Before updating the citation,
  reverse fails on the stale name while third still succeeds.
  Repairing the one send changes two reports and preserves every
  selected leaf and output.
* Add `let unused start` before the source return. The two F routes
  now display a let around flip, with the free input one slot farther
  away. All results and target leaves remain unchanged.
* Change the one G image of spin from flip to fixed. The images of the
  middle law `spinBack` now use fixed. Both assignments for this law
  fail. Even reverse fails because the transfer requires a choice for
  **every** middle axiom. Sending `spinBack` to `fixedBack` in
  `gProof` repairs forward and reverse. Third fails until the send
  in `gAlt` is also changed. No other sends need repair. All
  three then use fixedBack and stopped and return the identity grid.
* Change just the test table for flip to the identity, retaining the
  original maps. All outputs now coincide. Both proofs of spinBack
  remain valid and their selected leaves remain different.

The generated proof includes exact file strings through the line
witnesses. Editing the unused simple model invalidates the old input
proof. Regeneration checks the new files and yields identical query
and report declarations for all three requests. This is a concrete
invariance result. Reusing a proof after arbitrary edits requires
evidence for the current input. In particular, a dependency list
restricted to the final target leaves would miss the reverse failure
above.

## Effort and replay costs

Adding the third route to the raw files took ten lines, 157 bytes.
It repeats five syntax part names, four old proof part names and
two of three sends. No operation image is copied. Under the typed
arrangement the two uses of the forward plan share its arguments.
Adding the alternative still requires choosing its proof rows. The
author can apply `forward` to `alternate` at the use site.

The adapter is 31 Lean lines. The typed program adds 23 source lines,
805 bytes, and emits 16 lines, 3,360 bytes. The combined caller
and checks take 95 Lean lines. The direct route definition needs
only a signature and one partial application of the same adapter.
The expression version buys a reusable definition inside the source
language, with no extra automation demonstrated here.

One local warm run used the project shell, Lean 4.35.0 and one job
per standalone Lean check. Row emission took 1.56 s. Replaying its
204 lines took 14.65 s. Expression emission took 0.02 s and checking
the resulting declarations took 1.46 s. The adapter took 1.52 s and
the combined caller 4.17 s. This was a private rehearsal with the
adapter as a local import, absolute input paths, prebuilt dependencies
and concurrent validation. Timings include process startup. The typed
comparison also consumes the row replay, so the two timings do not
measure independent alternatives for the entire task. These are
implementer measurements, without a new independent author trial.

## Replay

The commands use [inline exact text](input-cost.md). Use `emit` in
place of `inline` to reproduce the original line proof.

From the project shell run

```bash
set -eu
lake build Examples.AssignmentPlan Examples.ExpressionLibrary Examples.ReplayText Examples.CharacterSource
python3 scripts/test-shared.py
d=experiments/interpretations/sharing
out=$(mktemp -d)
lake env lean --run scripts/Shared.lean "$d"/{source,routes,target,models,alternate}.rows -- inline \
  forward move goal test flipBack:stopped 0:0:0:2:2:2:1:1:1 \
  reverse move goal test fixedBack:stopped 0:0:0:1:1:1:2:2:2 \
  third move goal test alternate:stopped 0:0:0:2:2:2:1:1:1 >"$out/Rows.lean"
python3 scripts/forms.py emit "$d/choice.forms" >"$out/Choice.lean"
python3 scripts/forms.py replay "$d/choice.forms" "$out/Choice.lean" --explicit
cp "$d/Clients.lean" "$out/"
lake env bash -c '
  set -eu
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for n in Rows Choice Clients; do
    lean -EhasSorry -j1 -o "$n.olean" "./$n.lean"
  done
' _ "$out"
```
