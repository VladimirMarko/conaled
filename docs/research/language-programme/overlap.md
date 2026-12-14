# Editing the reasons for a comparison

Use a matrix for direct control over individual pairs. Try the
overlapping-set experiment when the author already has meaningful
groups, such as studios assigned to shifts. Each group permits every
pair of its left and right members. A pair can have several reasons.
The same matrix can have very different edit behavior depending on how
the author grouped its entries.

To exclude a pair without changing either set, try the separate
[exception and label checks](exceptions.md).

## Replay

Run from the root in the project shell.

```bash
lake build Examples.OverlapSwitch Examples.ScriptReplay
overlap() { lake env lean --run scripts/Overlap.lean "$@"; }
g=experiments/theory-files/paths.groups
m=experiments/theory-files/paths.relations
out=$(mktemp -d)
overlap "$g" expand negative > "$out/grid"
overlap "$g" expect "$m" path negative 0 0 1 1 success 1 2 > "$out/Proof.lean"
lake env lean -EhasSorry "$out/Proof.lean"
python3 scripts/test-overlap.py
```

Here the [original matrix file](../../../experiments/theory-files/paths.relations)
is an independent control. For new inputs use the generated grid as
the second file. Keep both at the embedded paths for replay.

The [groups file](../../../experiments/theory-files/paths.groups)
follows the [matrix grammar](relations.md). Replace at least one direct
comparison with a line like

```text
groups direct bit shade a b / a a:b a:b b
```

After the comparison and model names, write one word per left value,
a separate slash and one word per right value in carrier order. Each
word lists identifiers separated by colons. Use `-` for the empty set.
Labels are local to the declaration. Repetitions have no effect on the
allowed pairs. Matrix rows and named compositions still work.

To see changes in **direct grouped edges**, copy the file to
`"$out/edit"`, change that line and run
`overlap "$g" diff "$out/edit" negative`. Replacing the second left
word with `-` removes (1,1), (1,2) and (1,3). Starting again and
changing only the third right word to `a` removes (1,2). Diff requires
matching group names, endpoints and sizes. It reports added and removed
cells, ignoring changes in explanations, programs, limits and other
declarations. Review these separately.

The [command](../../../scripts/Overlap.lean) takes four input numbers,
the state and choice on each side. Choose the expected claim explicitly
when checking an edit. Keep the same files and program as above.

| Route | Inputs | Expected claim | Reason |
|---|---|---|---|
| path | 0 0 1 1 | success 1 2 | both edge laws, closure and a legal joint witness |
| strict | 0 0 1 1 | counter 1 2 | admitted inputs give unrelated legal outputs |
| path | 0 0 0 1 | blocked | every middle state and choice connecting these inputs violates the limit |
| path | 0 0 3 1 | absent | at least one coordinate lacks a witness |

For exploration, replace `expect` with `emit` and omit the claim. It
tries those four kinds of answer. None is guaranteed. A proof of an
unexpected answer may confirm the very mistake the author wanted to
catch. Inspect the theorem, including the source rows and request.

## What the proof retains

[Groups.cell](../../../Examples/OverlapGrid.lean) proves the row-major
lookup rule. For a decidable relation use one label per left value,
put its own label on each left endpoint, and put all its neighbors'
labels on each right endpoint. `shares_iff` proves this construction
recovers the relation, including empty carriers. The file reader still
requires positive carrier sizes. The representation theorem concerns
finite indexed lists with one available label per left value. It does not
serialize those labels into identifiers.

[Certificate](../../../Examples/OverlapSource.lean) checks the actual
input rows against the expanded rows, including the model declarations,
limits, operation tables and programs. Each group declaration must
resolve to a direct edge with those two names, **both** endpoint
dimensions and exactly the computed grid. Looking up the edge uses the
requested program and zero coordinates to resolve types. This does not
assume that input zero is legal. `Block.Matches.iff_explains` recovers
existence of a common label from each resolved pair and conversely.

The selected matrix request is checked separately via the
[existing row theorem](../../../Examples/CheckedSource.lean). It can
use a route mixing both kinds of declaration. The alignment proposition
also applies to a file with zero groups. Only the command insists on at
least one. Replay accepts whitespace changes that leave the rows intact.
An extra redundant label changes the checked rows, so an old proof
fails even if every matrix bit is unchanged. A generated proof certifies
the declarations and the claim in its statement. The diagnostic diff
and filesystem behavior are outside it.

[Controls](../../../Examples/OverlapControls.lean) add a second label
to an already related pair. Reflection sends (0,0), sharing a and c,
to (1,2), sharing only b. The primitive law holds. The same controls
show that lifting one middle limit changes admission while the grids
are unchanged. Endpoint reasoning cannot justify dropping that limit.

## Trial and decision

Three independent assessments used the [frozen brief](overlap-trial/brief.md)
before synthesis. The hash in the brief identifies a local snapshot.
Use the published files and commands above for the revised version.
The reports preserve the initial observations. The experiment did not
establish model diversity or general author productivity.

* The [fresh author](overlap-trial/author.md) added three studio-display
  pairs with one membership. The shorter repair for a one-cell exclusion
  changed three endpoint words and lost two original explanations.
  The first attempt removed the wrong pair, yet automatic emission
  produced a valid success proof. This motivated `expect`. I reran all
  three exclusion attempts requiring `absent` for `feed clear 1 2 3 1`.
  The mistaken edit was refused and both repairs replayed.
* The [contract assessment](overlap-trial/contract.md) shows that even
  a rule assigning a new label from the old label and operation alone
  can fail. It also exposed a collision with a legal operation called
  `groups`. Numeric table rows now pass through unchanged. The binary
  variant from that report expands and replays with `success 1 0`.
* The [alternative](overlap-trial/alternative.md) checked a numerical
  rule and exception list against the grid for a four-element carrier.
  A radius change can express six edits. This depends on meaningful
  ordering and leaves the formula in Lean. Two different covers of
  that same matrix made one isolated deletion easy or impossible by
  membership removal alone.

The four grouped edges in the fixture use 28 memberships across
24 endpoint words versus 34 matrix bits. Groups add expansion and a
second input for replay. For the positive path request a pilot run
using Lean 4.35.0 with `-EhasSorry -j1` took about 7 seconds for the
original matrix proof and 12 seconds for the combined proof. The files
were 1,103 and 1,931 bytes with local absolute paths. These single
samples include startup. Resolving every group can repeat work, and
the full matrix is still checked.

Keep groups experimental. No core operation or default grammar change
is warranted. A next test is to exclude and later restore a pair
while retaining the underlying named reasons, and check a requested
reason directly. Keep this distinct from requiring operations to
transport a particular reason.
