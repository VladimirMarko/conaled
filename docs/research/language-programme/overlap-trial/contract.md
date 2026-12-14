# Contract assessment for #931

Retain overlap as an optional way to explain individual edges. Keep matrices
and the existing route checker. Fix the table-name collision below before
inviting matrix users to switch a single edge. The strongest reason to keep
the pilot is that replay detects a changed explanation even when the relation
is unchanged, while still requiring both operation laws on a successful path.

## What survives expansion

In `Examples/OverlapGrid.lean`, `Groups.cell` and `edge_iff` identify a one
in a correctly dimensioned grid with existence of a shared label.
`shares_iff` recovers any decidable finite relation using one label per left
value. This recovers the pairs. Many lists of reasons produce the same
pairs, so a matrix alone cannot recover the author's choices.

`Examples/OverlapSource.lean` checks more than the total cell count.
`Certificate.source` requires the expanded rows to match, and every group
block to resolve as a direct comparison with both named endpoints, both
lengths and the computed grid. Resolution uses the requested program and a
zero sample, which tests lookup and carrier membership, without requiring
zero to be legal. `Certificate.result` checks the requested matrix query.
A mixed file can select a matrix-only route. The theorem itself does not
even require a group block, though the CLI does. An application wanting a
particular label on the selected route must identify the corresponding
block and show membership on both sides. The certificate supplies no
selected label or law transporting labels through an operation.

## A separating example

Save this as `case.groups` and use the following commands in the project
shell with the pilot built. Use a writable directory for the files.

```text
op turn 1
models
model L 2
limit 2 2
turn 1 0
model M 2
limit 0 2
turn 0 1
model R 2
limit 2 2
turn 0 1
groups lm L M a b:c / a:b a:c
groups mr M R d e / d e
via p lm mr
program go
return turn:v
```

```sh
run_overlap() { lake env lean --run scripts/Overlap.lean "$@"; }
run_overlap case.groups expand go > case.relations
run_overlap case.groups emit case.relations p go 0 0 1 0 > Pass.lean
run_overlap case.groups emit case.relations p go 0 0 0 0 > Block.lean
lake env lean -EhasSorry Pass.lean
lake env lean -EhasSorry Block.lean
```

Both proofs replayed. The grids are `1 1 1 1` and `1 0 0 1`.
On the first edge, both (0,0) and (0,1) share only a. Their images
under turn share only b and only c respectively. Even a single output
label depending just on the input label and operation is impossible here.
This follows by inspecting the example. The positive proof checks
`(.success 1 0)`, which allows this change of reason.

The second edge forces the middle state and choice to be the right inputs.
State 1 admits choice 0. State 0 excludes it, giving `.blocked` even
though the endpoint relation is universal. By `Query.Checks` and
`Query.Meaning` in `Examples/RelationReplay.lean`, success gives open
preservation for all programs and preservation of admission for the selected
program on all admitted inputs. It checks closure at all three sites,
but does not imply universal transport of legality. The blocked claim
checks legal endpoints, related coordinates and failure of connection.
It makes no positive operation claim. `Path.Bridge.results` in
`Examples/TheoryRelations.lean` can follow any supplied legal witness.
Replay does not select a particular middle trace.

I also ran these independent variations from the original file.

- Replace just M's table with `turn 0 0`. Expand again and request the
  positive sample. Emission reported no supported claim. Running
  `scripts/Relations.lean case.relations check p go 0 0 1 0` via Lean
  reported the second edge failing at `1 ~ 1: 0 !~ 1`. The first edge,
  all ranges, admission and the sampled answer still passed. Keep the
  separate checks even when the endpoint relation looks sufficient.
- Replace the memberships of lm with `a / a a a a`. The same four cells
  would result, yet expansion rejected the shape with
  `lm: expected 2 left and 2 right sets`.
- Append a blank line. The old positive proof replayed. Rename c to d on
  both sides of lm. The pilot's `diff` reported no changed cells and the
  old proof failed at `rows src = rs`. The generated file uses
  `include_str` for both files and pins token rows, so whitespace ignored
  by `TheorySource.rows` can change the text indexed by the theorem on
  re-elaboration. The original matrix emitter embeds a fixed string and
  checks equality with the file. Use that pattern if exact text stability
  is required. Neither theorem attests the filesystem.

## Compatibility and next test

In both the example and its expansion change the declaration to
`op groups 2`, L's table to `groups 1 1 0 0`, the other two tables to
`groups 0 0 1 1`, and the return line to `return groups:v:v`. The matrix
command above passed. The pilot rejected expansion with
`expected one / between the two lists`. The pattern in `Overlap.expand`
takes any row beginning with `groups` and at least three more words.
The original matrix tool is unaffected. The conflict arises when adopting
the extra syntax alongside an existing legal operation name.

The smallest regression is to rerun this binary variant and require
expansion to the edited matrix rows and successful replay. Recognizing
group declarations only where declarations are expected would preserve
existing operation names. A narrower fix could pass through numeric table
rows, since a legal comparison name must be an identifier. Retain a
malformed declaration test for missing slashes. For clients who want
checked explanations, next try checking a requested label against both
memberships for a particular pair, with b accepted and c rejected for
lm (1,0). This needs no uniform label transport assumption.

I inspected the five frozen pilot files at `d0e6ac7b` against base
`718749a2`, the comparison guide, reader, laws and replay code. Prior
exposure included the shared brief and inherited coordination messages.
I had no role in the pilot and saw no other lens reports. I ran the quick
index check and the probes above using existing builds with Lean 4.35.0.
An initial substitution accidentally changed the return keyword and was
corrected before comparing the binary inputs. No full build, proof audit,
author productivity measurement or proposed repair was attempted.
