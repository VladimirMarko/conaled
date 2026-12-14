# Sharing a checked source across comparisons

The expensive part of these [finite comparisons](factoring.md) was
recovering rows of tokens from the source string during kernel checking.
For [#940](https://github.com/VladimirMarko/conaled/issues/940), save
the rows and prove their agreement with the file once when checking
several claims. Keep direct replay for a single check. Construct a
typed book separately when a client also wants to inspect or reuse its
models and programs.

## Replay

Run from the repository root. The absolute input filenames give Lean
a parent directory for `include_str`. The temporary module directory
holds only this run's outputs.

```bash
lake build Examples.CheckedSource
lake env bash <<'SH'
set -eu
out=$(mktemp -d)
echo "$out"
export LEAN_PATH="$out:$LEAN_PATH"
src="$PWD/experiments/theory-files"
for name in TokenRows Reuse Altered; do
  lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0 \
    -R "$src" -o "$out/$name.olean" "$src/$name.lean" >"$out/$name.log" 2>&1
  grep '^type checking took' "$out/$name.log"
done
wc -c "$out"/*.olean
SH
```

## What a proof may reuse

[TokenRows](../../../experiments/theory-files/TokenRows.lean) stores
literal rows from three ASCII fixtures. A script split the nonempty lines
on whitespace and printed nested string arrays. The script need not
implement the language's whitespace rules correctly. Each theorem checks
the literal against `rows` on the full original text. Two texts with the
same rows still need their own evidence. A change to a token invalidates
that agreement.

[FileEvidence](../../../Examples/CheckedSource.lean) checks the following
equivalences.

* `of_rows` runs the rest of the reader over these rows. [The reader](../../../Examples/TheorySource.lean)
  now names that step `parseRows`. Parsing a string still applies it to
  exactly the original tokenization.
* `of_book` reuses a specified typed book after checking parsing and
  elaboration. `of_query` additionally requires the exact route and
  program to resolve to the supplied query. It exposes the original
  requirements, so clients can prove primitive laws and range bounds
  separately.
* `Comparison.checkRows_iff` uses the same token equality for the
  [different-carrier reader](../../../Examples/RelationSource.lean).
  Its result retains both input pairs and the claim as well as the
  original file, route and program.

[Reuse](../../../experiments/theory-files/Reuse.lean) proves the same
`Certified rowsFile "pass" "client"` four ways. The full book is a
handwritten second description, including the two-variable substitution.
Its equality to the reader result is checked by reduction. Changing the
program to `prior` or the route to `fail` makes certification impossible.
The [edits](../../../experiments/theory-files/Altered.lean) also show
that the corresponding lookups cannot return the old query.

The limit edit from 3 to 1 invalidates the row evidence yet leaves the
selected program valid on every remaining input. Changing the first table
entry invalidates both the old rows and the comparison itself. Each
conclusion has a new checked source link. In the sparse file a shadowed
binding succeeds on A–B–A and fails certification on A–D–A. Both routes
have identical endpoints. With different carriers one set of rows
serves both the positive path and a blocked sample with a different
right input. The middle bound still matters.

## Costs and decision

One run with Lean 4.35.0, one worker and built imports gave the following
dominant type checking events in declaration order. These include kernel
work and omit import costs. Small auxiliary events, elaboration and
allocation are additional. These are individual observations.

| File and task | Time |
|---|---:|
| Token rows for rows / sparse / paths | 3.52 / 6.93 / 4.97 s |
| Direct rows comparison including the source | 3.52 s |
| Same comparison from checked rows | 93.1 ms |
| Validate explicit book against those rows | 60 ms |
| Same comparison from validated book | 34 ms |
| Resolve explicit query / primitive laws / two endpoint ranges | 6.56 / 10.4 / 27.8 ms |
| Reject different program / different route from the book | 25.7 / 8.12 ms |
| Sparse success / broken middle from checked rows | 121 / 81.1 ms |
| Matrix success / blocked from checked rows | 106 / 63.4 ms |

The token route first pays 3.52 s plus 93 ms. Two similar checks at
those rates would take about 3.71 s against 7.04 s for two direct proofs.
[Repeated direct replay](factoring.md) showed similar costs on this
file. Resolving and storing an explicit book buys little for a single
query. The separate query checks can cost more than the combined check.
Kernel conversion can dominate if the source is unfolded again during
transport. See the [conversion case](../dependent-elaboration-cases.md#reusing-checked-token-rows-940).

The three modules took respectively 2,951, 3,265 and 2,160 source bytes
and 425,112, 199,608 and 70,240 bytes of compiled Lean modules in this
run. Those totals include equality evidence, controls and module
overhead. Most retained source in the first module duplicates the file
tokens. The caller still pays for generating them and rerunning the
initial check after edits. The examples group three files to exercise
both readers. For one file retain only that file's rows. There is no
persistent cache or additional authority for a previous successful run.

The [prepared input experiment](prepared.md) supplies the same row
theorem by checking lines separately. It tests the original comparison
and an invalid selection with a fresh read of the whole input.
