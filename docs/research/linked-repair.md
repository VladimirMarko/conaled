# Move a use across a binding

The [first compiler](style-repair.md) received the entire new program.
Try sending just a revision and a command. Start at revision zero in the
following [file](../../Examples/StyleLinkedCases.lean).

```text
1
x A
x B
S
0
x C
S
```

Each region starts with a binding for x. The headers 1, 0 and - mean
blue, plain and unbound. The remaining records use the earlier stamp
language. The suffixes A and B distinguish occurrences for the reader.
The editor identifies each one by region and zero-based position at
a revision. All records, including headers, end with LF for byte offsets.

A human changes the first suffix from ` A` to ` long`. Both warnings for
uppercase S shift by three bytes, from 10 and 18 to 13 and 21. The
outstanding request to move left index 1 now fails as stale. The author
confirms that the target still reads `x B` and reissues the move at revision
one. The record becomes the first item after 0. It keeps its comment but
now emits plain. Reusing the old block would emit blue. Even equal blocks
can require different treatment. Move a literal blue stamp and a named
blue stamp into the plain region to separate them.

## Interface and guarantees

The [linked edit operations](../../Applications/Incremental/Linked.lean)
assume one serialized session. Every human or agent change goes through
it. A revision identifies a snapshot within that lineage. It cannot
authenticate a request from a fork or an independently edited file.
For an out-of-band change, discard outstanding links, import the new
snapshot and ask the author to choose occurrences again. Equal text
does not resolve ambiguity. The example with two histories reaching the
same revision demonstrates why the caller must keep sessions separate.

A successful command increments the revision once, even for a no-op.
Insertion and move put an item at the front of the requested region.
Delete and amend target an existing position. Rebinding replaces the
selected context. Revision mismatch takes precedence over a missing
position. Either failure changes the reply and preserves the page and
revision. The deleted-index case retries with insertion. An accepted
rebinding can itself produce an unbound-name diagnostic. It remains a
valid edit.

An adapter prepares one source item in a context. Recovering its source
must be exact. Locally amending it must equal preparing the amended
source in that same context. These two laws suffice for moves, even
within a region. A move recovers the source before preparing it in
the destination. `Laws.stateful` proves the existing
[stateful contract](stateful-incremental.md) for the whole page, forwarding
the command as the boundary change. `Laws.history` applies the shared replay
theorem. Consumers can use any finite prefix, including a failed request.

The [style adapter](../../Examples/StyleLinked.lean) keeps the current lines,
bindings and optional blocks. It uses the original fixed default theme and
service. It requires no earlier snapshot to execute a current command.
The operator still needs the current document to confirm a stale edit.
`correct` compares the cached report with editing plain lines and running
the independent full-list compiler on both regions. It covers rendered
records, revision, reply, code and ordered diagnostics. The routes share
the positional edit semantics and formatting. Literal expected outputs
test those choices separately. Each region also supports the earlier full
replacement cache. On the destination of the move from revision zero its
resolver and lowerer each hit once, miss once and build one cold row.
The linked implementation prepares only the arriving item.

## Where work goes

The following counts start with a prepared page. Each request makes one
revision comparison. Lookup counts existing list cells visited to align the
link. Path counts cells on the second traversal for erase or update, including
the selected cell. Prepare counts calls to the item builder by the edit
algorithm. For this compiler each one discovers one query, resolves it and
runs emission on the optional result. Only named operations search the
binding, which contains at most one entry. There is no whole-key comparison.

| Request in its example history | Lookup | Path | Prepare | Retained entries |
|---|---:|---:|---:|---:|
| Amend first comment | 1 | 1 | 0 | 5 |
| Stale move | 0 | 0 | 0 | 5 |
| Confirm and move B | 2 | 2 | 1 | 5 |
| Delete left S on original page | 3 | 3 | 0 | 4 |
| Attempt to move deleted index | 2 | 0 | 0 | 4 |
| Insert right S on retry | 0 | 0 | 1 | 5 |
| Clear right binding | 0 | 0 | 3 | 5 |

`work` is a source-level model computed from the command, actual reply and
region lengths. Collecting counts inspects lists separately. No length
query is needed on the operational path. Insert and move each cons one
new head. Rebinding falls back to mapping the entire chosen region.
Initialization prepares every item. Each entry stores a line and one
optional block, in addition to the two contexts and session metadata.
The table excludes persistent sharing and host execution time.

No absolute positions are stored. An amend changes one retained comment.
Reporting materializes all records and blocks, sums the first region's
serialized widths to locate the second, and visits both regions again
for diagnostics. It emits all positions in order. This defers offset
work to reads. It would be a poor fit for a client that demands every
position on every keystroke. A useful next test is a query for just the
first diagnostic after a cursor.

## Open words

The [second adapter](../../experiments/expressions/scope/Repair.lean) treats
each labelled item as an invocation of the [authored project](language-programme/scopes.md).
It changes one label and moves the other invocation into a region with a
different target. It uses the generated open code and the author's
`user_checked` for the retained invocation. The destination emits the
two-pass control in reversed final order. For the challenge project this
changes only that order. For the ordinary project the whole computation
changes. The independent challenge reference separates the two orders on
0,1 despite agreement on 0,0. Both proofs preserve arbitrary stack tails.

The context here selects the symbolic computation. Runtime input words
can vary without invalidating it. The contextual repair works between
invocations and treats their compiled interiors as units. It does not
track uses under arbitrary nested binders inside a file. The host reader
still emits a complete module in one namespace, so use a separate
directory per generated project. This host cost is independent of the
need to recheck references after crossing a binder. Exact replay trusts
the reader for source fidelity, a separate question under
[#1021](https://github.com/VladimirMarko/conaled/issues/1021).

## Replay

From the repository root in the [development shell](../../README.md#development-environment)
run the following. The first build checks the page examples. The standalone
experiment checks generated declarations and prints its theorem dependencies.
The final two equations connect the challenge project to the independent
answer and reversed order.

```bash
lake build Examples.StyleLinkedCases Examples.ExpressionLibrary
set -eu
d=experiments/expressions/scope
for file in "$d/words.forms" "$d/challenge/after.forms"; do
  out=$(mktemp -d)
  echo "Evidence in $out"
  cp "$file" "$d/Repair.lean" "$d/challenge/Reference.lean" "$out/"
  python3 scripts/forms.py emit "$file" >"$out/Project.lean"
  python3 scripts/forms.py replay "$file" "$out/Project.lean" --explicit >"$out/explicit.log"
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Project Reference Repair; do
      lean -EhasSorry -j1 -o "$m.olean" "./$m.lean" >"$m.log" 2>&1 ||
        { head -60 "$m.log"; exit 1; }
    done
    cat Repair.log
    if test -f after.forms; then
      echo "import Repair
open SquareKit.Author AuthorText
example (x y : Word) : user_answer x y = ScopeReference.answer x y := rfl
example (x y : Word) : user_swapped x y = ScopeReference.swapped x y := rfl" | lean -EhasSorry --stdin
    fi
  ' _ "$out"
done
```
