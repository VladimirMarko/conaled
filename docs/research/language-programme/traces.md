# Which intermediate run did the proof use?

A comparison can guarantee related results without selecting an
intermediate implementation trace. Use the [matrix command](relations.md)
when those endpoints suffice. If an author has to reproduce a particular
intermediate state, input and result, record all three. Preserve the
search order only for a client that depends on it.

## Replay

From the project root in the project shell, run

```bash
lake build Examples.IntermediateControls
trace_run() { lake env lean --run scripts/TraceRelation.lean "$@"; }
d=experiments/theory-files
t=$d/toggle.relations
out=$(mktemp -d)
trace_run "$t" any go 0 0 0 0 ascending > "$out/Early.lean"
trace_run "$t" any go 0 0 0 0 descending > "$out/Late.lean"
trace_run "$t" any go 0 0 0 0 supplied middle 1 1 0 > "$out/Given.lean"
trace_run "$d/author.relations" cascade dashboard 0 0 0 0 unique > "$out/Only.lean"
for f in "$out"/*.lean; do lake env lean -EhasSorry "$f"; done
python3 scripts/test-trace-relation.py
```

The [trace command](../../../scripts/TraceRelation.lean) takes the file,
route, program and the original four endpoint inputs. After them choose
one of the following.

| Request | Additional claim |
|---|---|
| `supplied NAME Z U R` | The named site, state Z and choice U form a legal bridge and the program gives R there. |
| `ascending` | This is the first legal pair in increasing state order, then increasing choice order. |
| `descending` | This is the first in the reverse order. |
| `unique` | This visit is legal and every legal visit is equal to it. |

All four require a successful two-edge comparison. Check the generated
theorem for the expected demand, named visit and endpoint results.
The theorem pins the parsed rows of the file at the recorded absolute
path. As with [checked source reuse](reuse.md), whitespace that preserves
rows may change. Direct routes have no middle observation.

## What clients can see

In [toggle](../../../experiments/theory-files/toggle.relations) both
endpoints keep their input. The intermediate operation swaps zero and
one. The `any` matrices allow all pairs. At the all-zero request,
ascending chooses (0,0) and returns 1. Descending chooses (1,1) and
returns 0. A supplied (1,1) is legal but claiming that ascending found
it fails. Neither the operation laws nor even both universal transports
force uniqueness. Uniqueness here concerns the whole input pair. Two
states can produce the same result.

For the [inventory dashboard](../../../experiments/theory-files/author.relations)
try `cascade dashboard 0 0 1 1` with each search order. The endpoint
values are summary 0 and warehouse 1 either way. The intermediate shelf
could be (0,0) giving peak 0 or (1,1) giving peak 1. An inventory report
naming the shelf peak must keep that evidence. At `0 0 0 0` the shelf
input really is unique. The old comparison command remains useful for
an author who only wants the endpoint guarantee. Changing a diagnostic
choice cannot invalidate its theorem.

[Checked controls](../../../Examples/IntermediateControls.lean) also
keep the `hidden` route. Its two identity relations force the unique
intermediate input (0,0). Endpoint behavior satisfies the success
**meaning**. Both primitive laws fail and the middle result 1 does not
connect the endpoint results. No positive trace certificate is issued.
For two other kinds of failure, the original `paths.relations` example
has a blocked bridge at `path negative 0 0 0 1` and an absent one at
`path negative 0 0 3 1`. Use the original `missing` mode to distinguish
them. A failed positive request alone cannot do that.

## Why explicit evidence suffices

[Local checking](../../../Examples/IntermediateTrace.lean) bounds both
numbers before constructing finite indices, checks all four relation
memberships and the joint middle limit, and reruns the program on the
stack. `Path.local_iff` and `Path.mem_visits` identify exactly the same
visits in the supplied and enumerated presentations. The existing
intermediate square maps a selected triple of input pairs to the three
actual results. `Path.Bridge.output` uses the original legal bridge
theorem to show that the result at this very middle state still fits.

[Query.confirms_iff](../../../Examples/IntermediateReplay.lean) shows
that the full check is equivalent to the old success check plus the
chosen demand. A supplied visit itself establishes the existential
part. It avoids enumerating alternative middle pairs for this sample.
The universal primitive and range checks still have their original cost.
Search constructs the finite list, and the uniqueness test compares
every element with the selected one. The enumeration is a library
choice. No canonical order is required by the comparison laws.

For the toggle request, the old command takes `emit` before the route.
The new one uses one mode word at the end or five words for a supplied
visit. Each requires one generated proof and replay. In one checkout
the emitted files were 1,090 bytes for the original and 1,044, 1,045
and 1,043 for ascending, descending and supplied. Measure with `wc -c`
on the generated files. The original embeds source text and diagnostic
comments while the new one records rows and a path. This compares
emitted source sizes only. Absolute path lengths affect the counts.
Lean still supplies finite enumeration, typed execution, proof checking
and the file-to-request connection.
