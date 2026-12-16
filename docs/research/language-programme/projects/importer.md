# Import order and evidence for reuse

In #1168 one caller prints `loud:x`, then `soft:x` after reversing two
imports. The caller source, function definition and set of modules did
not change. The last imported sibling supplies the selected instance
in this trial. The [earlier fixture](closure.md) assumed a table of
dependencies. Here we obtain ordered edges from actual provider headers
and compare with an executable restricted importer.

## What is checked

[Readback](../../../../experiments/expressions/importer/Readback.lean)
executes an [adaptive coordinate protocol](../../../../Applications/Selection/CoordinateQueries.lean)
against partial evidence. A missing observation blocks the run. A known
absence is a value and can lead to another search. `covered` proves that
every completion of the known cells produces the recorded run. Conversely
`complete` reconstructs execution given the cells on the trace and a
budget strictly greater than its length. `hit` checks just those observations
and uses `Runs.replay` to transport the run to a completion of the new
cells. Every queried cell must be known. Only unqueried cells may fall
back to the old input. Applying `complete` to that transported run
recovers both chronological trace and result. For this single
interpreter we use the coordinate layer of
[Capture](../../../../experiments/expressions/closure/Capture.lean)
directly. We need no fixed derived-task graph.

[Ordered](../../../../experiments/expressions/importer/Ordered.lean)
has a finite roster, a shadow slot and a base slot for each name, and
a list of ordered dependencies and registrations per module. Start at
one root. Visit dependencies left to right before registering the parent.
A completed module runs once. Missing providers and nondecreasing edges
yield a known failure. Insufficient fuel or evidence yields no decision.
The rank restriction rejects some acyclic graphs too. The interpreter
replays its history on each decision. It is a reference computation
with repeated traversals, so probe counts alone do not bound total work.

[Pinned](../../../../experiments/expressions/importer/Pinned.lean)
gives a second test. Publish an immutable mapping from tickets to values
and retain a completed run, its ordered keys and its source directory.
A reader obtains one directory version before testing the tickets.
With a common mapping and honest initial run the reader can reuse the
result without looking up any payloads. This conclusion covers the
restricted output only. It does not validate an arbitrary replacement
artifact, nor establish equality between two arbitrary Lean builds.
The proof uses no injectivity of ticket interpretation. Different
tickets with the same content may miss.

[Shadow](../../../../experiments/expressions/importer/Shadow.lean)
checks a diamond, both orders, a shadow, a cycle and an unknown.
Recycling a ticket invalidates reuse. Even with an immutable store,
reading the shadow slots from one generation and the base slots from
another can produce a false match. Each whole generation fails the
check and would give a different output. Holding a single snapshot is
part of the theorem's contract.

## What the provider experiment establishes

[Headers](../../../../experiments/expressions/importer/Headers.lean)
asks Lean to resolve four simple names, checks the chosen files against
shadow first and base second, reads the local unsplit module headers,
and passes the dependency lists and names to the restricted importer.
A separate Python traversal checks the resulting key and registration
orders. The importer records module names as registrations here.
It does not interpret Lean declarations or predict the winning instance.
The output checks come from the ordinary project command.

[The fixture](../../../../experiments/expressions/importer/probe.py)
uses a fresh temporary directory and a single writer, with each reader
finished before the next mutation. A published Python value retains
immutable bytes and tuples, so the first reader still sees its original
version after later changes. Reading live files sequentially requires
this exclusion. There is no concurrent filesystem snapshot algorithm.

| Change | Result | Why it matters |
|---|---|---|
| Desk imports Linen then Paper | `loud:x` | Both siblings depend on Ink. |
| Reverse the edges | `soft:x` | A set of imports misses an observable change. |
| Add an earlier Linen without rebuilding Desk | `echo:x` | The former absence was a dependency. Reject the old receipt even though the mixed installation loads. |
| Rebuild Desk against that Linen | `echo:x` | Recapture only after a known build. Equality of answers gives no provenance. |
| Change the masked lower Linen | `echo:x` | The lower file is outside this ordered trace. |

The runtime adapter reads a service file and passes its current text
to the same generated entry. Two launches with the same generated
module give `loud:x` and `loud:y`. Reusing the compiled module leaves
the file read necessary. The runner itself is elaborated on each launch.

Trust the pinned Lean 4.35.0 environment and its Init imports, Lake
configuration, project scripts, fixed caller, entry support, template
generator, controlled search roots, commands and flags. Only the
four top-level providers vary. Header extraction loads all four
trusted artifacts even though the logical trace is adaptive. It
rejects unsupported names and split modules. Header information
does not account for all compiler effects, environment variables,
plugins, native services or extra files read by arbitrary elaborators.
The proof starts at the typed table. A successful scan alone cannot
certify an installation.

## Cost and replay

From the Linux development shell run

```sh
bash experiments/expressions/importer/replay.sh
```

[Meter](../../../../experiments/expressions/importer/meter.py) reports
additional provider observations, including the selected source for
each object. The full directory has sixteen source or object slots.
The separate strategy retains each module's transitive list including
itself. The joined strategy retains just the root closure. Each probe
charges the byte length of the whole payload on a hit. The following
are recorded trial values. Artifact lengths can vary.

| Generation | Full probes / misses / bytes | Joined | Separate |
|---|---:|---:|---:|
| Initial | 16 / 8 / 36,447 | 12 / 4 / 36,447 | 27 / 9 / 118,696 |
| Fresh shadow build | 16 / 6 / 42,271 | 11 / 3 / 36,447 | 25 / 7 / 118,696 |

Initially the four lists take 3, 6, 6 and 12 keys. Sharing byte
storage leaves 12 distinct keys. The reverse edit failed at probe
two after 1,240 bytes and shadow insertion at probe ten after 36,399
bytes of new payload. These are short-circuit comparisons over
already captured generations, excluding the initial snapshot,
old bytes, key storage overhead and allocation. Recovery in this
trial pays for a fresh Desk build, new extraction, snapshot and
validation. The single joined scan does not eliminate that cost.

On one development run alongside other work, the five baseline
project commands took 4.12 to 4.40 seconds each after building the
providers. Extracting headers and cross-checking the traversal in
a separate process added 0.96 to 1.04 seconds. With the initial
plans already computed, 100 warm rereads with equality checks took
10.3 ms full, 8.3 ms joined and 18.5 ms separate. These measurements
include Python loop costs. The ordinary baseline creates no capture
receipt. Its internal IO, provider build, setup, runtime service and
independent proofs are outside the additional read counts. No general
speedup follows. In particular, a new extractor process costs much
more here than simply comparing all sixteen slots.
