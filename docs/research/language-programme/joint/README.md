# When do two checks describe one installation?

A client wants the value 01001, the saved word 11, the proofs selected
in the source and the identity of the declarations behind the runner,
its example and the supplier. These requests lead to three checks.
A client can use any one of them separately.

* The installed equations give the word and the stack. The
  [supplier criterion](../frontier/README.md#the-smallest-behavioral-obligation)
  identifies exactly the further obligation on the saved input.
* The [source reader](../../../../experiments/expressions/materialize/Receipt.lean)
  checks the written choices. All seven authored proofs lie outside
  the three program roots' full dependency graph in this example.
* The [joint comparison](../../../../experiments/expressions/joint/Checked.lean)
  checks logical records up to an explicit
  [boundary](../../../../experiments/expressions/joint/Boundary.lean).
  It includes the first two checks with actual agreement on shared
  queries. Use this when the identity of helpers matters. Keep the
  [small comparison](../frontier/README.md) for the supplier alone.

The [brief](brief.md) and assessments of [the contract](contract.md),
[production](producer.md) and [alternative clients](alternatives.md)
refer to earlier exploratory runs. Paths in those assessments refer
to private trial directories and historical versions. The replay
below includes the two input exchanges and a change inside the boundary
that these assessments proposed.

## Why the checks have to meet

Exchange the two input names in the [word language](../../../../experiments/expressions/scope/words.forms).
Change the valuation, one proof and the answer to match. On 0 and 1
the new result is 10110. The same source recognizer still reports
the same variant and 53 declarations. The original derivation of the
specific lowered program uses additional evidence. We check the
[changed equation](../../../../experiments/expressions/joint/Swap.lean)
against the actual selected proof for all input words and typed tails.
Its first component is y, x, y, y, x concatenated in that order.

Each version passes the joint check against its own independently
generated reference. In a crossed comparison all three root records
still agree. But the runner uses the lowering, which uses the targets.
[The checked path](../../../../experiments/expressions/joint/Paths.lean)
reaches a [different record](../../../../experiments/expressions/joint/SwappedCompare.lean).
The [original source lookup](../../../../experiments/expressions/joint/Cross.lean)
cannot coexist with this edited graph's answer at the same name.

We also made the exchange in the separate project language. The
unchanged caller now prints 10110. Exchange the arguments at the call
site as well and the output is 01001 again. All three installations
retain the same five declaration names in the entry and save 11.
[The caller proof](../../../../experiments/expressions/joint/Caller.lean)
covers every input pair in the original and doubly exchanged cases.
The replay checks the single exchange with the reversed formula.
These are separate builds with project names. There is no theorem
identifying those modules with the single-file compilation.

## What the joint proof says

On each side, [fill](../../../../experiments/expressions/joint/Overlay.lean)
prefers the graph whenever it answers, falling back to the source table.
For a requested source key the merged answer agrees with the original
source answer exactly when every successful graph answer equals that
source answer. The equality includes absence on the source side.
The [generated proof](../../../../experiments/expressions/joint/Link.lean)
checks all 57 base requests and all 110 live requests. These include
imports and, on the live side, every authored declaration. The original
source success transfers by visibility. Exact lookup agreement is
sufficient for this transfer. A pinned theorem can pass by its
interface even if the full record differs.

Compile the source reference against its own library, then copy just
`Base.olean` to the live side. As a control, change the binder name
of `snoc` in the live library. This definition is an imported source
request outside the execution graph. Compiling both snapshots against
that library accepted the change. The independent snapshot makes the
source check reject it, as checked by `rejected` in the snoc replay.

The extension lemma transports
coverage by induction on reachable paths. The same merged snapshots
occur in both conclusions.

The source comparison retains the approved spelling and checks
resolved references, their order, repeated uses and ordered universe
arguments in explicit terms under the source reader's projection.
A compute request leaves the proof unspecified. An imported theorem's
interface does not determine its body. For the adjacent proof change
run the original proof control below. Preserving the program leaves
that choice open.

The [producer](../../../../experiments/expressions/joint/Generate.lean)
quotes records separately from each environment. Discovery follows
dependencies once per name. Deduplication affects the work queue only.
The [proof](../../../../experiments/expressions/joint/Proof.lean) checks
hits for every reference key before proving the outgoing edges.
In particular, a cycle needs no recursive justification of the proof
of its successor. Each [row](../../../../experiments/expressions/joint/Links.lean)
checks the requested name, admissibility of the actual record, its
complete ordered dependency list and coverage of every child or an
approved exit. This includes mutual groups, constructors and recursor
rules. Universe arguments and binder labels remain in the records.
A balanced index helps lookup. The proof uses successful lookups and
a separate equality check before returning a row. It requires no
trusted balance property. The live comparison uses kernel conversion
on the same sorted layout. Equal lookup functions could also have
different tree layouts.

The source and graph associations with files, search paths, imports,
the quotations themselves and the commands used to capture them remain
host responsibilities. A common table of answers alone cannot establish
that a Lean environment exists. The execution theorem is about the
actual named logical definitions in the installed project. The compiled
implementation, external calls, parser, printer and observed IO need
separate justification.

## How much to inspect

The [scan](../../../../experiments/expressions/joint/Scan.lean) found
781 names, including the axiom propext. Of the remaining declarations,
46 definitions and 11 theorems fall outside the original expression
fragment. All 57 pass after removing metadata. The scan also enumerates
the source proofs, confirms each installed theorem and checks that
none occurs in that closure.

The exact trial checks 529 records. It stops at 24 names including
propext, binaryMeaning and machine helpers. The consumer pins that list
independently of the traversal. An exit carries no guarantee about its
contents or even presence from the coverage theorem. The host producer
requires a successful lookup even at exits. Proof audit checks the
assumptions of the logical proofs separately. A quoted axiom is data.

The [alternative](../../../../experiments/expressions/joint/Projection.lean)
removes expression metadata from definitions and theorems before
discovering their children and quoting their records. It descends
through nested wrappers and retains level arguments. Two expressions
that differ by an annotation have the same projection. This comparison
covers 780 projected records with propext as the only exit. It has its
own graph proof. We keep source evidence attached to the exact trial.
Arbitrary new unsupported constructs would require another decision.

Changing the first parameter of binaryMeaning from A to Carrier
[leaves the entire first tree unchanged](../../../../experiments/expressions/joint/Unseen.lean).
The [projected lookup](../../../../experiments/expressions/joint/Exposed.lean)
still distinguishes the binder names. Conversely, changing the supplier's
payload to discard the saved word and simply renaming its parameter
both fail the exact comparison along the same three edges. Only one
loses the saved word. A fresh agreement about the renamed implementation
succeeds. Use the installed equations for behavior even when structural
comparison is available.

## Costs

In local Linux trials on a busy machine the original supplier's 43
records took 0.93 seconds to check using the list representation on
the new quotes. The tree took 1.73 seconds for the proof generator,
0.49 for coverage and 0.45 for the comparison after capturing both sides.
Importing Linear took 0.47 seconds. Two fresh clients applying
`sound` to `checked_list` took 0.47 and 0.48 seconds. Importing Rows
took 0.48 seconds and clients applying `aligned` took 0.48 and 0.46.
Each client derives the same reachable-record agreement in its own
representation, including import time. Keep the simpler list here.

For 529 records the same direct list check on the quoted data exceeded
Lean's 4,096 MiB memory setting. Checking for the first failure on the
changed supplier also exceeded that setting in discovery order. Reversing
the order found the difference in 0.49 seconds. These are bounded trials.
A resource failure gives no mathematical verdict. The
[separate first difference proof](../../../../experiments/expressions/joint/First.lean)
identifies the mismatch at zero-based index 528 or 0 respectively.
It verifies a replacement of exactly one record and preserves all
other lookups. It does not run a sequential scan. With the captures
available, Paths took 0.62 seconds, ChangedCompare took 0.89 and First
took 0.98 including both orders. The failed 529-record list check left
no result to import or reuse.

The corresponding tree proof, coverage and comparison took 23.13,
0.62 and 0.49 seconds respectively within the same setting. The proof
process peaked at 1,715,712 KiB resident. Importing the complete result
took 1.24 seconds. Two separate clients specializing that result took
1.25 and 1.24 seconds including import. Each command started a new Lean
process with one worker. These runs used already built dependencies
and no filesystem cache controls. Both routes here start with captured
data and the comparison numbers exclude preparation and capture.

A separate rehearsal of the exact case allowed 6,144 MiB for each
process. The two captures each took about 2.5 seconds including import
and constructing the index, peaking at about 5.5 GiB. The proof linking
the source lookups took 4.42 seconds including import and used about
4.7 GiB. An earlier capture with the smaller budget raised an interpreter
memory exception. Use separate budgets for acquiring data and checking
it. The times exclude preparing the original materialization and
frontier trials. No performance guarantee follows for another graph.

For the projected case in the same rehearsal each capture took
about three seconds and the row proofs took 39.33 seconds. This buys
coverage through machine helpers and binaryMeaning at the cost of
a weaker observation on expressions.

In a separate [entry probe](../../../../experiments/expressions/joint/Count.lean)
we first load a project, then check its entry names, quote the five
selected records into declarations and discover their logical
dependencies by name. Times within the probe are milliseconds on a
monotonic clock, including the command work between readings.
The last column counts unique names starting at the five fields.

| Project | Import-only process (s) | Names (ms) | Quote five (ms) | Discover (ms) | Names reached |
|---|---:|---:|---:|---:|---:|
| Pair | 1.23 | 0.079 | 0.482 | 73.72 | 3,918 |
| Alarm | 1.25 | 0.076 | 0.478 | 6.22 | 752 |

The import-only process also includes Lean startup and writing the
module. These are individual observations. The discovery pass does
no logical comparison. The inexpensive field check remains useful
for selecting among already trusted entries.

## Replay

Run in the development shell on Linux with GNU time, timeout and patch.
Use fresh evidence directories M and F from the
[frontier replay](../frontier/README.md#replay), including its proof
control. The joint trial reads their sources and artifacts. It creates
a separate directory for each side, builds the same module names in
separate processes and removes the reference project from the search
path before checking the shared proof. Keep M and F and all printed
directories intact while using these results.

```sh
d=experiments/expressions/joint
bash "$d/replay.sh" "$M" "$F"
```

The driver prints the location of its logs followed by the output paths.
The log for each step lists any additional module commands. Files named
after modules with suffix .cost give wall seconds and maximum resident
KiB where measured. The small log includes costs for the 43-row comparison.
For the separate resource trial, set S to the original joint directory
printed as Joint same, and C to the directory printed as Cross.

```sh
bash "$d/cost.sh" "$S" "$C" "$M" "$F"
```

This command attempts direct reductions that can exhaust a budget. It
prints exit status, elapsed seconds and peak resident KiB. Read the
logs in the reported directory for diagnostics. The first difference
theorems and coverage proofs are checked in the main replay regardless
of resource outcomes here.
