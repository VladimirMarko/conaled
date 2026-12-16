# Rechecking the logical dependencies of an edited program

A one-line edit changed **two** of the sensor's five exact records. The
entry still returned 0, 0, 0, 1. Substituting the new helper alone left
the old caller's reducibility hint at 2. The installed caller had height
13. Lean [rejects the proposed update](../../../../experiments/expressions/repair/Sensor.lean)
and accepts the two-record patch. Replacing two applications of the same
swap by one [does permit one update](../../../../experiments/expressions/repair/Second.lean).

## What one can carry forward

Fix the observations (including any projection), ordered roots and
approved exits for the old and new snapshots. A snapshot answers names.
The [certificate](../../../../experiments/expressions/repair/Repair.lean)
chooses a region containing the roots. Every name in it retrieves an
identical admitted declaration on both sides. Every outgoing dependency
lands inside or at an exit. Roots are checked even when listed as exits.
Induction on paths gives agreement at every reachable name through
arbitrary cycles. Conversely [take the reachable region](../../../../experiments/expressions/repair/Trim.lean).
The region may be larger, so losing the last route to a component need
not invalidate every certificate that mentions it.

For each new region, prove three things besides root coverage.

1. Every retained clean name was covered, and **both** lookups agree
   with their own old answers.
2. A retained clean edge into the old region stays inside the new one.
   This sufficient cut test can conservatively reject an edge to an
   approved exit that was itself formerly covered.
3. Check each dirty row in the new region directly, including all its
   outgoing edges. A disconnected row outside it needs no proof for
   this particular client.

[Writing one value on both sides](../../../../experiments/expressions/repair/Growth.lean)
preserves other lookups by construction. Add its name to the region and
check its children, including any self-reference. This gives a persistent
logical update for a supplied declaration. It says nothing about which
program someone loaded. [Fit](../../../../experiments/expressions/repair/Fit.lean)
requires a whole-table equality against **each** fresh index after
replacement, plus hits at the edited key. The fixed-shape operation can
silently miss an absent key. The hits prevent that mistake.

For changing key sets or layouts, [recheck](../../../../experiments/expressions/repair/Recut.lean)
scans the proposed region. It compares retained values and checks
dirty rows. On losses it also examines retained children. No incoming
directory is trusted. This method deliberately spends a scan to avoid
depending on tree shape. Two layouts with the same in-order entries
[can disagree](../../../../experiments/expressions/repair/BoundaryCases.lean)
on a shadowed definition. Names and positions alone are insufficient.
The same file puts a changed dependency under two metadata annotations.
The raw child scan misses the edit. Exact admission refuses the row.
The projected view strips the annotations before finding the changed
dependency. Changing the view requires new evidence.

An alternative [uses just the previous reachable agreement](../../../../experiments/expressions/repair/Smaller.lean).
When every new non-exit child of a changed declaration was already a
child there, every new path can be replayed on the old snapshot. This
also handles reordered children. It has no general answer to a new
dependency into a previously unreachable component.

## What was installed

[The two word projects](../../../../experiments/expressions/repair/words.sh)
reuse the three roots and 24 explicit exits of the [joint experiment](../joint/README.md).
One renames a binder on the supplier. The other exchanges inputs in the
source and changes its valuation, proof and answer. The untrusted edit
proposals name payload and user_targets respectively. In each case a
single record accounts for both newly captured 529-record tables.
The proof checks the other 528 by whole-table conversion. No list of
changed keys was inferred from running the program. The replay compares
the exact records at every name on both sides, checking key permutations
and the resulting difference lists. A separate proof tests
the proposals directly. Both repair methods succeed. Whole-table
equality of the new pair by itself establishes neither coverage nor
that these were the proposed edits.

The replay regenerates the ordered source checks against both overlays,
including shared queries. It recompiles the client conclusion with the
installed all-word equation. The exchanged project gives 10110 in
place of 01001. A graph check alone would miss the authored proof
choices outside the three roots. See the [joint trust boundary](../joint/README.md).
Nothing here attests machine code, an arbitrary import resolver or a
running service.

## A sensor chosen after the transfer proof

A separate session chose [Alarm.forms](../../../../experiments/expressions/scope/Alarm.forms)
after the general certificate, its transfer rules and the word adapter
had been frozen. The trial required a new adapter for the smaller
boundary and a finite checker for changing key sets. The earlier adapter
has the word roots built in. The [sensor trial](../../../../experiments/expressions/repair/sensor.sh)
emits and compiles two installations per version. It checks the ordered
entry fields including the actual proof name, then compares the three
shared root quotations. The independent client proves the installed
equation, internal readings and finite alarm values. These tests share
a generator, library installation, toolchain and host file system.

The fixed roots are run, expected and correct. They depend on env.
The four-row version passes its input through. A fifth row relays the
input unchanged, swaps 0 and 1, or swaps twice. For all three relay
versions the swap import is present. The boundary includes that operation
explicitly. Removing its approval refuses the single swap. The import
guard also rejects putting the original sensor ahead of the intended
module on the search path. It checks the resolved project path in this
controlled directory, assuming stable files during each command.

[Removal](../../../../experiments/expressions/repair/Removal.lean)
inserts the relay and changes env, then drops the relay and changes env
back. The node becomes reachable, then loses its last route despite its
self-edge. The checked transfer crosses the change of balanced index.
Crossing the double swap with a single swap rejects the stale relay alone.
Omitting the caller edit in the identity case also fails. Agreement
of the two newly generated sides does not rescue the incomplete proposal.

## Replay and costs

From the repository root, complete the [joint replay](../joint/README.md#replay).
Keep the materialization, frontier and joint evidence directories in
`o`, `f` and `j`. With the same toolchain and source files, run

```bash
bash experiments/expressions/repair/replay.sh "$o" "$f" "$j"
```

Use fresh output paths. The [report](../../../../experiments/expressions/repair/report.py)
sums elapsed seconds for separate Lean or emission processes in each
group, takes their largest peak RSS in KiB and adds the sizes of their
own olean files. Groups include imports. They overlap as alternatives.
The shell writes a separate time and peak file per complete trial.
Existing inputs include the joint proof modules, source translations,
two library installations and the cross-comparison directory. In particular
Fit imports First for its replacement law, which brings along the earlier
changed-supplier example. Do not charge just the edit to a cold client.

The following local observations combine a saved joint replay with
separate repair trials under concurrent load. File caches were warm.
They illustrate where work occurs. They cannot establish speed ratios.
Materialization, frontier setup, its proof and the full joint replay
took 56.85, 119.03, 8.57 and 422.24 seconds respectively (largest process
peak 5,809,792 KiB). The last figure includes the old and fresh cases,
cross prerequisites and additional controls. The breakdown below
overlaps these totals. It excludes separate audit and repository builds.

| Word edit | Installation | Fresh capture | Fresh closure and comparison | Repair capture | Find edits | Whole equality | Path | Region | Direct |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Supplier | 29.39 | 5.68 | 38.03 | 4.97 | 17.30 | 0.50 | 0.60 | 0.61 | 1.21 |
| Exchanged inputs | 45.79 | 6.14 | 24.02 | 5.13 | 9.50 | 0.51 | 0.64 | 0.71 | 1.23 |

All entries are seconds. Installation sums the base and live Lean
compilations, including source evidence and any supplier rebuild.
The direct client imports just the live Project (1.46 seconds to compile
in each installation, given the library). It applies the installed
example theorem to the two distinct bits and an arbitrary saved word,
requiring the exact answer and tail. Each client occupies 6,776 bytes
and peaks below 3,944,000 KiB. This skips graph and source agreement.
The old linear supplier slice with UseLinear1 took 5.90 seconds on the
unchanged pair and answers a different question.

The prior paired capture and proof took 45.10 seconds and 6,655,672
bytes. The four cross prerequisites through First added 4.89 seconds
and 2,137,904 bytes. The seven joint support modules cost 3.43 and
3.55 seconds, with another 3.83 and 3.56 for repair support. The
region proofs occupied 11,144 and 10,976 bytes and peaked below
1,679,000 KiB. The region route reruns source checks and conclusions
(7.49 seconds for the supplier) after repair. Capture still peaked over
5.7 million KiB. Supplied edits save substantial row checking in these
runs. Finding both differences from scratch adds two full traversals
per case and peaks above 3.2 million KiB.

For the single swap, two emissions cost 0.04 seconds and two project
compilations 2.63. Direct equations added 3.73 seconds and 24,400 bytes.
Capturing the two graphs cost 4.65 seconds and 39,616 bytes, peaking at
5,710,904 KiB. Field checks added 2.81 seconds. With identical policy
imports including prior captures, the separate processes took

| Sensor proof | Seconds | Peak KiB | Olean bytes |
| --- | ---: | ---: | ---: |
| Common policy | 0.48 | 1,628,740 | 57,624 |
| Prior identity relay | 0.59 | 1,661,408 | 6,120 |
| Full verification | 0.56 | 1,661,284 | 6,120 |
| Whole equality alone | 0.64 | 1,622,988 | 3,584 |
| Find changed records | 0.55 | 1,655,552 | 9,992 |
| Transfer using prior proof and proposed keys | 0.58 | 1,656,656 | 10,320 |

The last process also imports the prior proof. The policy includes
the original and identity relay captures, costing another 5.00 and 5.61
seconds after installation. The comparison keeps those imports even
for a fresh check. A cold verifier could omit them. No savings are
apparent for five records. Keep the direct client for installed results.
The trials check logical values and selected names. Printing, native
execution and continued file identity require their own evidence.
