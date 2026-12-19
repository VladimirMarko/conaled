# Maintaining the packet service across two independent changes

Ten fresh agent contexts maintained one separately installed parser.
A provider change and a stronger caller worked in both orders. The
interesting dependency was invisible in every branch reply. Adding a
failed lookup changed which later edit could invalidate the installation.

## Reproduce the comparison

Use the [development shell](../../README.md#development-environment).
From the repository root run the ordinary route without building the
discovery example as a target.

```sh
D=experiments/packet-maintenance
lake build Examples.PacketReplay Examples.LexicalWork
lake env python3 -B "$D/freeze/check.py" "$D/freeze/base"
lake env python3 -B "$D/replay.py"
```

This checks the published hashes, incoming sources and all fourteen
successful builds. Each install writes Provider.olean into an empty
directory, then Entry.olean against that import. Main imports Entry,
prints terms and runs the installed service. A separate Audit import
checks the setter's expectations. Compare the Lean log with its original,
excluding timing, object sizes and Python exception paths. Use the
following to include three advice runs and all seven failed submissions,
two from the first ten maintainers and five from the harder change.

```sh
lake build Examples.PacketDiscovery
lake env python3 -B "$D/replay.py" --all
python3 -B "$D/replay.py" --show CO try-1/check.log
python3 -B "$D/replay.py" --show CO Report.md
python3 -B "$D/replay.py" --show PCA Entry.lean
```

The [initial archive](../../experiments/packet-maintenance/attempts.json) maps
each arm's files to UTF-8 content by SHA-256. Use `--show ARM FILE`
for a prediction, report, source or submitted file. For example,
`try-1/Prediction.md` precedes the first check. Compare a failed file
with the final source in the same arm. Setters supplied
[provider](../../experiments/packet-maintenance/setP/Oracle.md),
[caller](../../experiments/packet-maintenance/setC/Oracle.md) and
[policy](../../experiments/packet-maintenance/setG/Oracle.md) oracles
before seeing any answers.

## What changed

From the [original project](packet-parser.md) at 45733b2b keep the
three public examples unchanged. Freeze the client at bab7c21f with
the [compiled transition](packet-compilation.md) and an ordered name
lookup. The [contract](../../experiments/packet-maintenance/freeze/Contract.md)
fixes the command oracle, saved state, tasks and scoring. P and C apply
to the base. PC applies C to the submitted P. CP applies P to the
submitted C. G starts from the base and has two releases. Suffix O
means ordinary Lean, A adds access to optional table advice.

### P changes the physical checkpoint

The [provider brief](../../experiments/packet-maintenance/setP/Brief.md)
requires storing an open bit and a slot with different offsets in the
two arms. Read the old fields with the old provider before migration.
The first feed consumes true, returns no success and leaves false with
exhausted status. Its old record exports (1,false). The new open slot
is (true,3). After the remaining five requests the saved result is
(false,7), decoding to (2,true). Reusing slot 1 after flipping the
flag would decode phase zero, miss the packet and end at (false,8).
No prefix replay is needed.

Each provider author changed Saved, save, restore and roundTrip.
The old constructor at Entry line 13 and proof at line 19 depended
on layout. All four authors independently used save and roundTrip
there. This is a removable coupling. Keep the interchange operation
explicit even when the current implementation is the identity.
The [extra check after reveal](../../experiments/packet-maintenance/Storage.lean)
tests the equations by reduction at arbitrary natural indices,
including reserved slots. This does not assert that every physical
slot is a canonical save.

### C changes what success means

The [caller brief](../../experiments/packet-maintenance/setC/Brief.md)
requires the exact first witness. All four authors replaced the
literal at Entry line 10 by `direct (packet selected) want.view`
and used `direct_checked` for the corresponding obligation. The
phase and history proofs survived. The extra `resumed` theorem uses
the resolved preference, the supplied representation equality,
`future` and `ordinary_eq`. It compares ordered replies and the
saved result on every continuation from any represented cut, even
when closed. A same-typed stale choice predicts (false,false)
where (false,true) is required. The branch caller would miss it.

In **both orders**, inspect returns none and waiting. A zero-budget
feed leaves false and returns none and exhausted. Consuming false
returns (false,true) and waiting. Finish keeps that mark. A closed
feed keeps it again and returns true unconsumed. Both final physical
fields and the full decoded history agree. The import proof covers
arbitrary requests. The sealed continuation also tests starting closed.

### G changes inspected evidence

The [policy brief](../../experiments/packet-maintenance/setG/Brief.md)
keeps branch replies fixed. At the one use site, local entry aliases
pick and local pick is absent. Initially the order contains only base.
Prepending extra adds a miss before base. Recording only the winner
would miss the next invalidation. Filling extra now selects second
and stops before base. The printed implicit argument changes from
`@Choice.prefer first` to `@Choice.prefer second`. Both authors
changed the local instance at Entry line 8. All six named theorem
sources stayed unchanged, but the instantiations had to be checked again.
A stale first would satisfy its own table check. It fails resolution.
After selecting second, a dependency on first still passes the branch
image test and fails Linked.

This uses the [ordered resolver](../../Examples/Lexical.lean) as an
explicit model checked against a Lean instance. It cannot inspect
all of Lean's own failed reads. A move under another binder would
also need [path evidence](moving-lookup.md). As in
[separate installation](installed-pull.md), matching replies do not
authorize reusing exact inspections, object files, reducibility hints
or dependency receipts.

## What the first ten maintainers did

Fresh contexts used gpt-6.3-astra at high effort. Each had 30 minutes
and six submitted checks. The [design](../../experiments/packet-maintenance/freeze/Design.md),
[public hash](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7860780705),
[setter hashes](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7860822057)
and [archive hash](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7861153153)
preceded the corresponding reveals. Authors received only their release,
brief and public inputs. On a second change they inherited their route's
source, including any examples, without the earlier report. Isolation
used separate contexts and directories with instructions on access.
All ran on one host with shared public dependencies. No access violation
was reported. The coordinator knew the public project and saw statuses
before opening the submitted sources. One setter used lake env directly
when direnv was unavailable. No human productivity inference follows.

| Arm | Changed | Reused proofs | Input bytes | Retained bytes | Wall s | Submitted checks in seconds |
|---|---:|---:|---:|---:|---:|---|
| PO | 8 | 4 | 11751 | 29163 | 109 | 6.25 |
| PA | 9 | 4 | 12057 | 31360 | 111 | 6.50 |
| CO | 5 | 5 | 11756 | 40041 | 113 | fail 4.69, 6.30 |
| CA | 5 | 5 | 12062 | 38956 | 104 | hint 3.19, 6.43 |
| PCO | 5 | 5 | 12198 | 31137 | 102 | 6.37 |
| PCA | 5 | 5 | 12444 | 30113 | 88 | 6.35 |
| CPO | 11 | 5 | 12301 | 30790 | 103 | 6.34 |
| CPA | 10 | 5 | 12708 | 39431 | 99 | fail 1.66, 6.31 |
| GO | 3 | 6 | 11878 | 44613 | 118 | 6.56, 6.60 |
| GA | 3 | 6 | 12184 | 48942 | 118 | 6.58, hint 3.34, 6.56 |

Compare top-level declarations and the local instance attribute with the
incoming release. Count each added example and helper, ignore blank
lines between declarations, and count unchanged named theorem sources
as reuse even when elaboration changes. P changes six required items
and adds two or four examples, sometimes a helper. C changes want,
image and linked and adds resumed and a checked use. G changes two
definitions and the attribute across both releases. Four authors each
repeated the two storage proofs. Four repeated the admission and
continuation proofs. No one rewrote the history induction.

Input bytes sum the files in each start manifest, excluding that
manifest itself. Retained bytes sum all files in that arm, including
repeated submitted inputs, reports and diagnostics. They exclude
temporary objects, common sources, instructions outside the directory
and model context. Wall time is the coordinator's setup-to-notification
interval rounded to seconds, including scheduling, reading and reporting.
Submission time covers the check.py process, including the empty
installation and reporting. Logs give separate Lean times per module.
They combine Main elaboration, probes, printing and execution. No isolated
runtime, allocation or token measure was captured. Original setup per
arm, waiting and reporting times are unavailable as separate figures.

The common preparatory build of LexicalWork and PacketDiscovery in the
existing development tree took 23.49 seconds with warm dependencies.
For a separate replay from a clean project checkout, sharing only the
pinned dependency directory, the direct targets took 32.66 seconds
to build. All fourteen installations passed with the discovery module
absent. Building discovery afterwards took a further 2.67 seconds.
These setup times exclude checkout, shell initialization and the
repository proof audit. The repository audit covers integrated modules.
The separate Lean invocations check the experiment.

* CO failed at Entry 50:6 in an extra example. Inference chose an
  encoded source expression where rewriting needed the literal raw
  cut. Passing (1,false) explicitly fixed it. The general theorem
  already checked.
* CPA deliberately tested a new open slot against the unchanged
  Provider at 35:37. The pair had its components in the wrong types
  for the old Raw field. The expected failure preceded implementation.
* CA and GA alone ran advice. It confirmed choices they had already
  predicted. GA's advice ran after editing Provider and before the
  final Entry check. Advice installs only Provider. It cannot certify
  migration, the chosen theorem or even that Entry builds.

One execution of the six-command history emits three live-arm call
nodes, executes two calls, performs three phase equality tests and two
input branches, and returns six replies. The closed feed skips the
third call. The runner separately repeats the suffix and runs the
public sweep. Its printed objects include four transition rows and
four outputs. The saved register contains a phase or slot and one bit.
This counts logical fields, excluding table construction, return lists
and Lean representation. Final Provider objects ranged from 172576 to
202120 bytes and Entry objects from 106216 to 122272. Each submission
rechecks the whole local import chain up to the first failure. No
incremental speedup is claimed.

## A harder combined change

The first ten runs included failures, yet the required general claims
passed on the first complete implementations. The [reassessment](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7861198582)
therefore added one more independent setter and two new authors. Same
base, contract and limits. The [sealed brief](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7861232619)
required an intentional stale installation before repair. The
[second archive](../../experiments/packet-maintenance/hard.json) was
[frozen](https://github.com/VladimirMarko/conaled/issues/1484#issuecomment-7861302892)
before opening the [additional oracle](../../experiments/packet-maintenance/setH/Oracle.md).

```sh
python3 -B "$D/replay.py" --show HA try-1/check.log
lake env python3 -B "$D/replay.py" --arm HO --all
```

Both installed the new provider and left Entry stale except for the
stronger request. The first failure gives three separate diagnoses.

* Entry 17 requires agreement with the resolver. Canary misses, extra
  selects second and base is unread. The old implicit first conflicts.
  Filling canary with first switches the choice again.
* Entry 18 asks for a linked exact image. First needs the true
  annotation. After switching to second, the unchanged branch table
  bytes implement the new exact demand. The proof must be rechecked.
* Entry 19 wraps the old fields directly. Old (1,false) becomes
  **closed phase 2** under the new reader. The correct migration
  gives (0,true), an open phase 1. Stale inspect already returns
  success and finished instead of none and waiting. The next two
  feeds both leave false unconsumed. Correct and stale runs end with
  the **same** fields (1,false). Checking only the final state misses
  the bug. This format requires knowing the version at the boundary.

Each new author proved both codec inverses and a theorem splitting any
batch at a second interruption, without a reachability hypothesis.
The splitting theorem needs the forward round trip at the intermediate
state. Both authors independently proved concatenation of the underlying
run by induction. HO's second attempt left an unsolved goal. An explicit
rewrite applied the splitting lemma before simplification. HA's hint
confirmed the table but did not supply the splitting lemma. The guessed
`SquareKit.FiniteService.run_append` was absent. After proving the
lemma locally the rewrite closed the goal, so HA removed an extra
tactic. See Entry 52–55 in HO and 43–54 in HA's repair history.
[Additional checks](../../experiments/packet-maintenance/Cold.lean)
cover every phase above two.

| Arm | Changed | Reused proofs | Input bytes | Retained bytes | Wall s | Submitted checks in seconds |
|---|---:|---:|---:|---:|---:|---|
| HO | 17 | 4 | 12974 | 57277 | 178 | stale 4.65, fail 4.78, 6.63 |
| HA | 16 | 4 | 13280 | 81647 | 198 | stale 4.56, hint 3.17, fail 5.06, fail 5.00, 6.58 |

HO names a separate helper. HA uses a local proof. The two Provider
objects used 223920 and 224048 bytes, the two Entry objects 139456
and 140320 bytes respectively. Independent audit imports in the
clean checkout took 1.625–2.506 seconds each on the direct run and
1.542–2.262 seconds on the full replay, including startup.
They run only after successful installation. Load times and sizes
depend on the host. Replay times are printed afresh.

## Decision

Keep direct compilation, named statement boundaries and the explicit
interchange format. Check resolution, evidence and the whole
continuation. Retain the ordinary proof even when an optional proposal
produces its table. The advice answered the table question in the hard
case. The repeated work was finding the law for the next interruption
and identifying which saved representation was meant. A generic
splitting lemma would help both authors. An extra selection syntax
or mandatory search did not earn its cost.

This measures agent attempts with supplied examples on one project.
Authors could inspect existing proofs. A trial without those examples,
a moved lookup or a grammar splitting a former phase may behave
differently. No result here certifies persisted binary compatibility.
The hashes pin files, and the logs check displayed evidence on this
toolchain. Trust also enters through the toolchain, local installation,
source inspection and the independent specification. Replaying a
negative case requires its diagnostic to recur.
