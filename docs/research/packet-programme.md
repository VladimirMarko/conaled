# What can a parser author leave to the compiler?

Give the compiler a finite ordered list of binary words with payloads,
a total observation with decidable equality and the commands a
caller can request. For the packet protocol it can
calculate the smallest number of live phases, emit a typed transition
block and prove that the installed service returns the right sequence
of replies. For one known next grammar and observation it can calculate
the minimum extra tag alphabet while keeping the old phase. If a later
release can ask about **any** literal on an unbounded input, no fixed
finite reserve suffices.

The remaining input with the greatest consequences is the observation
contract. Does a successful parse have to keep the branch, the chosen
annotation, the original occurrence or the physical state at interruption?
The examples give different correct answers to these questions. The
author still supplies the intended grammar and policy, the lawful
interpretations of primitives, version and storage conventions, and any
cost or delivery requirements.

This is the synthesis for [#1474](https://github.com/VladimirMarko/conaled/issues/1474)
under [#900](https://github.com/VladimirMarko/conaled/issues/900).
The [earlier study](compiler-programme.md) recommended a local law
with a checked use. Here the same law has to survive an edit to either
side of a separately compiled service.

## Start with an ordinary build

Follow [installation](../installation.md). From the repository root
inside `nix develop`, run the following. No proposal module is required.

```sh
set -eu
lake build Examples.PacketRecognition Examples.PacketWitness Examples.PacketReserve Examples.PacketOrder Examples.LexicalWork
lake env lean -EhasSorry --stdin <<'LEAN'
import Examples.PacketReserve
open PacketParser PacketParser.Quotient PacketReplay PacketMigration
open SquareKit.FiniteService FiniteGrammar.Migration
#check_failure PacketDiscovery.query
#check GrammarTable.stack
#check PacketReplay.installed_run
#check PacketMigration.across
#check PacketReserve.planned
#eval width (packet false) PacketReserve.oldView extension Mode.exact.view
#eval run (executeImage PacketReplay.installed) (0,false) interruption
#eval run (executeImage (GrammarTable.direct (packet true) Mode.exact.view)) (0,false) interruption
#eval run (referenceRun (ordinary true)) ([],false) interruption
#eval upgrade extension .exact checkpoint
#eval PacketMigration.installed (true,5) (interruption.drop 1)
#eval plans (packet false) extension .exact 3
#eval conflict (packet false) Mode.branch.view extension Mode.exact.view 3 5 0
#eval decide (Linked true false .branch branchImage)
#eval decide (Checks fork .exact .branch smallFork)
LEAN
D=experiments/packet-maintenance
lake env python3 -B "$D/freeze/check.py" "$D/freeze/base"
lake env python3 -B "$D/replay.py" --arm PO
lake env python3 -B "$D/replay.py" --arm PCO
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean four
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean
```

The packet 10 has four ordered successes. The witness caller selects
(false,true). Compare the replies from both compiled images
with the ordinary parser under the reference protocol. They agree on
the unused input, status and mark, and finish closed. The source keeps
the word. Both images keep phase 2. A direct change to the
policy argument can leave every branch reply unchanged while failing
the link check. Both final admission tests above return false.

The migration example starts with the branch view and false preference.
It changes the preference to true, adds 00 and asks for the exact
result. From the saved prefix 1 the computed
replacement is (true,5). Old phase 3 gives three possible replacements.
Both 000 and 0 reached that phase, and extending by 0 now separates them.
The printed width of three is the number of tag values needed had we
prepared in advance.
To test your own finite change, replace `extension` in `plans` and `conflict`
with a list of word and mark pairs. Inspect `plans` first. Use
`conflict` only with two different members of that result for the
same phase.

PO changes the disk representation. PCO takes that very submission and
strengthens the observer. The two `--arm` commands restore the submitted
sources, install Provider then Entry, execute Main and import the
independent expectations. Inspect what an author actually wrote with
`python3 -B "$D/replay.py" --show PCO Entry.lean`. Use
`--show PCO Report.md` for the clean goal and work record.
The last two commands exercise the independent decoder without order
search. The first stays on the four-state path.

## Ask for proposals separately

```sh
set -eu
lake build Examples.PacketDiscovery
lake env lean -EhasSorry --stdin <<'LEAN'
import Examples.PacketDiscovery
open PacketParser.Quotient PacketDiscovery PacketReplay
#eval query fork .exact 1
#eval query fork .exact 2
#eval explain (packet true) .exact .exact badStep
LEAN
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean search
lake env python3 -B experiments/packet-sharing/orders.py
lake env python3 -B experiments/packet-maintenance/replay.py --all
```

On the fork, one attempt exposes a disagreement and returns unknown.
The exact route succeeds at budget two. The transition diagnostic identifies
state 1 on false, where the table returns 3 instead of 2.
The final maintenance replay checks the earlier
failures **as failures**. It succeeds only if their diagnostics recur.
See [the twelve maintainers](packet-maintenance.md) for the assumptions
behind that comparison.

In the [#1485](https://github.com/VladimirMarko/conaled/issues/1485) replay
we started at be44846c with a fresh project build and cached packages.
The discovery module was still unbuilt after the first block. All three
runs of the parser returned the same six replies. The second block
reproduced 14 successful installations, seven expected failures and
three advice runs. Among the cheapest grouped decoder orders, 28 of
40 at peak four and 12 of 16 at peak eight kept the selected answer.

## Where the proof attaches

1. **Specify.** [PacketParser](../../Examples/PacketParser.lean) orders
   successes, specifies fuel, leftover input and closure, and identifies
   the ordinary selection. Comparing this oracle with a compiled run
   can expose a wrong policy even when both programs recognize the same
   words. Keep the independent oracle when changing the compiler.
2. **Calculate.** [FiniteGrammar](../../Applications/Languages/FiniteGrammar.lean)
   takes suffix observations as signatures. Appending a bit respects
   signature equality. The suffix tests also give a lower bound for
   any implementation with the same live observation. A finite list
   of productions is essential to this calculation. The work does
   not decide equivalence for arbitrary recursive parsers.
3. **Emit and link.** [GrammarTable](../../Applications/Stack/GrammarTable.lean)
   checks the start, outputs and both successors of every numbered
   state. `stack` identifies execution of the emitted block over an
   arbitrary stack tail. `step` and `readout` feed the command square
   for that image in [PacketReplay](../../Examples/PacketReplay.lean).
   `installed_run` uses the literal artifact. A proof about a rebuilt
   table alone would leave the link to an imported table missing.
4. **Resume.** [FiniteService.cuts](../../SquareKit/FiniteService.lean)
   compares ordered replies and the mapped residual for any command
   list. A stronger request for physical ticks uses the
   [deferred machine](packet-resume.md). At a version boundary
   [across](../../Examples/PacketMigration.lean) starts with the old
   installed history and checks **two batches** on the new one.
   The [planned route](../../Examples/PacketReserve.lean) carries an
   extra tag through both installed transition functions before switching.
5. **Account.** The host still plans commands, buffers inputs and
   outputs, sequences calls and performs table indexing and storage
   conversion. The proofs do not attest bytes from an external installer
   or bound host allocation. If physical identity matters, the first
   missing link is authentication of the implementation, version and
   evidence being loaded.

## Which decisions to adopt

| Author's question | Use now | Recheck or decline when |
|---|---|---|
| Which distinctions must survive? | Derive suffix profiles for the finite live grammar. Apply the same factorization test to readouts. | Change the alphabet, grammar, observer or future operations. Closing may permit a smaller answer. Source edits and loaded ticks can require more state. |
| Which law is missing? | Try a finite assignment among supplied operations and check its equations. Keep a conflicting pair or a scoped negative proof. | Offers or admissible laws change. Failure to find an exponent or table within a budget is inconclusive. Effective representatives require supplied code. |
| Which state crosses an edit? | With unchanged semantics use the codec round trip. For changed semantics compute reachable replacements. Keep the old version and decode before migrating. | Reject an ambiguous upgrade. For a planned release test the additional alphabet against the budget. Open-ended changes can force retaining the word. |
| Why this witness? | Preserve explicit source slots through expansion and the selected proof argument through linking. | A slot moves, a binder changes, an alias changes owner or a new failed read becomes relevant. Compare the current occurrence with its source. |
| What can be repaired? | Keep the unchanged prefix and actual pending cursor for suffix edits. Use a function for deterministic projection and a relation for differing schedules. | Prefix evidence is stale, an edit crosses the saved boundary, or work can keep requeuing. A mathematical answer alone proves no delivery time. |
| Which candidate wins? | Filter by the witness, resource cap and joint observations first. Rank only admitted offers under a stated tariff. | Revalidate after a change of input, costs, demand, cache provenance or execution context. Avoid setup for a short compatible direct run. |
| What should the author see? | Keep ordinary Lean proofs, separate imports, executable file queries, clean goals and optional diagnostics. | Introduce syntax only for demonstrated recurring work. Both harder maintainers needed an append law. The advice answered a different question about the table. |

The parser and decoder share the discipline of asking for **one**
candidate satisfying all demands. The decoder's commutative price
calculation, binary span ranks and suffix reductions do not transport
to ordered first success. Conversely an explanation tied to a parser
slot does not characterize a decoder tie. In the fixed decoder, a
permutation preserves distance and multiplicity. It need not preserve
the winning assignment. A verified alternative preserves {5,9} at
the same minimum of 98 tests. Authenticating that target matters when
the reference would itself exceed the cap. Even 16 calls saved about
80 ms in the measured comparison and could not repay a fresh 187 ms
certificate check. The cap counts live syndromes, excluding other
memory. Keep direct execution where it fits and wins.

### How to read a refusal

* **Unknown.** One attempted route on the fork used up the search
  budget. Try the second route or call the direct compiler.
* **Invalid proposal.** A shadowing row changes an actual transition.
  Reject that table. Correct tables for the same request still exist.
* **Impossible with this information.** Two histories with one old code
  require different answers after a common extension. Change the key,
  weaken the request or decline to resume. More time cannot help.
* **Too expensive.** An otherwise legal order may exceed the caller's
  limit. A lower bound of 102 tests at peak four rules out a budget
  of 100 for this decoder. A bound on live keys says nothing about
  allocation of the remaining data.
* **No delivery guarantee.** A filter may discard every yield.
  Execution can continue indefinitely without a visible result.
  Require progress evidence before promising an answer.

## What changed since the first two callers?

In [the baseline](packet-parser.md) the author chose the four phases,
the transition and the readouts. Recognition and witness recovery
each needed a proof. The finite grammar route now derives the partition
and both transition columns. Checking a proposed table still requires
a specific grammar, observer and numbering. Change any one and check
the import again. For a grammar
change, the extra release experiments calculate which checkpoints
can be migrated. They leave the wire
format and the policy for refusing a change with its owner.

The [previous study](compiler-programme.md) could transport a local sum
law without transporting the scheduler. Here a letter law carries a
loaded computation across physical cuts. We still have to provide
the comparison on states, the two implementations and the observations.
The [coverage questions](https://github.com/VladimirMarko/conaled/issues/1360)
explain why the following qualifications matter.

* **Effectivity and structure.** Decidable equality on observations
  and finite lists make the signature tests executable. A logical
  existence proof need not deliver a test or an implementation.
  [Inverse specialization](inverse-specialization.md) needs specific
  operations and laws. [Cubic transport](packet-scale.md) works with
  a commutative ring. After all additive edits, inputs separated by
  a give identical cubes exactly when a³ = 0 and 3a = 0. Without zero
  divisors this forces a = 0. Modulo nine it leaves just three keys.
  Modulo seven the current cube alone fails on 1 and 2 after adding 1.
  At scale zero the tangent formula needs the derivative law as well.
  The register equation alone does not determine that derivative.
  In the geometric example even the two projected axes together
  fail to determine the mixed coefficient.
* **Permissions and evaluation.** A pure table lookup permits
  duplication. A pair of sampler results can expose the difference
  between one draw and two. [Execution choices](execution-choices.md)
  also distinguish a shared result from a shared call. Instrument
  actual calls and allocations before assuming either saving.
* **Time and simultaneous demands.** A terminal fold law says nothing
  about when a result arrives. A transaction exposing an intermediate
  reply cannot be checked just at its final record. Use a common
  execution witness when several observers constrain one run. These
  checks cover finite histories. General scheduling, serializability
  and a choice of recursive solution remain separate obligations.

### The independent transfer

Keep the same 17 columns and error at position five throughout.

1. [Demand](../../Examples/DecoderDemand.lean) relates distinguishable
   futures to the number of binary extensions tested. The transition costs
   of another decoder would need their own link to the
   state count.
2. [Replay](../../Examples/DecoderReplay.lean) uses the supplied
   pruned decoder proofs. It checks the prepared layers at a cut,
   the scores of the surviving keys and the price of the returned
   witness. The parser's stack block plays no role here.
3. [Selection](../../Examples/DecoderSelection.lean) distinguishes five
   minimizers at distance one. The direct order selects {5,9}.
   Swapping positions zero and five selects the empty support and
   increases tests from 130 to 146.
4. [Metering](../../Examples/DecoderMeter.lean) separates 136 visits
   to suffix columns during preparation from retaining 17 layers.
   Ownership and repeated demand affect the tariff. Changing the
   columns or order invalidates the prepared layers.
5. [Order](../../Examples/PacketOrder.lean) replays a lower bound
   without running discovery. At peak four, 102 tests suffice and
   are necessary. At peak eight the cheaper ACEDFB uses 98 and
   loses the chosen answer. ACEFDB attains 98 with it. The lower
   bound covers all permutations. The independent enumeration
   checks the 720 grouped orders.

### Rechecking recursion before adoption

The [interrupted FIFO](interruptible-fifo.md) in #1473 derives an
accounting invariant. [Relational refinement](relational-refinement.md)
in #1482 shows why one logical tick can fail. Keep the intermediate
schedule across interruptions in the two-schedule packet comparison.
The simpler deterministic packet map still works on its own.

The later [stream](relational-streams.md) and [zip](relational-zip.md)
results in #1488 and #1489 require progress after filtering, the held
sample and the order of demand. Finite packet commands cannot supply
these hypotheses for an infinite stream. [Shared production](shared-producer.md)
in #1490 adds a restriction to the sharing decision.
[`peak_iff`](../../Applications/Progress/FanoutCapacity.lean) checks
lag at every prefix. Even readers who finish together can overflow a
finite queue. Require that bound or allow refusal and retry. The
packet cache has no independent advancing readers.

## Evidence by decision

Each study links to the Lean declarations, negative cases, work units and
replay commands. The commits identify the versions on which those
observations were made. The original packet is a two-letter word, so
the absolute costs below are controls for the reasoning.

| Requirement and accepted change | Checked conclusion and scope | What went wrong or changed the price |
|---|---|---|
| [#1475 two callers](packet-parser.md) [45733b2b](https://github.com/VladimirMarko/conaled/commit/45733b2b2564d2d611c2658365be3e595ce29be5) | An independent recursive command oracle, four ordered successes on 10 and two separately imported clients. | The annotation can disappear from a reply yet matter after restart. Three call sites, two executed letters, six replies. |
| [#1476 state](packet-quotient.md) [2daa7275](https://github.com/VladimirMarko/conaled/commit/2daa7275b866f19c13b71b34b5446d9a5e203d06) | Equality of all suffix profiles is equality of live behaviour. Four packet phases follow from the grammar. | The fork needs three live keys for branch and four for exact. No total conversion from the smaller key. Closed states are outside this minimum. |
| [#1477 code](packet-compilation.md) [3dc252a4](https://github.com/VladimirMarko/conaled/commit/3dc252a43a42274ace5435c546a7fefec1aa6523) | Direct generation and imported rows share a checker. Typed stack branch execution preserves the chosen transition. | One bad row is enough to reject. The first two live calls use three phase comparisons and two bit tests. The host plans and iterates. |
| [#1090 algebra](inverse-specialization.md) [7a6f947a](https://github.com/VladimirMarko/conaled/commit/7a6f947a95e09cdbbe963fd2bf466d3d40e57096) | A checked group exponent allows inverse by powers, including a scoped argument. | XOR's exponent fails for cyclic addition on the same four values. Computing a fifth power with sharing cuts 182 stack instructions to 80. |
| [#1112 model extensions](language-programme/restore/combined.md) [8db319d5](https://github.com/VladimirMarko/conaled/commit/8db319d55f615bdea9526c76efe1c4f7ce358027) | A separate experiment recovers both direct recipes under binders. Replay checks 261 entries. | Both simple extension orders lose laws. A changed product still needs a decoder proof. Direct proofs were shorter. |
| [#1478 missing readout](packet-readout.md) [e8b4354a](https://github.com/VladimirMarko/conaled/commit/e8b4354a45728040c5205bed87f6270fa0f885a0) | A two-entry function upgrades the packet outputs without changing the transition rows or adding per-letter work. | A policy change invalidates the function. An incompatible pair of requirements on one fork key rules out every such function. |
| [#1479 origins](packet-origins.md) [ad53549c](https://github.com/VladimirMarko/conaled/commit/ad53549c8766dd4f8f08133e828fa30420ac1002) | Number source slots before expansion and carry the selection through reversal. Retain a mark and slot with the matching source for compact explanations. | Erasing too soon loses the slot. Reusing it after a source shift or inserting under a binder can select the wrong evidence. |
| [#1480 interruption](packet-resume.md) [a5271132](https://github.com/VladimirMarko/conaled/commit/a5271132ff3bc14b4cfb5a73502ecf72bda2e877) | Terminal and one-letter equations force the fold. From ready, n letters need 2n + 1 physical ticks. Queue balance needs the pending sum correction. | Equal final phases can require different repairs after deletion. Signed weights need separate progress evidence. |
| [#1481 sharing](packet-sharing.md) [bab7c21f](https://github.com/VladimirMarko/conaled/commit/bab7c21f77d58685a8c98f94b7da831b7ff326d1) | Check all eight keys before ranking. A changed annotation permits branch cache reuse while exact requires refreshed evidence. | On 16 requests a shared function made 32 calls, a bound value 16, a passed vector eight and a delayed table 128. Copying a draw breaks a joint observation. |
| [#1487 order](packet-order.md) [49854269](https://github.com/VladimirMarko/conaled/commit/49854269fad22c2d51bd88b58de18064ada4e965) | Bounds for all permutations and independent enumeration of grouped orders agree on the fixed decoder. | Two states are impossible. Four require 102 tests. At eight, two 98-test orders choose different winners. |
| [#1483 transport](packet-scale.md) [a1a9bd44](https://github.com/VladimirMarko/conaled/commit/a1a9bd4494a65adfa14476e432ccb177395245a5) | Two edits calculate cubic future equality in every commutative ring. Transport one letter through all physical cuts. | The same 28 instructions have different primitive costs. At scale zero the update equation permits a wrong derivative. Equal axes hide mixed outputs 0 and 3. |
| [#1484 maintenance](packet-maintenance.md) [8f59f0e8](https://github.com/VladimirMarko/conaled/commit/8f59f0e8e3222c491e2db062f1a24bbdf22159f4) | Twelve fresh maintainers, four setters, fourteen successful separate installations. Both change orders pass. | Seven failed submissions and three advice runs are recorded separately. A stale same-typed checkpoint produced the correct final fields and wrong replies. |
| [Migration](packet-migration.md) [66a5e293](https://github.com/VladimirMarko/conaled/commit/66a5e293530dd556b3c7725acfb5868e707b78aa) | Six probes decide reachable replacements. A left inverse at intermediate saves suffices to split a batch. | One old phase splits three ways. A frozen answer can still be recoverable when reopening fails. |
| [Planned upgrade](packet-reserve.md) [be44846c](https://github.com/VladimirMarko/conaled/commit/be44846cbe77844682eb48bb35727f5a690f17cf) | Retaining the old phase, the largest row gives the minimum tag alphabet for the exact new code. | Three values require two block executions per letter in this implementation plus indexing. Unknown literal requests defeat every finite bound. |

## Work that still needs evidence

* [Installed projects (#1424)](https://github.com/VladimirMarko/conaled/issues/1424).
  Bind the checked provider, proof dependencies and layout to what a
  separate loader executes. Reject a substituted implementation with
  the same types before serving a command. File hashes and the present
  import tests alone do not establish that square.
* [Streams and parsers (#1425)](https://github.com/VladimirMarko/conaled/issues/1425)
  with [recursion (#109)](https://github.com/VladimirMarko/conaled/issues/109).
  For a recursive grammar, exhibit a sufficient finite observation or
  infinitely many distinguishable histories. Then supply a delivery
  bound or a counterexample on the compiled schedule. The finite list
  of production prefixes is the first missing input to this method.
* [Proof repair (#1426)](https://github.com/VladimirMarko/conaled/issues/1426)
  with [operation recovery (#1422)](https://github.com/VladimirMarko/conaled/issues/1422).
  Change a selected rule and its vocabulary under a binder. Recover
  the intended occurrence and transport its law or identify the first
  conflicting use. Check the repaired client independently. A finite
  readout search alone supplies neither the intent nor a decoder proof.
* [Decoder orders (#1420)](https://github.com/VladimirMarko/conaled/issues/1420).
  Change the labelled matrix and tie policy. Supply a checked lower
  bound and an executable winner under the new cap, or rule out the
  requested witness. The six groups and current certificate are specific
  to these columns.
* [Native sharing (#1455)](https://github.com/VladimirMarko/conaled/issues/1455).
  Trace both consumers of one closed initializer through generated
  code and count allocations. The packet call counts cannot guarantee
  that the backend evaluates an unrelated initializer once.

Keep the direct interface and the separate research entry points.
In the harder trial the ordinary author changed 17 items and
the assisted author 16, counting declarations and the local attribute.
Both proved concatenation. The released
[stored service](../../SquareKit/StoredService.lean) packages this
argument and uses only the forward codec law at intermediate saves.
The trials involved agents who could consult the supplied examples.
They do not establish a general author productivity advantage for
advice or a case for new syntax. An author who needs an arbitrary
later observation must still choose the history contract. Even a
perfect search procedure cannot recover a word that was discarded.
