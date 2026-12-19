# From a caller's distinction to a stack branch

Start with the [packet specification](packet-parser.md) and the
[calculated classifier](packet-quotient.md). The author supplies a finite
ordered grammar, payload semantics and observer. The direct compiler now
derives the initial register, tests, transition bodies and output table.
On the packet, this removes the handwritten phase and block from the
executable path. The old phase remains a useful independent checkpoint
comparison.

## Replay without discovery

Inside the [development shell](../installation.md) build the importer
and run these queries as separate Lean inputs. No discovery module is
required. The first query intentionally reports an unknown identifier
under `#check_failure`.

```sh
lake build Examples.PacketReplay
lake env lean --stdin <<'LEAN'
import Examples.PacketReplay
open PacketReplay
#check installed_run
#check GrammarTable.stack
#check_failure PacketDiscovery.query
LEAN
lake env lean --stdin <<'LEAN'
import Examples.PacketReplay
open PacketReplay PacketParser PacketParser.Quotient SquareKit.FiniteService
#eval run (executeImage installed) (installed.start,false) interruption
#eval run (executeImage (GrammarTable.direct (packet true) Mode.exact.view)) (0,false) interruption
#eval run (referenceRun (ordinary true)) ([],false) interruption
#eval decide (Linked true false .branch branchImage)
#eval decide (Checks (packet true) .exact .exact badStep)
#eval decide (Checks fork .exact .branch smallFork)
#eval decide (Checks (packet true) .exact .exact
  {installed with outputs := [none,none,some (false,false),none]})
LEAN
```

The [importer](../../Examples/PacketReplay.lean) reads a literal image.
Its four rows contain just three naturals each, the state and its two
successors. The other data are an initial number and four optional marks.
No functions, parser or proofs occur in this image. The first two runs
end at phase 2, closed. The ordinary run retains word 10, closed. All
three return the same six replies. All four mutation checks return false.

| Changed input | Obligation and result |
|---|---|
| Imported theorem parameter | `linked_run` uses `matches_packet d` at the supplied dependency. The branch table passes either policy's semantic check. Pinning the original instantiation rejects the other policy. This checks the argument, not the identity of proof terms. |
| Transition | A new first row for state 1 sends zero to 3 instead of 2. First-match execution shadows the old row. |
| Caller | The small fork merges both accepting words. Requesting exact selection separates them. |
| Tag | Keeping the same production and changing its annotation violates output equality at state 2. |

## What the checker derives

[GrammarTable](../../Applications/Stack/GrammarTable.lean) generates a
row for each live code from the representative residual, including the
dead residual reachable in an open session. Each row becomes a typed
state equality test and an input branch returning a literal successor.
A miss continues to the next row. The final default is zero.
`Valid` checks the actual first-match lookup for both letters of every
in-range code, the output at each code and the initial code. Dead rows
with no effect or redundant tests can pass. This is semantic validation,
not canonical layout validation.

For each input prefix, `step` derives the encoded successor on the
emitted machine and `readout` derives the observation. `stack` also proves
the trace equation and preserves every saved tail. The command service
uses a fresh tail, collects unit events, and reads the output table on
return. The packet layer lets a caller observe exact selection or just
the production, encoded with a false annotation. `Checks` tests the
requested projection after the proposed one on the entire reachable
residual pool. This covers repeated or nullable productions too.
`square` composes those checks with the original command compiler.
`replay` retains the proposed classifier's final number and closed bit
for every history. `installed_run` identifies the literal program with
the independent packet oracle and the original phase map. The native
parser connects through the earlier `ordinary_eq`.

## Bounded query

```sh
lake build Examples.PacketDiscovery
lake env lean --stdin <<'LEAN'
import Examples.PacketDiscovery
open PacketDiscovery PacketReplay PacketParser.Quotient
#eval query fork .exact 1
#eval query fork .exact 2
#eval query fork .branch 1
#eval query (packet true) .exact 2
#eval explain (packet true) .exact .exact badStep
#eval query [([true],(true,false)),([true,false],(false,false))] .exact 1
LEAN
```

[Discovery](../../Examples/PacketDiscovery.lean) tries the branch view
first and exact second. Budget counts attempted views. The caller can
replace the grammar directly in the query. The last query supplies new
words without naming a fixture. Both selected annotations are false,
so even an exact request succeeds through branch. This conclusion
depends on the grammar.

The one-letter fork at budget one returns `unknown` with the attempted
branch and a word witnessing the unmet readout equation. On input 1,
left with annotation true became left with annotation false. At budget
two, exact wins with initial state 1 and four rows. Weakening the caller
to branch selects the three-row implementation with initial state 0.
Both implementations are legal for that weaker caller. For the original
packet the exact query reproduces the installed literal after rejecting
the branch attempt. `query_run` connects any found image and its selected
mode to actual execution. Explanations are diagnostic hints. The checker
can reject a candidate without finding a useful hint. Exhausting a budget
never proves an obstruction. Here `direct_checked` independently supplies
a terminating route for either requested mode.

## Cost and trust

* Ordinary Lean reparses the accumulated word. The author writes the
  grammar and supplies the intended selection proof. This remains useful
  when changing the language outside the finite fragment.
* Direct generation evaluates one classifier and emits one equality
  branch and one input branch per row, plus the default return. For the
  packet there are eight branch nodes. The two consumed letters dispatch
  from states 0 and 1, executing three equality tests and two input tests
  in total. This counts block branches only.
* Supplying a literal avoids proposing an image. Acceptance still needs
  the start check, four outputs, eight successor equations and projection
  over 13 candidate residuals for the packet. These count indexed
  obligations, excluding evaluation of each classifier, decidable
  equality and proof checking. Discovery can construct and check two
  images, stopping after the first success. There is no optimality or
  wall-time claim.
* Image construction, code emission, protocol planning, recursion through
  the command word, event buffering, output lookup and projection are
  host operations. Only the per-letter body is typed stack code. The
  literal executes without search or a grammar lookup. Lean checks its
  relationship to the grammar. CLI output still trusts the host Lean
  evaluator, build inputs and display. A printed candidate copied into a
  new file must pass the importer again.

## Same decoder, fixed order

```sh
lake build Examples.DecoderReplay
lake env lean --stdin <<'LEAN'
import Examples.DecoderReplay
open Applications.Matroid.SyndromeDecoder Examples.MatroidBlockOrder PacketTransfer
#eval (decode p columns (disagreement noise) fixed).toList
#check PacketTransfer.exact_price
LEAN
```

[DecoderReplay](../../Examples/DecoderReplay.lean) asks for a full
permutation, expressed by no repeats and coverage. At any split,
[pruned and witness](../../Applications/Matroid/SyndromeScores.lean)
identify the actual prefix keys with live support, each retained cost
with its convolution coefficient and the returned assignment with a
feasible witness for the final zero coefficient. For any other feasible
assignment, full coverage gives zero syndrome and total price. The
[coefficient bound](../../Applications/Matroid/SyndromeProduct.lean)
then proves that the returned assignment costs no more. This proof
works for signed integer fees.

The identity order at cut six with disagreement fees gives Hamming
distance one by comparison with the previously checked pair and lower
bound. The run returned {5,9}. The theorem allows a different tied
minimizer. Keep the fixed-order checker for #1481 and #1487. The
choice of order, proof of tie compatibility and costs of installation
remain separate questions. No parser search or order optimizer runs
in this query.
