# What should we keep before a planned upgrade?

The [migration test](packet-migration.md) found an old phase with
three possible replacements. An old checkpoint without more evidence
can be impossible to upgrade. If the next grammar and observation are
already known while reading the input, the compiler can calculate
exactly how many extra tag values suffice.

## Try it

```sh
lake build Examples.PacketReserve
lake env lean --stdin <<'LEAN'
import Examples.PacketReserve
open PacketReserve PacketMigration PacketParser.Quotient PacketReplay
open FiniteGrammar.Migration
#eval width (packet false) oldView extension Mode.exact.view
#eval width fork oldView fork Mode.branch.view
#eval width fork oldView fork Mode.exact.view
#eval pre [false]
#eval pre [false,false]
#eval pre [false,false,false]
#eval PacketReserve.next [false]
#eval PacketReserve.next [false,false,false]
#check PacketReserve.planned
#check PacketReserve.arbitrary
LEAN
```

## The cost question

Preserve the installed phase number and the closed bit. Permit one
additional register with the same finite alphabet at every phase.
The receiver knows the old code, tag and installed tables. It needs
the **exact new phase**, even on a closed record. This is stronger
than observing only a closed answer. We count distinct values of the
extra register, excluding table storage. There is no charge here for
bits or physical layout.

For each old code n, list the distinct new codes reached by words
that give n. Let k be the largest list size. Store the index of the
new code in the list for n. Read it back by indexing the same list.
The same tag may mean different things at different old phases.

[GrammarReserve](../../Applications/Languages/GrammarReserve.lean)
proves both bounds.

* `fits_iff` checks the finite maximum. `bounded` and `recorded`
  show that on actual words the tag is in range and recovers the new
  code. The default on a corrupt index has no guarantee.
* `minimum` allows any tag function of the entire word. For fixed n
  the decoder applied to all its available tags must cover the whole
  list of distinct new codes. Fewer than k tags cannot work, even
  with unlimited time to compute them.

The lower bound concerns storage at a cut. By itself it gives no
procedure for updating the tag. Here the code pairs have a stronger
property. Both sides advance deterministically from the code and a
letter. Recover the second code, advance the two, then attach the
index in the **new** row. `update` needs just the two letter laws.

## Check the actual execution

[PacketReserve](../../Examples/PacketReserve.lean) uses two compiled
transition tables, one for the old branch view and one for the requested
new view. Each transition calls the respective command block
on its own code. The host handles indexing, packing and sequencing.
`prepares` proves the letter and old readout obligations through the
installed tables. `retained` compares the actual pre-upgrade history
against the old direct service, including its residual and the budget.
`planned` compares the delivered old replies with the source replies,
switches the checkpoint and checks two batches against the new source
from the already consumed word. The implementation never replays that
word. The comparison retains the new disk fields.

Take the change adding 00 and requiring an exact witness. The four
rows have lengths 1, 1, 1 and 3. On 0, 00 and 000 the old live phase
is always 3 and the tags are 1, 2 and 0. Appending 0 after the upgrade
from 0 gives success (true,true) and fields (true,3). Starting from
000 gives failure and (true,7). A single bit of extra state cannot
handle the whole release. Three values do. With the separate fork
grammar, retaining the same branch view needs only one value, so
omit the register. Changing to exact needs two.

This example has six reachable pairs of live codes. The rectangular
layout with four old phases and three tags would offer twelve slots.
It is optimal for the stated alphabet question. A different layout
could omit unreachable pairs. Precomputing the lists would store six
new indices and row boundaries. The reference implementation computes
the lists from the grammars. Its lookup and reattachment work is
additional to two block executions per consumed letter. One old
block suffices without preparation. Prefer that path when migration
is known to be unambiguous, or refusal at a split is acceptable.
Recompute the lists when either grammar, numbering or view changes.
An already emitted tag still needs its own versioned decoding table.

## If the release is unknown

Let a future request ask whether the current word equals any one
literal. `unannounced` considers increasingly long words of zeros.
They all give the old dead residual. If every later literal query
could be answered, any two of these words would have to get different
tags. A finite alphabet fails by counting. `arbitrary` instantiates
this argument with legal one-production grammars. Even the immediate
exact mark would answer the literal query.

The order of the choices matters. Each announced grammar admits a
finite calculation. No fixed finite reserve anticipates all grammars
on unbounded histories. Supply a bounded change family, keep enough
source information, or allow migration to refuse. This is a limit
on the observation itself. More search cannot repair it.
