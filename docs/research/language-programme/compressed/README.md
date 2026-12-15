# Looking up a letter in a word too large to write

The sixteen-step [addition example](../addition.md) produces
500,045,128,044,799,860,254 letters on two singleton inputs. A caller
can query the letter at position 2⁶⁴ without producing the earlier
letters. On inputs 0 and 1 this returns 1. Wrapping the index to a
64-bit integer would return the first letter, 0.

## Decision

Use the existing stack compiler. When answers need repeated positional
queries, run the program once to record a network of concatenations.
Bind input words separately, computing lengths and summaries in a forward
pass. Keep direct list execution available. If the only demand is one
aggregate, run the compiled code directly on that algebra and omit the
table.

The [brief](brief.md) asked three independent reviewers to challenge a
measured tree design. Their initial assessments refer to the pinned
project before this experiment.

* The [semantics assessment](semantics.md) distinguished word equality
  from saved reference identity. A second interpretation using tags
  resolves this. A pure tree plus a call count suffices for a weaker
  construction claim. The caller here wants to retain a bounded object.
* The [alternatives assessment](alternatives.md) identified
  [topological binary networks](../../../../Applications/Parallel/PrefixDAG.lean).
  Their gate numbers remain stable, and the type enforces earlier
  children. We keep that specification. Its recursive evaluation can
  revisit a gate through both children. A separate array pass gives
  each gate one stored result. Counting slot occurrences per gate could
  save width updates for sparse queries on changing inputs. The table
  here recomputes all measures for each binding.
* The [cost assessment](cost.md) motivates counting length bits and
  testing outside 64 bits. Its independent model predicts the lengths,
  counts and final query depth. The implementation below reaches them
  on compiled code. Logical sharing remains distinct from runtime
  allocation, and the serialization prices are models.

## Why the table is sound

The [stateful interpreter](../../../../Applications/Stack/Evolving.lean)
uses the old instructions. A primitive may update a store. Its law
requires a related result and preservation of all existing related
pairs. `simulates` lifts this to the typed accumulator and saved stack
for an entire program. `charge` counts additions when each primitive
adds exactly one and structural instructions do not touch the store.

The [network builder](../../../../Examples/WordNetwork.lean) specializes
this result to binary words. Interpret every input slot by any value,
and every gate by any binary operation. Each live reference points to
an input or to an existing gate. Allocation makes a gate referring to
the two earlier operands. All earlier addresses retain their meanings.
`expansion` proves agreement for every assignment and operation.
The compiler's existing theorem for the same code under different
primitive interpretations is important here. Associativity applies to
the expanded lists, where append is associative. The gate structures
can differ.

`saved` checks every typed tail of external references. Interpret an
external slot i by `some i` and a gate by `none`. The original compiled
program returns the saved tags unchanged, forcing the very same
references to come back. This statement is about a fresh network.
It leaves resuming with handles into another network open.

The [forward index](../../../../Applications/Parallel/PrefixIndex.lean)
stores earlier ports, expanded length and an ordered monoid summary
at each gate. The entry for an input is prepared once. `indexed`
relates each port to the list denoted by the original network, with
evidence for both children. The monoid product is justified by
`summary_append`. No assumption that the summary is small is implicit.

[Lookup](../../../../Examples/WordLookup.lean) checks the root length,
then compares the position with the left width and follows just one
child. At equality it goes right, including when the left child is
empty. `View.Valid.get_eq` proves agreement with optional list indexing
and bounds the number of internal gates visited by the table size.
The strictly decreasing gate numbers justify the fuel even if some
children have width zero. `prepare` binds two words to the result
of one build. Replacing either input refreshes every measure. Empty
and equal inputs retain separate slot identities.

## Counts and controls

The [client](../../../../experiments/expressions/compressed/Probe.lean)
checks both groupings at counts zero through four on eight pairs of
words. It compares all positions through two past the last valid
position against direct materialization. A free monoid summary also
checks the entire word in order on these small inputs. At sixteen steps
it compares thirteen positions for both singleton orders against a separate
recurrence. Start with 0101. At each step form two copies of the
previous word followed individually by 0, then sixteen copies of the
previous word. The length changes by L ↦ 18L + 2. The count of 1
changes by Y ↦ 18Y. The oracle descends by division and remainder
using the previous length. It uses no gate information.
The large probe also binds two empty inputs, then a nonempty second
input, and distinguishes a same-length replacement of one of two
equal words. Those changes reuse the stored network.

| Quantity at sixteen steps | Associative grouping | Unrestricted grouping |
|---|---:|---:|
| Compiled instructions | 1,837 | 5,213 |
| Gates constructed | 114 | 290 |
| Length bits including both slots | 4,043 | 10,591 |
| Gates visited for position 0 | 50 | 290 |
| Gates visited for position 2⁶⁴ | 76 | 189 |
| Gates visited for the last letter | 82 | 18 |
| Gates visited one past the end | 0 | 0 |

Both produce length 500045128044799860254 and count 242879062193188503552
on 0, 1. The last letter is cheaper to find in the larger table. The
instruction counts come from the addition study. The other rows are
evaluations of the compiled program and the index. Each lookup incurs
the root check, path visits, left width reads and final payload access.
Within a leaf, list indexing can scan the entire payload. Repeated
queries share the prepared table and still pay for each path.

## Accounting boundaries

* Creating a gate takes two ordered references. A let-bound pair used
  twice gives one shared gate and one consumer. Independent equal
  pairs give two different gates and one consumer. A discarded binding
  can allocate a gate even when the root refers directly to an input.
  The examples in `WordLookup.lean` check these shapes. No pruning or
  interning is included.
* With initial lengths at most B, after j joins every length is at most
  B·2ʲ by induction. Each stored length takes at most bits(B) + j
  bits, counting zero as one bit. Repeated squaring of a one-letter
  word attains j + 1 bits in row j. Arithmetic prices depend on those
  widths. Aggregates are separate, including the cost of acquiring,
  storing and combining them.
* In a compact serial model with two inputs, no neutral port and C
  gates, two fixed-width child addresses per gate take
  2C⌈log₂(C+2)⌉ bits. This gives 1,596 child bits for 114 gates.
  Account separately for the root, framing and payload bindings. A
  general network may also use the neutral port or more inputs.
  Lengths and summaries can be rebuilt. The Lean objects retain rank,
  port tags and numeric fields. These counts concern a possible format.
  No serializer or runtime memory measurement is assumed.
* A full list needs one output cell per occurrence. Repeating a
  reference cannot reduce that requirement. Expanding a doubled empty
  input by following both edges can visit exponentially many empty
  leaves. The direct list runner remains available. A specialized
  enumerator could skip whole zero-width subgraphs. The point lookup
  theorem gives no output-sensitive enumeration guarantee.
* Program construction is separate from execution. The array pass makes
  one push per gate. Allocation and copying can depend on whether old
  arrays are retained. The mathematical cost here counts neither host
  reference counts nor physical copies.

## Replay

Run `bash experiments/expressions/compressed/replay.sh`. The
[independent Python model](cost/control.py) can also be run directly
with Python 3. It implements a separate construction and an ordered
pair count. The large Lean trial uses the single-letter count.
