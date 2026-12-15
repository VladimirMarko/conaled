# Reading a letter without expanding the program

Consider an author writing a body D that uses a local variable t and
an outer variable y. Start with D₀ = ty, then write Dᵢ₊₁ = DᵢDᵢ.
Call the local binder on x with body D₆₄. This binder doubles x
and calls the body twice, feeding the first result into the second.
Writing k = 2⁶⁴, the word is

    ((x x y)ᵏ y)ᵏ

At singleton inputs this has k(3k+1) letters. Reversing the order
in D₀ gives the same length and changes the first letter for x ≠ y.
Position k+1 in the original gives y. Truncating the position to
64 bits would return x at position one.

The [ordered consumer](../../../../experiments/expressions/ordered/Query.lean)
uses 131 concatenations for either program. One index handles every
position for fixed inputs. The network can also serve different inputs.
The [earlier length consumer](../named/README.md) shares closed rows.
An open row like D₆₄ still receives a slot assignment at each call.
Expanding the repeated calls under that assignment would defeat
the purpose of keeping the rows.

## From an author to a network

1. The [shared reader](../../../../experiments/expressions/named/UseTable.lean)
   checks the reachable references against the imported declarations.
   [Generation](../../../../experiments/expressions/ordered/OrderedRows.lean)
   uses one definition per selected row. A second pass checks the actual
   definition heads, depths, leaves, immediate uses, assigned row numbers
   and chosen root. The captured terms and law remain author choices.
2. A [link](../../../../experiments/expressions/ordered/Link.lean)
   stores its scoped tree, an equation about the author declaration and
   a procedure taking port references to a network extension and result
   port. For each row, the soundness proof assumes a catalogue entry
   associating its number with that exact tree and scope. Build the
   catalogue after the rows. Then prove each row's obligations once,
   referencing earlier theorems. The catalogue and proofs play no role
   in runtime lookup. The verifier checks the resulting row uses.
   It leaves proof of the catalogue obligations to Lean.
3. The [cache](../../../../experiments/expressions/ordered/Cache.lean)
   belongs to this one build. Capture every reference newest first,
   including both external ports. A local emits a gate to double its
   seed, then extends the original environment separately for each call.
   A weakening discards the newest slot. A hit requires the same row
   number and the same ordered tuple. Equality of references suffices.
   No equality on the payload type is needed.
4. Each stored result represents its row evaluated under the values of
   its captured references. The [existing wiring laws](../../../../Examples/WordNetwork.lean)
   keep these facts true through every gate allocation. At a hit, the
   catalogue fixes the tree and capture is injective. Each reference
   has a unique value in the current network, which identifies the
   assignment used for the stored result. The proof works for every
   binary operation without an associativity hypothesis.
5. Apply this result to concatenation. The
   [index laws](../../../../Examples/WordLookup.lean) give the total
   measure and exact optional letter at every natural position for
   arbitrary lists. `plan_query` compares these lookups with the compiled
   plan on every pair of lists and every saved stack. For the author's
   binary words, `query` compares the lookup with the installed run.
   The network computes the result. The stack passes through unchanged.

The source statement `admission` assumes successful comparisons on
the supplied snapshots. These checks run in the replay. Binding the
inspected environment to the executing declarations in a kernel proof
remains [#1088](https://github.com/VladimirMarko/conaled/issues/1088).
The consumer specializes to the checked two-iteration recipe.
The original compiler and independent ordinary selection remain usable.

## What the sharing costs

The [generator](../../../../experiments/expressions/ordered/generate.py)
changes only the example and its helpers in the scoped law file.
At four and 64 doubling steps the two orders have the same counts.

| Item | 4 | 64 |
|---|---:|---:|
| Whole author file, bytes | 9,329 | 13,393 |
| Emitted Lean project, bytes | 51,067 | 72,606 |
| Selected rows, catalogue and proofs, bytes | 3,296 | 26,887 |
| Reachable rows | 9 | 69 |
| Named uses in those definitions | 12 | 132 |
| Row requests including root | 24 | 264 |
| Misses and retained results | 15 | 135 |
| Hits | 9 | 129 |
| List entries visited | 71 | 4,751 |
| Reference comparisons charged | 44 | 584 |
| Tuple cells constructed | 68 | 788 |
| Tuple cells held at end | 42 | 402 |
| Binary gates | 11 | 131 |
| Bits in positive gate widths on singleton inputs | 62 | 8,582 |

Each D row runs under two bindings. Each doubling requests its child
twice under each binding, with a hit on the second request. With n
doublings, the two applications each emit n+1 joins, plus one gate
for the seed. These counts describe the generated family. They do
not bound all programs of that size.

The cache charges a full tuple comparison on a matching row number,
even if the comparison exits early. Each miss keeps its row number,
tuple and one result. The list retains all misses through construction.
A caller can keep only the plan and root afterward. Tuple counts
exclude closure allocation and the cost of applying the environment
to individual slots. The gate count charges each binary operation
once and each gate stores two ports. The measurements describe logical
work and storage. They omit object headers, runtime sharing, arithmetic
bit costs, compilation and proof checking time.

## What happens when inputs change?

The [position checks](../../../../experiments/expressions/ordered/Probe.lean)
compare singleton results with a separate arithmetic calculation.
Take the position modulo 3k+1. In the original order the last letter
of each block is y. Earlier letters follow xxy. In the reversed
order the first letter is y, followed by repetitions of yxx.

Fresh preparation measures the two payloads and fills one row per
gate. Lookup tests the root width first. An in-range query follows
one path, comparing widths and possibly subtracting the left width.
At n = 64 the first position visits 131 gates in the original order
and 65 in the reverse. A miss past the end takes zero gate visits.
The last lookup in the payload list still costs up to its length.

[Rebinding](../../../../Examples/WordRefresh.lean) both singleton
payloads with their bits flipped skips all gates under a constant
summary. Making both payloads empty scans and updates all 131.
The same trials also check the location cache. Its coefficient table
costs another 131 rows. Each request reads both list lengths. A miss
scales the root width and the necessary child widths using the two
lengths. A hit at equal lengths and position saves the descent.
A saved address indexes the current payload, even if its letters
changed. A cached out-of-range result skips list indexing entirely.
Replacing the program requires a fresh layout and
memo here. See [#1089](https://github.com/VladimirMarko/conaled/issues/1089)
for the separate problem of validating rewired graphs.

## How much can sharing save?

Two effects pull in opposite directions.

* [Two presentations](../../../../experiments/expressions/ordered/Factored.lean)
  have the same tree. Each successive level uses t and a weakened
  local whose seed is x. Writing that local inline allocates a fresh
  reference at each invocation. The next body then misses the cache
  even when its seed has the same meaning. At six levels we counted
  381 gates and 157,438 row visits. Naming each weakened local gives
  it a closed key, reducing the counts to 21 and 424 respectively.
  Both yield width 638. Test automatic naming of such sites before
  investing in a dictionary for port equality.
* [Nested doubling](../../../../experiments/expressions/ordered/Bound.lean)
  uses d locals, starting with x, seeding each inner local with its
  nearest slot and ending with the newest slot. At each step the
  exponent of two in the length multiplier changes from a to 1+2a.
  Starting at zero gives 2ᵈ−1. Every binary concatenation can at most
  double the greatest prior width. On singleton inputs with the empty
  neutral port every network in this representation therefore needs
  at least 2ᵈ−1 gates. The [six-local installation](../../../../experiments/expressions/ordered/Nested.lean)
  requires 63 and emits 63. This is a theorem about the mathematical
  grammar. The reader has a finite depth budget and a target with
  primitive iteration could have different costs.

## Design and replay

The [brief](brief.md) asked for three independent assessments. The
[semantic analysis](semantics.md) motivated retaining every slot.
The [scope control](../../../../experiments/expressions/ordered/Scope.lean)
holds the newest reference fixed and changes an older one that the
row returns. The [cost analysis](cost.md) supplied the separating
families. The [alternatives](alternatives.md) include validating a
fixed schedule. Keep the growing network for now because its existing
extension laws suffice and we can drop the build cache. A separate
schedule could help when repeated builds need independent validation.
No claim of best placement or runtime speed follows.

Run `bash experiments/expressions/ordered/replay.sh` in the project
shell. The [small trials](../../../../experiments/expressions/ordered/Small.lean)
compare independent selection, direct execution and ordinary compiled
execution with a nonempty tail. They compare every letter, the end
and the next position for five input pairs in each order. The large
trials skip expansion. The replay also checks two type-correct
alterations, a redirect to an equal alias and a colliding key. Both
must fail inspection. A different proof application must fail the
existing law check. For changes to the shared picker also run
`bash experiments/expressions/named/replay.sh`.
