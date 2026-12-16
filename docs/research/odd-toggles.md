# Cancel toggles at each join

[Event lists](sparse-toggles.md) retain two toggles at a position even
when their combined action is the identity. Keep only positions with odd
multiplicity. For 256 consecutive toggles followed by 32 edits, this
reduces the total bill from 87,457 to 9,697. On a word that visits all
4,096 positions once the lists never shrink at setup. Maintaining order
raises the bill from 1,478,945 to 2,465,636 there.

## A unique representation

For a positive number r of pairs keep a shift a modulo r and a strictly
increasing list X of incoming positions. [Run the mask](../../Examples/OddTransitions.lean)
on a pair (i, b) by returning position i−a and toggling b exactly when
i belongs to X. To compose (a, X) followed by (d, Y), add shifts and
take the symmetric difference of X and the translate of Y by a.
Indeed i−a belongs to Y exactly when i belongs to the translated list.

Translation can wrap once. Filter Y into the entries j with a+j ≥ r
and the rest, using natural sums. Concatenate in that order, then add a
modulo r. Both parts remain strictly increasing. Every wrapped image is
below a and every unwrapped one is at least a. The ordered merge emits
the smaller head and skips both on equality. Strictness prevents another
copy in the same list. `mem_cancel` and `strict_cancel` establish the
membership law and preserve the invariant. No state table is built.

The resulting action is sequential, and testing **all starts** determines
the mask. Start at position zero to recover the shift from the output
position. Start with bit zero at every position to recover membership.
Strict order then determines the list itself. This gives identity and
associativity from equality of actions. Agreement at a single start or
just on acceptance is weaker. With four pairs, a toggle at one and no
toggle at all agree on both states at position zero for the same shift.

Reuse [direct transitions](direct-transitions.md) on the ordered tree.
`full_history` gives the complete ending state after arbitrary point
substitutions, `recognition` gives the observed answer, and `switch`
compares a represented tree to a fresh dense one. The initial word and
the changed path use the same composition. Four repetitions of advance
then reset on four pairs have zero shift and toggle every position.
Eight repetitions reduce to the identity.

## Charges and space

Use the [same common and baseline prices](sparse-toggles.md#prices).
The canonical route also pays two per letter, three per composition,
six per observation and one cell for an advance leaf. Its additional
charges in [OddWork](../../Examples/OddWork.lean) are as follows.

* For n right entries, w of them wrapped, translating costs 11n+2w.
  The two filters each read, add and compare every entry, writing n
  cells between them. Appending copies w cells with a read and write
  apiece. Mapping reads, adds, reduces and writes n times. This
  allocates 2n+w cells including temporary lists.
* While both inputs are nonempty, read two heads and test less than
  in one or both directions. Write one cell on inequality. Exhaustion
  shares the remaining suffix. Each iteration costs four or five.
  As on the event route, count data operations, with list shape tests,
  recursion and pointer wiring outside the tariff.
* At the root pay three for each entry through the first equality or
  exhaustion, allowing for a toggle as with event lists. A single
  membership test suffices even if many toggles contributed.

The tree has two action words per node plus two words per list cell.
The initial and final sums of list lengths bound live cells from above
because an ancestor can share a suffix with a child. At most r entries
fit at any node. Cumulative cell allocations count only newly created
cells, including intermediates. Each edit also builds one action record
for the leaf and one per join. Old snapshots can retain replaced records.
As before, omit common metadata, stack and allocator costs, counters and
reference checks. The suffix baseline uses in-place writes.

## Same words, starts and edits

```sh
direnv exec . lake build Examples.OddWork
printf 'import Examples.OddWork\n#eval Examples.OddWork.showAll\n' | direnv exec . lake env lean --stdin
```

Start at state zero. On 256 keeps, alternate advance and keep at the
first or last letter (early or late). On 128 repetitions of advance
and reset (shift), or r repetitions (full), alternate reset and advance
at the first letter. On 256 advances (cancel), alternate advance and
keep there, beginning with an unchanged letter. Each run makes 16 pairs
of edits, observing at setup and after each edit.

The first vector repeats the event trial. It contains r, word length,
edits, replacement joins, initial and newly allocated event cells,
initial and subsequent list construction charges, event lookup visits,
event and dense setup, then total event, dense and suffix costs.
The second gives canonical list lengths summed at setup and finish,
setup and subsequent cell allocations, lookup visits, setup and total
cost. Setup includes the first observation.

```text
early [4, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 5374, 7361, 9950, 51076] [0, 0, 0, 16, 16, 3841, 7105]
late [4, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 5374, 7617, 9950, 2116] [0, 0, 0, 272, 16, 3841, 8513]
shift [4, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 5374, 46945, 9950, 51076] [512, 512, 640, 592, 16, 6849, 13505]
full [4, 8, 32, 96, 16, 192, 36, 560, 116, 169, 166, 2505, 2182, 1724] [16, 16, 16, 304, 33, 188, 3164]
cancel [4, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 5374, 87457, 9950, 49545] [256, 263, 512, 80, 16, 6017, 9697]
early [65, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 6905, 7361, 12793, 51076] [0, 0, 0, 16, 16, 3841, 7105]
late [65, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 6905, 7617, 12793, 2116] [0, 0, 0, 272, 16, 3841, 8513]
shift [65, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 6905, 46945, 12793, 51076] [1026, 1026, 1472, 11120, 50, 10821, 76805]
full [65, 130, 32, 224, 522, 4032, 1441, 12144, 2129, 3587, 3503, 24771, 8719, 26002] [522, 522, 721, 6096, 33, 5336, 38744]
cancel [65, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 6905, 87457, 12793, 49545] [256, 263, 512, 80, 16, 6017, 9697]
early [4096, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 101827, 7361, 189059, 51076] [0, 0, 0, 16, 16, 3841, 7105]
late [4096, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 101827, 7617, 189059, 2116] [0, 0, 0, 272, 16, 3841, 8513]
shift [4096, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 101827, 46945, 189059, 51076] [1152, 1152, 1472, 12096, 2049, 10692, 80564]
full [4096, 8192, 32, 416, 57344, 261920, 159744, 785904, 135152, 294913, 3268291, 1478945, 3408483, 1630340] [57344, 57344, 77824, 392976, 33, 495620, 2465636]
cancel [4096, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 101827, 87457, 189059, 49545] [256, 263, 512, 80, 16, 6017, 9697]
```

## When to switch

A late toggle on the long keep word costs 8,513 with normalization,
7,617 with events and 2,116 with suffix replay. Its single position
passes through every right translation. On the four-pair shift word
periodic cancellation helps, yet even there a dense mask costs just
9,950 against 13,505 normalized. For the same word at 4,096 pairs
there are too few resets to wrap the initial list. Normalization costs
80,564, above both events at 46,945 and suffix replay at 51,076.

Each shift or full pair returns to the original word. Starting at such
a boundary with the source available, pay a full preparation and one
observation for the replacement, retaining the old version if needed.
On shift with four pairs, a warm pair costs 2,478 with events, 416
normalized and 286 dense. Rebuilding normalized from events costs
6,849 and first wins over keeping events at four future pairs.
Rebuilding dense from normalized costs 5,374 and first wins at 42.
On full with 4,096 pairs, dense setup costs 3,268,291 and cuts the
normalized pair bill from 123,126 to 8,762. It first pays at 29
future pairs. These comparisons assume a known workload and compare
two choices at a time. They do not supply a forecast.
