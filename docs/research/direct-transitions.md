# When a product table is optional

With four pairs of lamp states, 256 letters and 32 early edits,
direct composition costs 9,950 events. [Precomputing products](transition-codes.md)
takes 398,856 from cold or 6,110 with the dictionary already available.
The machine has just eight states. Its 64 distinct actions make table
preparation expensive. Here the program that generates a table entry
also gives us a way to skip the table.

## What composition needs

For a [direct implementation](../../Applications/Incremental/Ordered/Direct.lean),
map letters into a monoid and supply an application operation on states.
The identity must preserve a state. Applying a product must apply the
left segment first, then the right. Each letter must implement the
specified machine transition on **every** state. Tabulation therefore
defines a monoid homomorphism to the existing table monoid. The free
monoid law transfers agreement on letters to agreement on all words.
Now apply the ordered substitution law for every finite edit history.

The proof uses tabulation. The controller stores only direct actions
and applies the root to the requested start. No enumeration or
injectivity is required. In particular a one-state counter can have
distinct action tags whose observations always agree.

## Rotate the second mask

In the [lamp machine](../../Examples/TransitionCodes.lean) a state is a
pair index i modulo r and a bit, with r positive. Reset subtracts one
from i. Advance toggles the bit at index zero. Keep does nothing.
For any segment, store a net shift a and a mask X of r bits **indexed
by the incoming pair**. Subtract a and toggle when X[i] is set.
Consequently a segment (a,X) followed by (b,Y) acts by

```text
shift = a+b mod r
mask[i] = X[i] xor Y[i−a mod r]
```

[DirectTransitions](../../Examples/DirectTransitions.lean) computes the
second summand by rotating Y left by a places. The bit access lemma
checks the wraparound. Two toggles cancel. The resulting action is
faithful since the output pair at zero recovers the shift and the
output bit on each zero-bit input recovers its mask bit. Identity and
associativity follow from application. With four pairs starting at
state zero, advance then reset yields 7 and reset then advance yields 6.

The counter control stores either a shift or a constant. A subsequent
constant wins. A subsequent shift adds to either payload with modular
addition. A constant zero implements reset. The action also works on the
two-state toggle machine by changing the acceptance test. In padded
machines apply the same action to the original states and fix every
extra state. The typed calculation covers every positive plain counter size
and every padding width for the earlier family with at least two original states.

## A common bill

Use the same valid substitutions, observation after initialization
and after every edit, and [word and tree costs](ordered-recognition.md#costs-and-choice).
All logical operations below assume state numbers, positions and counts
fit in words. Charge the same constant transition price to the reference
machines as before. The monoid operations and machine parameters are
supplied code. No per-machine data or decoder needs preparation.
Initial upload and all initial joins are charged.

For n letters, E edits, J replacement joins, j = max(n−1,0), O = E+1,
the tree shape, label writes, tests and outputs common to the two
action trees cost

```text
3n + 3 max(1,n+j) + j + 2E + 8J + 2O.
```

Add one emission for each of max(1,n)+E leaves or empty actions,
one composition per j+J and one application per O. The following are
fixed allowances, including branches that can short-circuit.

| Action | Emit | Compose | Apply |
|---|---:|---:|---:|
| Shift or constant | 2 | 4 | 2 |
| Same with padding | 2 | 4 | 4 |
| Shift and mask of p words | 2+p | 3+5p | 8 |

For counters charge a tag and payload at a leaf, two tag inspections,
a modular addition and packing at a join, and a tag inspection and
addition at observation. For padding allow two more for selecting
the summand and converting the index. For lamps charge letter selection
and shift plus the mask writes. Charge modular shift addition, rotation
offset calculation and packaging plus **three units per limb for a
packed rotation and two per limb for XOR and storage**. This is a
parameterized price for a rotation primitive. Changing its implementation
can change the conclusion. At the root allow two operations to split a
state, modular subtraction, mask indexing and bit test, bit addition and
two operations to recombine. Indexing assumes random access to mask
words.

A tree retains one action per segment plus the original structure.
Allow two words for a counter action and 1+p for a lamp action with
p = ceil(r/64). Joining can require another p-word rotated mask.
Each point edit creates one leaf and J for that edit in new interior
nodes, sharing untouched subtrees. The checked route retains a single
index per segment plus its dictionary, including k² product entries
and k vectors of q states. It needs room for an index into k entries.
A bound on the number of codes for full actions does not price applying
or representing a code. These are logical sizes. Lean's arbitrary-width
bit vector operations, allocation and elapsed time are unmeasured.

## Replay

[DirectWork](../../Examples/DirectWork.lean) checks recognition at each
observation against the machine and compares the number of replacement
joins with the vector tree. The crossing case also checks each exact
state against a left fold of the machine transitions.

```sh
direnv exec . lake build Examples.DirectWork
printf 'import Examples.DirectWork\n#eval Examples.DirectWork.display\n' | direnv exec . lake env lean --stdin
```

Read each row as states, letters, edits, replacement joins, direct,
fresh, suffix, vector, then warm and cold dictionary costs where tested.
The first fifteen rows repeat the [dictionary replay](transition-codes.md)
in order. The next two repeat early edits with 64 and 65 pairs.
The last row prefixes five observed state numbers to the cost row.

```text
[2, 0, 0, 0, 9, 2, 4, 8, 8, 744]
[2, 2, 2, 2, 68, 24, 42, 79, 58, 794]
[2, 16, 32, 128, 2044, 1186, 3316, 2393, 1710, 2446]
[2, 256, 32, 256, 7420, 17506, 51076, 8985, 6110, 6846]
[2, 256, 32, 256, 7420, 17506, 2116, 8985, 6110, 6846]
[2, 256, 32, 256, 7420, 17506, 2276, 8985, 6110, 6846]
[2, 256, 32, 256, 7420, 17506, 2084, 8985, 6110, 6846]
[2, 256, 32, 256, 7420, 17506, 51076, 8985, 6110, 6846]
[8, 256, 32, 256, 7420, 17506, 51076, 21639, 6110, 32616]
[32, 256, 32, 256, 7420, 17506, 51076, 72255, 6110, 1434576]
[8, 16, 32, 128, 2044, 1186, 3316, 5543, 1710, 28216]
[32, 256, 32, 256, 7486, 17506, 51076, 72255, 6110, 12456]
[64, 256, 32, 256, 7486, 17506, 51076, 139743, 6110, 18440]
[8, 256, 128, 1024, 17404, 66946, 198916, 48231, 14462, 40968]
[8, 256, 32, 256, 9950, 17506, 51076, 21639, 6110, 398856]
[128, 256, 32, 256, 9950, 17506, 51076, 274719]
[130, 256, 32, 256, 12793, 17506, 51076, 278937]
crossing [0, 1, 2, 0, 128, 130, 65, 4, 26, 2358, 794, 1267, 53917]
```

On the last input, 64 resets move pair 64 to zero. Replacing the
final keep by advance toggles the bit of incoming pair 64. This sets
the first bit in the **second** mask word. Changing the first reset
to advance moves the final toggle away from that input. Two more
edits end with 65 resets and the original state. The other two wide
rows isolate the cost of an extra limb at fixed tree shape. It adds
288 leaf writes and five units at each of 511 joins, or 2,843 in all.

For 256 letters and 32 early edits, direct counters beat the scan,
suffix and vector tree even at two states. At 16 letters fresh wins
over direct by 858. At 256 letters editing the final position,
suffix replay wins by 5,304. With a dictionary already paid for, a
lookup beats either direct composition here. For a cold dictionary,
the savings must first repay setup. At 256 letters every valid edit
uses eight joins. Direct minus warm dictionary then equals
`766 + 17E` for an unpadded counter and `2048 + 56E` for four lamp
pairs. At eight states the first strict cold wins for the dictionary
are edits 1,515 and 6,977 respectively, by `compare_counter` and
`compare_lamps`. These are pairwise comparisons. A suffix that stops
early can beat both.
