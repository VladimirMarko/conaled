# Precomputing the ordered products

[Ordered recognition](ordered-recognition.md) tabulates each segment on all
q incoming states. For [#1150](https://github.com/VladimirMarko/conaled/issues/1150), freeze that machine, its numbering and an enumeration of
the entire future alphabet. Move composition to a setup phase. With k codes, storing a k by k product table and k decoders of
length q reduces each 3q-event composition to two indexed reads. Do this only when the size of
the generated submonoid and the number of observations justify it.

## From the old summary to the new one

[Supply a representative word](../../Applications/Incremental/Ordered/Dictionary.lean) for each code, codes for one and each letter,
and a proposed multiplication table. Run each representative through the
actual transition summary. The finite check tests distinctness of those
vectors, one, agreement on the entire alphabet, and both sides of every
product. Decoding reflects equality, so the monoid laws follow from the
existing vector laws. Every code decodes to the action of its representative.
Conversely the homomorphism calculation on words covers every possible
effect. This certifies exactly the generated actions even if the supplied
recipe came from guessing. With redundant representatives this checker will
reject a usable but larger table. In fact `generated_le` bounds the
number of codes in any other accepted dictionary from below. Map each
representative to its code there. Equality would imply equal actions
and hence equal original codes.

Use that monoid in the existing ordered tree and compose the Boolean observer
with decoding. The old history theorem and the homomorphism calculation give
recognition for any list of edits, hence for any prefix. The proof does not
require an enumerated alphabet once the dictionary has been certified.
For a fixed machine reuse both tables across starting states, replacements,
and new words. A new word needs a new tree. Only transitions and state
numbering affect the stored data. If changing nullable alone, transport
the validity proof to the new machine and install its new observer.

[A reverse product](../../Examples/TransitionCodes.lean) fails on reset and advance. A two-code proposal using
only identity and advance fails even on a workload starting at two keeps.
Changing the second to reset gives the same Boolean now. After changing
the first to advance, only the history omitting reset accepts. Checking
only the initial letters would accept the wrong proposal.

## Families

For the counter modulo q ≥ 2 there are q rotations and q constants.
A reset erases the previous rotation. For a constant followed by a
rotation, add that rotation to the constant. Use empty through q−1
advances as representatives and prepend a reset to obtain the other half.
Padding fixes additional states under every letter. From start zero those
states are redundant. Every transition code can send a given start to at
most one destination. Surjectivity therefore forces q ≤ k if all states
are reachable from that start. Always compare the padded case with the
two-state machine as well.

The lamp family has r pairs of states. Keep does nothing, advance toggles
the bit of pair zero only, and the third letter rotates the pairs down by
one. A full tour can toggle any subset. Follow by any rotation. A word
acts by a mask on the original pair numbers and a shift. Shift the second
mask back to the original numbering before XOR. This gives r·2^r codes
on 2r states. For r=4 the executable check accepts all 64 actions in the replay.
A separate kernel proof checks explicit routes to all eight states
from zero. The generic theorems require a successful check. We have
no certification here that these recipe families pass for every size.

These are transition monoids of supplied machines. Equality in all
two-sided contexts at the chosen start may identify distinct actions,
as when starting in a fixed extra state of a padded machine. Then every
word rejects and the syntactic monoid has one element.

## Price of checking a recipe

Use the [original units](ordered-recognition.md) throughout. Count logical
events, with word-size codes and masks, indexed letters, constant-time
modular addition and rotation. Use a fixed allowance for every comparison,
including unsuccessful equalities that stop early. Ignore loops, tags,
packing, reference counting and test harnesses. These are explicit model
prices and branch counts. No claim about physical runtime or peak allocation.

Let a be the alphabet size and R the total length of all representatives.

* Charge 1+2a+10k²+4k+5R to supply the recipe. One identity, selection
  and dispatch per letter, ten events per product for splitting both
  codes, rotating or adding, XOR, packing, writing and indexing, four per
  code for the row and representative headers and setup, five per
  representative letter for construction including mask testing and list
  splicing. This prices the two supplied families. An external search for
  generators would be additional.
* Charge k(q+2)+R(3+5q) to build the decoders. Read each word, store the
  vector reference and allow an identity vector. Each letter uses a list
  read, map write and fold read, q transitions, q writes and a 3q join.
  This overcharges nonempty words by an identity and one join because
  FreeMonoid.prodAux starts from the first vector.
* Check distinctness on k² pairs at 2+3q+1 each for two vector lookups,
  two reads and equality per entry, and code equality. Identity costs
  2+4q for unit, vector, construction and comparison. Letter checks cost
  a(3+5q) including alphabet access, code, vector, tabulation and comparison.
  Product checks cost k²(5+6q) for two product accesses, three vector
  accesses, composition and comparison.

The recipe keeps k word references and R letters during preparation.
The installed dictionary needs one unit, a code function covering the alphabet,
k row references, k² code cells, k vector references and kq state cells.
Generated vectors can be reused by reference. An intermediate mapped word of length L
can retain L vectors of width q. Each annotated tree node now holds one
code. Write n for word length, E for edits, O for E+1 observations,
j for max(n−1,0) initial joins and J for the sum of replacement joins.
Keep the same shape, widths, list reads and output charges. Replace
transition tabulation, table joins and final lookup by max(1,n)+E letter
or identity accesses, 2(j+J) row and column reads, and 2O decoder and
state reads. The cold total adds preparation once.

## Replay and decisions

In the [development shell](../../README.md#development-environment)
run `lake build Examples.CodeWork`, then pass the following to
`lake env lean --stdin`.

```lean
import Examples.CodeWork
#eval Examples.CodeWork.display
```

[Repeat the original eleven trials](../../Examples/CodeWork.lean) in order. Then use the same early edits
with 30 and 62 fixed extra states, quadruple the horizon for the eight-state
counter, and use four lamps with the original early edits. Each line
reports q, k, n, E, setup, use including the initial upload, cold total,
fresh, suffix and vector tree. Check the decoded tree against the original
machine initially and after every edit. Computing the oracle, comparing
counts and displaying the rows are outside the charge.

```text
[2, 4, 0, 0, 736, 8, 744, 2, 4, 8]
[2, 4, 2, 2, 736, 58, 794, 24, 42, 79]
[2, 4, 16, 32, 736, 1710, 2446, 1186, 3316, 2393]
[2, 4, 256, 32, 736, 6110, 6846, 17506, 51076, 8985]
[2, 4, 256, 32, 736, 6110, 6846, 17506, 2116, 8985]
[2, 4, 256, 32, 736, 6110, 6846, 17506, 2276, 8985]
[2, 4, 256, 32, 736, 6110, 6846, 17506, 2084, 8985]
[2, 4, 256, 32, 736, 6110, 6846, 17506, 51076, 8985]
[8, 16, 256, 32, 26506, 6110, 32616, 17506, 51076, 21639]
[32, 64, 256, 32, 1428466, 6110, 1434576, 17506, 51076, 72255]
[8, 16, 16, 32, 26506, 1710, 28216, 1186, 3316, 5543]
[32, 4, 256, 32, 6346, 6110, 12456, 17506, 51076, 72255]
[64, 4, 256, 32, 12330, 6110, 18440, 17506, 51076, 139743]
[8, 16, 256, 128, 26506, 14462, 40968, 66946, 198916, 48231]
[8, 64, 256, 32, 392746, 6110, 398856, 17506, 51076, 21639]
```

On the 256-letter head trial (32 changes), the two-state case wins at
6,846 against 8,985 for vector composition, 17,506 for scanning and 51,076
for replay. Changing only the edit position to the last letter leaves the
code bill unchanged while suffix replay wins at 2,116. At 16 letters, even
the vector tree beats codes by 53 and scanning wins. Padding to 32 states
raises the code total to 12,456. Removing those unreachable states can be
a better optimization than changing representation.

At eight states and 16 codes, pay 26,506 once, 3,326 per word of length
256 and 87 per edit. The corresponding vector tree pays 12,775 and 277.
An independent word with the same dictionary avoids setup. On a single
word the code tree first beats the vector tree at edit 90
(17,057 < 190·90). It wins at 128 head edits and loses at 32. At the
same state count with 64 lamp codes, even generating and checking the
table costs 392,746. Count possible actions before constructing the
quadratic product table.

[Amarilli, Jachiet and Paperman](https://arxiv.org/pdf/2102.07728v2#page=6)
fix the language and use a word RAM. The binary tree still visits a
logarithmic path with either representation. Treating a finite product as
constant-time there does not imply free setup across machines. These
trials compare concrete costs of supplying that operation when the
machine can change between runs. They give no lower bound on other
representations or machine-specific algorithms.
