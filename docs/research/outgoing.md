# Store toggle positions at the output

A reset near the beginning of a word can change the incoming index of
every later toggle. The output positions of those later toggles are
unchanged. With 4,096 pairs, editing a leading reset on a word whose
toggles all lie in the right half costs 15,218 in output coordinates
against 36,340 in [input coordinates](odd-toggles.md). Moving the edit
to the end and placing the toggles first reverses the result.

## Derivation

Take a positive number r of pairs. For shift a and strictly increasing
list X, [the action](../../Examples/Outgoing.lean) first takes i to
j = i−a modulo r. It toggles the bit exactly when j belongs to X.
This uses the existing shift as an offset, with no separately chosen
origin. To compose (a,X) then (b,Y), let k be the final position.
The intermediate one is k+b. The earlier operation toggles exactly
when k is in X shifted by −b. The later one toggles on Y. Hence the
product is

    (a+b, translate(−b, X) symmetric difference Y).

Reuse the ordered wraparound translation and symmetric difference.
When X is empty the result shares Y. This still holds if the left
shift changes. Disjoint nonempty inputs can still require copying
a prefix before a shared suffix.

Testing all starts determines the representation within either
convention. Output position for start zero gives the shift. Any desired
output position j can be tested by starting at j+a with bit zero.
Thus equality of actions determines membership and strict order fixes
the list. In particular both associations of a triple are equal as
records because the actions agree. Allowing a free offset without
normalization would lose this implication.

Between conventions, even the list values can differ. On five pairs,
advance then reset has the singleton zero at entry and four at exit.
Both act identically for every state. Translate X by a to convert back
to input positions. The inverse translates by −a. The two maps give
a monoid isomorphism by agreement on all starts. The ordered fold
and edit law transport through this isomorphism, yielding full states
after any substitution history. Any observation on that state agrees
as well. [Projecting](../../Applications/Incremental/Ordered/Reweight.lean)
the inverse through every node also gives an editable output tree of
the same shape. Earlier snapshots keep their old meanings.

## Charges and replay

Use the [same prices](odd-toggles.md#charges-and-space) for both
representations. The output variant translates the left list using
the negated right shift. Allow two more units at each join for modular
negation, even on empty lists. Reuse the shifted output coordinate at
lookup. Both representations keep a shift and head per action and two
words per list cell. The allocation counts include intermediate lists
and allow sharing at exhaustion. A conversion visits every node without
assuming any sharing of translated lists. Per nonempty node allow eight
units for a visit, two payload reads, negation and reconstruction of
header and payload. Add 11 per translated entry and two per wrapped
entry, allocating two cells per entry plus one more per wrap. This
recounts a suffix shared between nodes if both nodes translate it.
As before, physical allocation, traversal stacks, cross-checks and
wall time are outside the tariff.

```sh
direnv exec . lake build Examples.OutWork
printf 'import Examples.OutWork\n#eval Examples.OutWork.showAll\n' | direnv exec . lake env lean --stdin
```

The [driver](../../Examples/OutWork.lean) checks the same five workloads
as the input trial with 16 pairs of edits each. Tail uses the shift
word but alternates advance and reset on the last letter. Prefix puts
128 keeps before 64 repetitions of advance then reset. Suffix puts
the keeps last. Alternate reset and keep on the outside keep at the
respective ends. Start at state zero and observe at setup and every edit.

The driver applies every edit both to the newly prepared output tree
and to the tree converted from input coordinates. It checks each
against a fresh run and checks the retained starting tree again at
the end. The update charge counts one output tree. The second
execution checks conversion and is excluded from the bill.

The first two vectors reproduce the [input trial](odd-toggles.md#same-words-starts-and-edits).
The third gives list lengths summed across the tree at setup and finish,
setup and update cell allocations, root visits to list entries, setup
and total prices, then conversion work and allocations from the initial
input tree to an output tree.

```text
early [4, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 5374, 7361, 9950, 51076] [0, 0, 0, 16, 16, 3841, 7105] [0, 0, 0, 272, 16, 4351, 9535, 4088, 0]
late [4, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 5374, 7617, 9950, 2116] [0, 0, 0, 272, 16, 3841, 8513] [0, 0, 0, 16, 16, 4351, 8127, 4088, 0]
shift [4, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 5374, 46945, 9950, 51076] [512, 512, 640, 592, 16, 6849, 13505] [512, 512, 1024, 672, 16, 9023, 16527, 9720, 1024]
full [4, 8, 32, 96, 16, 192, 36, 560, 116, 169, 166, 2505, 2182, 1724] [16, 16, 16, 304, 33, 188, 3164] [16, 16, 28, 304, 65, 254, 3358, 296, 32]
cancel [4, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 5374, 87457, 9950, 49545] [256, 263, 512, 80, 16, 6017, 9697] [256, 263, 512, 272, 16, 6527, 11775, 6904, 512]
tail [4, 256, 32, 256, 1152, 8304, 3072, 24976, 4240, 7297, 5374, 47809, 9950, 2116] [512, 512, 640, 608, 16, 6849, 13761] [512, 512, 1024, 720, 16, 9023, 16703, 9720, 1024]
prefix [4, 256, 32, 256, 576, 2048, 1600, 8192, 2112, 5633, 5374, 23169, 9950, 51076] [256, 256, 320, 0, 0, 5345, 8545] [256, 256, 512, 0, 0, 6687, 10399, 6904, 512]
suffix [4, 256, 32, 256, 576, 2048, 1472, 4096, 2112, 5505, 5374, 18945, 9950, 2116] [256, 256, 320, 0, 0, 5345, 8545] [256, 256, 512, 0, 0, 6687, 10399, 6904, 512]
early [65, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 6905, 7361, 12793, 51076] [0, 0, 0, 16, 16, 3841, 7105] [0, 0, 0, 272, 16, 4351, 9535, 4088, 0]
late [65, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 6905, 7617, 12793, 2116] [0, 0, 0, 272, 16, 3841, 8513] [0, 0, 0, 16, 16, 4351, 8127, 4088, 0]
shift [65, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 6905, 46945, 12793, 51076] [1026, 1026, 1472, 11120, 50, 10821, 76805] [1026, 1026, 2051, 11904, 66, 13388, 80908, 15378, 2054]
full [65, 130, 32, 224, 522, 4032, 1441, 12144, 2129, 3587, 3503, 24771, 8719, 26002] [522, 522, 721, 6096, 33, 5336, 38744] [522, 522, 888, 7856, 1041, 5957, 45845, 7942, 1108]
cancel [65, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 6905, 87457, 12793, 49545] [256, 263, 512, 80, 16, 6017, 9697] [256, 263, 512, 272, 16, 6527, 11775, 6904, 512]
tail [65, 256, 32, 256, 1152, 8304, 3072, 24976, 4240, 7297, 6905, 47809, 12793, 2116] [1026, 1026, 1472, 12000, 82, 10821, 78181] [1026, 1026, 2051, 12336, 82, 13388, 82924, 15378, 2054]
prefix [65, 256, 32, 256, 576, 2048, 1600, 8192, 2112, 5633, 6905, 23169, 12793, 51076] [576, 576, 768, 4096, 1041, 7492, 36340] [576, 576, 960, 0, 1041, 8386, 15218, 10424, 1152]
suffix [65, 256, 32, 256, 576, 2048, 1472, 4096, 2112, 5505, 6905, 18945, 12793, 2116] [576, 576, 640, 0, 33, 6788, 10084] [576, 576, 1088, 5120, 33, 9090, 37474, 10424, 1152]
early [4096, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 101827, 7361, 189059, 51076] [0, 0, 0, 16, 16, 3841, 7105] [0, 0, 0, 272, 16, 4351, 9535, 4088, 0]
late [4096, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 101827, 7617, 189059, 2116] [0, 0, 0, 272, 16, 3841, 8513] [0, 0, 0, 16, 16, 4351, 8127, 4088, 0]
shift [4096, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 101827, 46945, 189059, 51076] [1152, 1152, 1472, 12096, 2049, 10692, 80564] [1152, 1152, 2176, 15856, 2049, 13506, 90738, 16760, 2304]
full [4096, 8192, 32, 416, 57344, 261920, 159744, 785904, 135152, 294913, 3268291, 1478945, 3408483, 1630340] [57344, 57344, 77824, 392976, 33, 495620, 2465636] [57344, 57344, 110592, 523440, 65537, 606210, 3033218, 761848, 114688]
cancel [4096, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 101827, 87457, 189059, 49545] [256, 263, 512, 80, 16, 6017, 9697] [256, 263, 512, 272, 16, 6527, 11775, 6904, 512]
tail [4096, 256, 32, 256, 1152, 8304, 3072, 24976, 4240, 7297, 101827, 47809, 189059, 2116] [1152, 1152, 1472, 12000, 33, 10692, 73908] [1152, 1152, 2176, 16304, 33, 13506, 86738, 16760, 2304]
prefix [4096, 256, 32, 256, 576, 2048, 1600, 8192, 2112, 5633, 101827, 23169, 189059, 51076] [576, 576, 768, 4096, 1041, 7492, 36340] [576, 576, 960, 0, 1041, 8386, 15218, 10424, 1152]
suffix [4096, 256, 32, 256, 576, 2048, 1472, 4096, 2112, 5505, 101827, 18945, 189059, 2116] [576, 576, 640, 0, 33, 6788, 10084] [576, 576, 1088, 5120, 33, 9090, 37474, 10424, 1152]
```

For prefix on 4,096 pairs the revised paths allocate zero toggle cells
across all 32 edits. The old paths allocate 4,096. For suffix those
numbers are 5,120 and zero. At the end of the word suffix replay costs
just 2,116. On full, even the output lookup order hurts. The queries
visit 65,537 entries against 33 for input positions.

Consider changing strategy with prefix already prepared and observed.
Each pair of edits restores the original word. Keeping input coordinates
costs (36,340−7,492)/16 = 1,803 per pair. The output tree costs
(15,218−8,386)/16 = 427. The difference of 1,376 pays back a conversion
of 10,424 after eight future pairs. With the source available a fresh
build at 8,386, including a redundant first observation, wins after
seven. Both choices may retain the old tree if snapshots are needed.
