# Sparse toggles in a word of lamp operations

With 4,096 pairs a [dense action](direct-transitions.md) reserves
64 words for its mask even at a leaf that does nothing. Instead
record a list of pair positions, one for each toggle in a segment.
Starting from 256 no-ops, alternate advance and keep at the first
position for 32 edits. Including setup, sparse lists cost 7,361
units against 51,076 for suffix replay and 189,059 for dense masks.
For just the first edit, suffix replay wins. It costs 1,796 to
prepare and 1,540 to update, against 3,841 and 120 for sparse lists.

Cancellation can
make the same choice expensive. Two consecutive toggles have no
combined effect but still contribute two positions.

## Compose in incoming coordinates

The state consists of a pair index i modulo r and a bit. Keep does
nothing. Reset subtracts one from i. Advance toggles at zero.
[Each event](../../Examples/SparseTransitions.lean) gives the
incoming index that would trigger a toggle. A list can repeat a
position. Read a list by toggling for each match. Keep the shift
separately.

A left segment (a,X) followed by (b,Y) has shift a+b. Append to X
the list Y with a added to every entry, working modulo r. A right
entry j triggers precisely when i = a+j, or i−a = j. This explains
both the sign and why the second segment alone is translated.
Shifting distributes over concatenation and the shifts add. Thus
the representation satisfies the monoid laws even as lists.
Observation respects composition by `sequential`. Its converse
fails. The two toggles above differ from the empty list.

Reuse the [ordered segment](ordered-recognition.md) for preparation
and point substitution. `events_history` transfers the letter proof
and the action laws to observations after any finite history.
`same_state` also identifies the full output with that of a dense
mask. Rebuild a dense tree over the current word at any boundary
using `switch`. Old nodes remain valid for the old word. The
[examples](../../Examples/SparseWork.lean) check order, wraparound,
cancellation and conversion after substitution.

## Prices

Use the same logical prices as [direct composition](direct-transitions.md#a-common-bill).
Each pair position, state number or count fits one machine word.
The dense baseline uses p = ⌈r/64⌉ words per mask, with 2+p to emit,
3+5p to compose and 8 to apply. Use its same structural charges.
The observation is at initialization and after every edit. These are
prices for the represented operations. The driver also counts cells
and recomputes reference states to check its results. These checks
are outside the prices. For a sparse action pay

* Two for emitting a shift and list head, plus one cell for advance.
* Three for combining shifts and setting a list head. For each left
  entry charge two for reading and copying it. For each right entry
  charge four for reading, modular translation (addition and reduction)
  and storing it. Model immutable lists with one new cell per output
  entry, sharing the mapped right list as the suffix.
* Six for decoding the pair, applying the modular shift and encoding
  the result, plus three per root entry for read, comparison and
  possible toggle. This allowance includes nonmatches. The dense
  lookup already includes addressing and reading one bit.

A sparse action occupies two words and two per list cell (position
and next pointer). The new cell count includes leaves and all new
ancestor lists. A dense action occupies 1+p words with up to p
temporary words for rotation. At each edit it creates 1+J actions
for J joins in that edit. Both trees share unchanged siblings. `cell_count`
counts exactly the advance letters in the root, and `storage`
bounds the number of retained cells across the tree by that count
times the height. Old versions add storage when retained.

For n positive letters and j = n−1 initial joins,
the sparse action payloads on the initial tree therefore take
2(n+j) words plus twice the initial cell count. Over E edits and
J total replacement joins, allocate another 2(E+J) words plus twice
the further cell count. The corresponding dense payloads use
(1+p)(n+j) and (1+p)(E+J) words. Both omit common tree metadata.
The suffix route stores n+1 states and n letters. Its initialization allocates
the state vector, and its updates write one cell per replayed step
except a converged final step. This assumes in-place vector access
for suffix states. Physical copy costs, transient list buffers,
allocator details and elapsed time are outside the model.

## Replay

```sh
direnv exec . lake build Examples.SparseWork
printf 'import Examples.SparseWork\n#eval Examples.SparseWork.showAll\n' | direnv exec . lake env lean --stdin
```

At initialization and after each edit compare exact states with
the machine fold and [suffix replay](ordered-recognition.md).
Read the columns as pair count, letters, edits, replacement joins,
initial list cells, further cells allocated, variable list charges
at setup and on edits (excluding observation), entries tested in
all observations, initial sparse and dense bills including first
answer, then total sparse, dense and suffix bills.

```text
early [4, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 5374, 7361, 9950, 51076]
late [4, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 5374, 7617, 9950, 2116]
shift [4, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 5374, 46945, 9950, 51076]
full [4, 8, 32, 96, 16, 192, 36, 560, 116, 169, 166, 2505, 2182, 1724]
cancel [4, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 5374, 87457, 9950, 49545]
early [65, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 6905, 7361, 12793, 51076]
late [65, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 6905, 7617, 12793, 2116]
shift [65, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 6905, 46945, 12793, 51076]
full [65, 130, 32, 224, 522, 4032, 1441, 12144, 2129, 3587, 3503, 24771, 8719, 26002]
cancel [65, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 6905, 87457, 12793, 49545]
early [4096, 256, 32, 256, 0, 144, 0, 272, 16, 3841, 101827, 7361, 189059, 51076]
late [4096, 256, 32, 256, 0, 144, 0, 528, 16, 3841, 101827, 7617, 189059, 2116]
shift [4096, 256, 32, 256, 1152, 8048, 3072, 24208, 4208, 7297, 101827, 46945, 189059, 51076]
full [4096, 8192, 32, 416, 57344, 261920, 159744, 785904, 135152, 294913, 3268291, 1478945, 3408483, 1630340]
cancel [4096, 256, 32, 256, 2304, 16208, 6400, 48720, 8432, 11009, 101827, 87457, 189059, 49545]
```

All trials start in state zero. Early and late alternate advance
and keep at the first and final positions of a word of keeps.
Late favors suffix replay. Early at width 65 favors the sparse
tree by 5,432 over dense. In cancel the same early edits start
on a word of advances. The first edit writes advance again.
Despite an initially empty effective mask,
observation visits 8,432 entries across all 33 answers. At width
65 dense wins by 74,664.

Shift starts with 128 copies of advance then reset. Full starts
with r copies, so every incoming pair toggles exactly once. Both
replace the first advance by reset and back 16 times. Each change
moves all subsequent toggle positions by one. The large width
makes dense preparation costly enough for sparse to win even on
full at 4,096. Repeating the edits eventually reverses this.

## When to rebuild

At 4,096 in full, sparse preparation including observation costs
294,913 against 3,268,291. Every two edits restore exactly the same
word and tree positions. They cost 74,002 with lists and 8,762
with masks. The first complete pair count favoring dense from
scratch is 46. If already prepared with lists, allow a full dense
rebuild from the retained input word including an initial answer.
With no separate extraction, switching costs 3,268,291 and saves
65,240 per further pair. It pays first at 51 pairs. The checked arithmetic in
`rebuild_thresholds` uses these measured prices. If only the
tree remains, extracting the word and any extra retention must also
be charged. A plan based on this threshold assumes a forecast of
the remaining workload. The alternating example needs no runtime
comparison of both plans. Suffix replay can win either comparison
when the changes lie near the end.
