# Changing the inputs to a shared word

The [compiled network](language-programme/compressed/README.md) stays
fixed when its two input words change. Which work can survive depends
on the observation.

* For ordinary lookup and an ordered summary, first compare the two
  input measures to the old ones. Keep the entire table on equality
  and **always install the new words**. Otherwise a full forward pass
  suffices on both large programs below. Every change to a measure in
  the trial reached all gates.
* For many bindings and few lookups, a table of slot occurrence counts
  needs no gate updates. It spends arithmetic on each descent instead.
  Keep the ordered child references.
* For repeated positions, cache the input slot and offset under the
  two lengths and the position. Fetch a present address from the
  current binding. A cached miss needs no letter. The cache belongs
  to one plan and root.

The ordinary list execution and original fresh preparation remain
available. No dispatch heuristic or new compiler optimization is assumed.

## Reuse laws

[Forward repair](../../Applications/Parallel/PrefixRefresh.lean)
inspects gates in order. It compares the old and new left child
measures, then the right if the first comparison succeeded. When both
agree it reuses the old row. Otherwise it combines the new children in
order. A changed child can give an unchanged parent measure, stopping
further propagation. The method requires decidable equality on the
summary monoid. For a previous table covering the old index,
`refresh_eq` proves equality to fresh indexing and bounds recombinations
by gate count. The proof uses the previous table at the current gate
and the induction hypothesis on the new prefix. Comparing table sizes
would give neither fact.

[Changing the binding](../../Examples/WordRefresh.lean) also skips
the scan when both input measures agree. `versions_eq` proves equality
of every resulting view to preparation from scratch for any sequence
of edits, repeated submissions and explicit plan replacements.
A replacement rebuilds even at equal size. The caller supplies the
actual plan, root and related previous view to the single-step operation.
There is no runtime certification of foreign caches.

[Slot counts](../../Applications/Parallel/PrefixSlots.lean) use the
existing measure fields as two natural coefficients. Slot zero has
coefficients (1,0), all other inputs denote the second slot (0,1), and
a gate adds coefficients. For a pair (a,b) the width is a·|x| + b·|y|.
The same formula applies to additive natural summaries such as the
number of true letters. `index_map` proves that specializing all rows
gives the freshly prepared table. `locate_eq` instead evaluates widths
on demand, taking the same branches with the same fuel and visit count.
`Layout.route_eq` includes the root range test and uses the gate count
as fuel. The implementation never constructs that specialized array
for a route.

The last-query memo reuses a location, including an out-of-range miss,
only for the same lengths and position. `Layout.lookup_eq` preserves
the memo invariant and bounds visits by the fresh count.
`Layout.answers_eq` allows arbitrary requests with changing words.
The [checked cases](../../Examples/WordRefreshCases.lean) transfer this
to ordinary list indexing on compiled binary terms. Start with an empty
memo after replacing the plan or root.

## Controls

Reversing the two inputs of a single concatenation preserves gate count,
width and the number of true letters. Transplanting the memo changes
the correct first answer from true to false on the reversed program.
Even within one plan, swapping the two letters of a single slot
preserves both coefficients and both input measures for the bit count.
The table survives and the first letter changes. With the free monoid
as ordered summary instead, the two-gate sharing example recomputes
both rows and returns the new word in order. Such a summary can be as
large as the expanded output. The cases also split two initially equal
slots, fill an empty slot and change the queried position.

## Work on the compiler workload

The [driver](../../experiments/expressions/compressed/Refresh.lean)
uses both compiled programs at iteration 16. It starts with singleton
false and true. The seven successive bindings are the same pair,
two true singletons, true and false, empty and true, false and true,
then the two letters false-true paired with true and finally true-false
paired with true. For every binding it checks all 13 positions from
the [original probe](../../experiments/expressions/compressed/Probe.lean)
against fresh preparation, then asks each position five times in a row
with a one-entry memo initially empty for that binding.

| Logical count | Binary grouping | Original grouping |
|---|---:|---:|
| One-time stack instructions | 1,837 | 5,213 |
| Gates per full pass | 114 | 290 |
| Child ID bits at fixed width | 1,596 | 5,220 |
| Static slot table coefficient bits | 7,854 | 20,602 |
| Initial width and total bits | 7,968 | 20,879 |
| Seven fresh passes, gate combinations | 798 | 2,030 |
| Repair, gates scanned and recombined | 570 | 1,450 |
| Repair, child measure comparisons | 571 | 1,451 |
| Fresh addition output bits over seven changes | 56,122 | 147,103 |
| Repair addition output bits over seven changes | 40,013 | 104,881 |
| Initial plus seven full tables, measure bits | 64,090 | 167,982 |
| Initial plus distinct table builds with repair, measure bits | 47,981 | 125,760 |

Construction uses one instruction traversal and one append per gate,
as in the original trial. An initial specialized or slot table takes
two natural additions per gate. Each full binding measures both words
once, including retries. The two successful table reuses still check
both seed measures. A scan makes two new child reads per gate, one old
child read per comparison and one old row fetch per reused gate. It
writes a new array entry for every gate. Discovery here is the scan
itself, with no reverse edges. An extra compiled chain of 16 left-slot
joins and a final right-slot append demonstrates partial propagation.
Changing just the second singleton inspects all 17 gates and compares
34 children but recombines only the last gate, writing 10 addition
result bits versus 126 for a full pass.

Each measure bit count sums the two binary digit lengths per gate,
charging one digit for zero. This also counts the output widths of
the two additions for a rebuilt row. Operand comparison costs depend
on the prefix examined. The bit counts exclude tags, root, seeds,
container overhead and payloads. Child IDs use two fields of
⌈log₂(gates + 2)⌉ bits per gate for these programs. With every
version retained, fresh evaluation has eight table arrays, repair
six and the slot method one. Count the graph separately and keep
each version's two input words or references for lookup. With just
the current binding, repair may need both old and new arrays during
a scan. The driver also builds reference answers for validation.
These are logical costs, independent of allocator sharing.

On the initial retry the binary grouping visits 608 gates for 13
queries and the original visits 1,498. Five consecutive requests per
position cost 3,040 and 7,490 visits without memoization, versus 608
and 1,498 with it. An uncached slot lookup evaluates one linear form
for the root and one per visited gate. For the 13 queries this is
1,242 multiplications and 621 additions on the binary grouping, versus
3,022 and 1,511 on the original. Each uses a coefficient of at most
69 bits here and a singleton length. Producing the root summary and
width separately costs two more forms. A concrete table instead
reads cached widths. Both routes test bounds and compare offsets,
subtracting the left width on right turns. The memo holds three
natural keys and at most a slot and offset. This implementation
computes both list lengths for each memo request. Only a present
address triggers list indexing. On the initial retry 44 of 52 memo
hits index a list. The other eight reuse the two out-of-range results.
Long inputs can dominate these savings.

## Replay

Run `bash experiments/expressions/compressed/replay.sh` in the project
development shell. After the original checks each header reports gates,
slot bits and initial measure bits. Each row reports scans, right child
comparisons, recombinations, recomputed measure bits, full measure bits,
visits for one query per position and visits for five with the memo.
The last header and row are the sparse chain control.
