# Reusing a visibility test

The [balanced support index](balanced-support.md) finds an occurrence
by byte position. A summary can tell us whether a visible key is
present below it. Its first visible key in sorted order might be
the second event in byte order. With the four rows z, a, z, a and
both names visible, both halves contain a. Returning a from the
first half misses z at byte 2.

## What can be skipped?

[Carry one witness](../../Applications/Incremental/SupportHint.lean)
for the duration of a query. Initially there is none. When testing
a complete branch, look for the saved key in the summary. On a hit,
skip all visibility tests there. On a miss or without a witness,
search the summary for a visible key. Prune if none exists. Otherwise
pass the resulting witness down to both children, trying the right
only on a miss at the left. A partial branch uses only byte bounds
and descent. At a leaf a matching witness saves the predicate call.
The byte test must still succeed. No hint survives a change of
predicate. There is no change to the stored tree.

The invariant `Seen` requires visibility only. A key can come from
a sibling. `reuse_none` connects failure to the old summary test.
`descend_eq` gives the same ordered result as the original search,
even before assuming the summaries are correct. With the balanced
index invariant, `Exact.descend` identifies the answer with the scan
for any visibility predicate, origin and cursor.

Alternatively store just the first event for the whole root. Obtain
it once by querying with all keys visible from byte zero. The cached
value belongs to the same tree and origin. Recompute it when either
changes. No key ordering is needed to define this record, and a
binding edit alone leaves it valid. Absence certifies a miss.
Otherwise check the cached byte against the cursor and the key against
the current predicate. When both pass we can return the record
immediately. If either fails use the ordinary sorted search.
`Exact.shortcut` proves this rule by the scan law. Both results
include the key before rendering. A different occurrence with the
same diagnostic category cannot substitute for the correct one.

## Work

[The driver](../../Examples/StyleHints.lean) compares the exact answers
with a row scan. The query driver shares one first event across cursor and binding
changes, then checks it against fresh preparation on every row.
This check and the replay of decisions for counting are observer work
outside the query charges.
The four columns below use the equality merge, sorted merge, sorted
with one witness, and sorted with the first event cached. The first
two use the unmodified search. Each entry gives tree visits, predicate
calls, environment entries tested, extra comparisons with x on missing
names, and additional key comparisons for witness membership. Test
membership from the head and stop on equality. Comparing two present
keys at a leaf costs one such comparison. An absent tag needs no key
comparison. Every name lookup follows the current association list.
A binding to false still counts as a binding. An obsolete spelling
needs no name lookup.

The first-event annotation occupies one optional position and key per
retained root. Charge one write at preparation and a probe on each
query, plus up to one cursor comparison. The preparation pair gives
tree visits and constant-true predicate calls, with no binding work.
It can be shared by all queries on this root at this origin. Witness
descent carries at most one optional key per stack frame and has no
preparation. Ordinary layout, sorted summary construction and edit
charges are unchanged from the balanced study. The counters omit
allocation, stack operations, arithmetic on byte offsets, rendering
and elapsed time.

```sh
direnv exec . lake build Examples.StyleHints
printf 'import Examples.StyleHints\n#eval StyleRepair.TextEdit.Names.Relative.Hints.display\n' | direnv exec . lake env lean --stdin
```

Each line starts with case, cursor, raw result (characters as numbers)
and preparation pair.

```text
two 2 some (2, some 122) (3, 3) [3, 3, 0, 3, 0] [3, 3, 0, 3, 0] [3, 2, 0, 2, 2] [0, 1, 0, 1, 0]
inside 3 some (6, some 97) (3, 3) [4, 1, 0, 1, 0] [4, 1, 0, 1, 0] [4, 1, 0, 1, 0] [4, 1, 0, 1, 0]
last 18 some (18, some 122) (3, 3) [7, 1, 0, 1, 0] [7, 1, 0, 1, 0] [7, 1, 0, 1, 0] [7, 1, 0, 1, 0]
pastLastStart 19 none (3, 3) [7, 0, 0, 0, 0] [7, 0, 0, 0, 0] [7, 0, 0, 0, 0] [7, 0, 0, 0, 0]
end 22 none (3, 3) [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0]
hidden 2 some (6, some 97) (3, 3) [4, 5, 5, 3, 0] [4, 4, 4, 3, 0] [4, 2, 2, 1, 3] [4, 5, 5, 3, 0]
expose 2 some (2, some 122) (3, 3) [3, 3, 0, 3, 0] [3, 3, 0, 3, 0] [3, 2, 0, 2, 2] [0, 1, 0, 1, 0]
rebind 2 some (6, some 97) (3, 3) [4, 5, 5, 3, 0] [4, 4, 4, 3, 0] [4, 2, 2, 1, 3] [4, 5, 5, 3, 0]
retained 2 some (2, some 122) (3, 3) [3, 3, 0, 3, 0] [3, 3, 0, 3, 0] [3, 2, 0, 2, 2] [0, 1, 0, 1, 0]
split 2 some (2, some 122) (3, 3) [3, 3, 0, 3, 0] [3, 3, 0, 3, 0] [3, 2, 0, 2, 2] [0, 1, 0, 1, 0]
second 6 some (6, some 97) (3, 3) [4, 1, 0, 1, 0] [4, 1, 0, 1, 0] [4, 1, 0, 1, 0] [4, 1, 0, 1, 0]
changed 2 some (6, some 97) (4, 3) [4, 3, 0, 3, 0] [4, 3, 0, 3, 0] [4, 1, 0, 1, 2] [0, 1, 0, 1, 0]
old 2 some (2, some 122) (3, 3) [3, 3, 0, 3, 0] [3, 3, 0, 3, 0] [3, 2, 0, 2, 2] [0, 1, 0, 1, 0]
silent 2 none (1, 0) [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [0, 0, 0, 0, 0]
miss-false 2 none (10, 10) [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 513, 131329, 0, 0]
early-false 2 some (2, some 65) (10, 10) [10, 10, 5110, 10, 0] [10, 10, 5110, 10, 0] [10, 1, 511, 1, 9] [0, 1, 511, 1, 0]
late-false 2 some (2494, some 576) (10, 10) [19, 1534, 480331, 10, 0] [19, 1534, 480331, 10, 0] [19, 1023, 262143, 1, 1022] [19, 1535, 480332, 10, 0]
retained-false 2 none (10, 10) [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 513, 131329, 0, 0]
miss-true 2 none (10, 10) [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 513, 131840, 0, 0]
early-true 2 some (2, some 576) (10, 10) [10, 10, 5110, 10, 0] [10, 1023, 349515, 10, 0] [10, 512, 131327, 1, 511] [0, 1, 511, 1, 0]
late-true 2 some (2495, some 65) (10, 10) [19, 1534, 310177, 10, 0] [19, 521, 135926, 10, 0] [19, 512, 131327, 1, 520] [19, 522, 136437, 10, 0]
retained-true 2 none (10, 10) [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 512, 131328, 0, 0] [1, 513, 131840, 0, 0]
```

The first five rows use z, a, z, b, z with four bytes per row.
A cursor inside a row excludes its start. At byte 18 only the last
z qualifies. Hide z with false, expose it again, bind it to true
and revisit the retained original. The four-row split then tests the
mixed witness above. Editing the first opcode to a silent one moves
the cached answer to byte 6 on the new root. The old root still
answers z. The empty source has no candidate.

The last eight rows use 512 distinct names in increasing then decreasing
order, starting with all names hidden. Remove the binding for only
the first or last row, then query the original again. For decreasing
order with the first row visible, witnesses replace 511 predicate
calls with 511 membership comparisons. Environment visits fall from
349,515 to 131,327. The root annotation takes ten visits to prepare
and one lookup of 511 entries to answer. The equality merge already
finds this name in ten predicate calls.

When only the last row is visible in increasing order, a witness still
needs 1,023 predicate calls and adds 1,022 membership comparisons.
The first-event probe adds one failed test before the full search.
On a complete miss in decreasing order that extra test costs 512
environment comparisons. On the small split with an empty environment
the witness saves one comparison with x but adds two key comparisons.
With equal comparison prices it loses. Use the first-event record for
many queries likely to admit that event. For late cursors or mostly
hidden first rows, keeping the existing search avoids its overhead.
