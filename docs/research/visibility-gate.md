# Select a visibility tree at query time

Only one name in the [fallback example](fallback.md) can see
the header. Prepare the ordered diagnostic tree twice. In one
interpretation every use of x is visible, and in the other each
is hidden. Evaluate all other uses under their local bindings.
Take the first tree exactly when x resolves neither locally nor
through the header.

A local definition for x or a change of header then changes only
the environment. For other local edits, reweight the two trees at
the changed name using the [ordinary mask](affected-keys.md).
This trades both memory and ordinary update costs for avoiding
visits on changes that might otherwise affect every row.

## Why the order still works

Each tree uses the original offsets and row order. This avoids
merging two candidates or shifting the cursor past an earlier
event before comparing. [`step_ok`](../../Examples/StyleGate.lean)
keeps each interpretation valid. A forced use ignores changes
to its own binding. For other names the existing resolution law
excludes interference from a different key. `exact_mode` gives
the current visibility function when the forced bit is set to
the actual answer for x. Hence `history` agrees with a fresh
ordered search after any finite history at any origin and cursor.
The independent diagnostic report sees the same result.

Alternatively store the selected root alongside each pair at
initialization and after every edit. `retained` shows that this
gives the same selection even when resuming from a retained
prefix. Store it in the same immutable version as the environment.
Retaining a pointer to the previous choice can go wrong immediately
after removing a local x and its fallback.

The argument fixes the rows. It requires the ordinary part of
visibility to be independent of the special bindings. Precomputing
every joint visibility pattern for h independent names would use
up to 2^h trees. The proof here uses two and one selector. It
concerns visibility, not the identity of a successful binding.

## Cost model

Keep the [earlier prices](fallback.md#costs) and compare the same
64-row inputs. Charge environment changes once. Each of the two
trees pays ordinary marked setup, with one extra comparison per
row to detect x. Skip its local search on x rows. The masks still
include the row key. Each version stores two roots, two sets of
first-event summaries and two sets of four-word masks. Charge
32 bytes per mask at each leaf and branch. Both trees together
have 254 masks, or 8,128 bytes initially. Sharing unchanged
subtrees across versions adds one mask per rewritten leaf or
branch, on top of the changed summaries. This accounts for
logical storage without crediting sharing across the two trees.

Each tree tests the kind of edit and, for a local edit, compares
the spelling with x. For ordinary names pay the key position and
the old mask traversal on each side, with an extra comparison
per refreshed row. Only ordinary names can reach those refreshed
rows on the measured alphabet. A root query at the origin pays
four units as before, plus one visibility lookup of x and one
choice. Charge every local comparison and the negative result
including any header probe as in the earlier driver. With a
retained choice charge the lookup and choice once per version,
one more write to save the selected root, and four per question.
The extra retained reference can share the selected tree.

For example, the ordinary z edit on 63 z rows visits 127 nodes
in each tree, including the one skipped x leaf. It rewrites 63
leaves and 63 joins per tree. Each z lookup costs two on
insertion, for the key test and the match at the new head.
So the two trees together pay

    2 × (2 + 1 + 2×127 + 7×63 + 8×63 + 2×63) = 2,656

per insertion for tree work. This includes the edit kind and spelling
tests and one key position per tree. On removal each lookup also pays
for the miss after comparing the remaining x, raising tree work
to 2,782. Sixteen such pairs cost 87,008.

## Replay

```sh
direnv exec . lake build Examples.StyleGate
printf 'import Examples.StyleGate\n#eval StyleRepair.TextEdit.Names.Gate.display\n' | direnv exec . lake env lean --stdin
```

The first thirteen vectors give full, conservative and selective
refresh, two-tree setup, tree updates, x lookup charges, two-tree
total, rewritten leaves and joins. Question costs and environment
edits are included in the total. The [driver](../../Examples/StyleGate.lean)
runs the [first eleven workloads](fallback.md#replay) unchanged.
Then it toggles a binding for z on 63 z rows and a single x with
a local x. Finally with eight x rows among 56 z rows it alternates
changes to z and the header. These checks also use other cursors
and a retained original. Price one origin question per version.

```text
[1663, 3635, 1163, 2030, 4, 6, 2057, 0, 0]
[18943, 41915, 1403, 2030, 64, 66, 2357, 0, 0]
[18943, 41915, 44027, 2030, 64, 66, 2357, 0, 0]
[1852, 1322, 1226, 2408, 4, 6, 2435, 0, 0]
[21022, 3962, 1466, 2408, 64, 66, 2735, 0, 0]
[20791, 15347, 1459, 2366, 64, 66, 2693, 0, 0]
[20014, 3962, 4058, 2408, 128, 66, 2799, 0, 0]
[39454, 6778, 5610, 2408, 192, 130, 3119, 0, 0]
[37375, 82747, 65595, 2030, 192, 130, 2741, 0, 0]
[59447, 43763, 23283, 2366, 256, 194, 3397, 0, 0]
[19967, 1339, 1403, 2030, 320, 82, 2629, 0, 0]
[20094, 42794, 44874, 2408, 87008, 82, 89759, 4032, 4032]
[37631, 54203, 56315, 2254, 81024, 162, 83829, 3584, 4032]
```

With every row x and no local binding, 32 header edits cost
2,357 against 18,943 to rebuild. With a local binding the selective
cost is only 1,403. When 63 z rows change, both trees rebuild
those rows, costing 89,759 against 20,094 to rebuild a single
tree. This comparison excludes elapsed time, allocation overhead
and the independent checks.

### Repeated absence

Retain the original and 32 edits alternating a missing header
and a present one. The local search for x always fails. Start
with 128 distinct unrelated local entries and 64 x rows. Ask
once per version, then repeat the experiment with 32 questions
per version. Keep 32 questions in each remaining case. Remove
the local entries, then restore them with only one x row among
63 z rows, then use only z rows. The columns give full,
conservative, selective, query-time and retained selection.

```text
[289279, 312251, 314363, 6581, 6614]
[293371, 316343, 318455, 144686, 10706]
[23035, 46007, 48119, 9518, 6482]
[293371, 20279, 20375, 161066, 27086]
[293371, 13623, 13687, 161326, 27346]
```

Repeatedly traversing the 128 local entries raises the second
query-time total to 144,686. Keeping the selected root reduces
this to 10,706. Even that loses to conservative refresh on the
last two inputs. If the question never reads x, performing its
lookup is entirely avoidable with the ordinary tree.
