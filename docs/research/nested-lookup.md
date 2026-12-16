# Sharing lookup across nested scopes

Two tokens in the same file may reach the same binding along
different paths. In `enclosure.forms`,
`Rational` at 8:21 and 16:28 both reach the import at 1:15 after
four unsuccessful local probes. Adding a new meaning at a frame
on only the first path separates them. A shared answer must leave
enough information to tell the two paths apart.

## Observation

Keep the original author file, its occurrences and the scope tree
fixed. Treat each earlier declaration and each parameter as a frame.
Enter a declaration only after checking its body. A parameter's own
type sees the earlier parameters. A nested quantifier adds frames
in just its body and subsequent parameter types. Both import lines
here form one outer frame. The ordinary reader rejects duplicate
names in a scope. Start with its accepted file. Changes in the test
replace individual entries in a separate, hypothetical table and
can introduce shadowing. They leave the file and its validation alone.

A lookup returns the nearest binder identity or reports absence.
It also records every relative position and response. These are
lexical observations. The source anchor belongs to the occurrence.
Retain that anchor and a path to reconstruct exactly which physical
cells supplied the record. Spelling is part of the query. The two
uses of `b` at 10:26 and 17:28 see different binders at 9:6 and
16:18, despite using the same spelling at the same relative depth.

## Which answers can share a record?

Take the [read agreement criterion](lexical.md) for one query. Give
each site a projection from relative keys to physical keys, returning
a constant outside the site. The same query at two sites has identical
records exactly when the projected views agree on the relative keys
read at the first site. Reconstruct physical dependencies by projecting
the recorded keys and dropping constants. Agreement there characterizes
reuse at one site across arbitrary table changes. Thus a write of a
different value to a dependency at only one site forces a split. With
no change of value, a recheck can leave the whole record unchanged.

For one spelling, use offsets from the innermost frame as relative
keys. The first missing frame beyond the root returns a stop marker.
Allow more probes than the number of frames. A count of failed probes
and the terminal entry reconstruct the entire relative record. In
particular a total failure records the terminal stop, which does not
contribute a physical dependency. The fresh specification scans the
path with no fuel. Restoring just the old readers agrees with it
after every sequence of assignments starting from a valid snapshot.

## One search per touched binding

If an edit reaches an old reader at depth d, the first d probes
failed. None of those earlier frames is edited, since no path
contains the same frame twice. The rest of the path starts at the
edited frame. Every reader of that cell shares the path from that
frame outwards because the parent is unique. Search that suffix once
in the new table. For each affected reader add its d to the resulting
miss count. This keeps the same terminal entry even if the edit
removed a winner and exposed a different binding or a failure.
Equal depths also yield equal relative records. The argument uses
the tree and the first successful lookup rule. Redirecting through
arbitrary aliases would require another argument.

## Two open proofs

In [enclosure](../../experiments/expressions/enclosure.forms), the
124 use sites reduce to 68 distinct pairs of spelling and path and
62 distinct pairs of spelling and relative record. Assigning the
identity at 7:26 to the local cell for `Rational` increases the
last count to 63. Removing it permits sharing again. Alternatively,
install the original import identity in that cell. The first answer
stays the same, but the first record shortens to one read. Removing
the import now affects only the second of the two sites. Removing
the new binding as well leaves both unresolved. Comparing answers
alone would miss the change in dependency.

For an [independent proof](../../experiments/expressions/lexical/transfer.forms)
chosen after freezing the search, the requested edit renames the
second sibling's `x` at 8:11 to `z` without changing uses. Model
that as two writes, first deleting `x`, then installing `z` with
the same identity. Three uses lose their binding, at 8:28 in the
nested binder type and 8:42 and 8:48 in the body. These are two
paths with one shared suffix search. No use reads the new spelling.
The corresponding three uses on line 7 still see 7:11. Each `u`
continues to resolve within its own sibling. This matches the
prediction supplied with the edit. It says nothing about the
validity of the affected proof. The 57 sites reduce to 38 path
queries and 24 relative groups.

Test every pair of a frame on some use path and a used spelling
in a separate branch from the original. Remove existing bindings
and insert a fresh identity at empty cells. Check each resulting
record and the retained original against direct search. In
enclosure the 510 edits give 63,240 site comparisons, 631 changed
records and 337 affected path queries. Grouping affected paths
by relative depth gives 319 searches. Sharing the suffix needs
only 206. In the second proof the 128 edits give 135 changed
site records, 93 affected paths and 51 suffix searches.

## What to retain

For a flat result array with a retained initial snapshot, group
by spelling and path on these forks. For many successive edits
to one working version, keep the compact result at each site and
share only the search from the edited frame. This avoids an
indirection for every occurrence when reporting the whole file.

| Source and workload | Fresh sites | Fresh paths | Repair sites | Repair paths | Suffix sites | Suffix paths | Pool |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Enclosure setup | 1510 | 1182 | 1510 | 1182 | 1510 | 1182 | 1578 |
| 510 forks | 768968 | 476094 | 184770 | 164567 | 181584 | 163499 | 344503 |
| 110 writes | 167290 | 103602 | 22376 | 29304 | 19916 | 26844 | 78008 |
| Siblings setup | 384 | 433 | 384 | 433 | 384 | 433 | 642 |
| 128 forks | 49618 | 41281 | 23389 | 23129 | 23081 | 23003 | 47076 |
| 40 writes | 16464 | 13673 | 4412 | 5345 | 4252 | 5305 | 15242 |

Each total includes setup once. The write workloads repeat a
fixed script ten times without resetting the table. Enclosure
includes shadowing, removing and restoring imports, an identical
write, edits of `Box` and an unused spelling. Siblings applies and
undoes the rename. Keep the initial snapshot, discarding intermediate
versions between writes.

The [counts](../../experiments/expressions/lexical/charges.py)
price logical operations on compact records. Assume a fixed set of
sites with anchors, spelling IDs, scope IDs and parent pointers.
Exclude common parsing and checking, frame construction, environment
writes and the final output of the observations. Read all site
results in order on every step. Printing detailed paths costs an
additional visit per physical dependency for every policy.

* Search costs two per probe including the final hit or stop,
  for access and testing, plus two result fields written. Fresh
  search fills every slot anew. Path strategies first pay two
  per site to find or install a group and save its index, then
  one per site per observation including setup to use that index.
* Repair scans slots. Charge one spelling test and, on a match,
  one read of the old extent and one test per physical frame up
  to the edited cell or end of the footprint. Refill readers
  even on an identical write. With suffix sharing pay instead
  for one suffix search if needed and four per reader for testing
  whether the suffix is ready, adding depth and writing two fields.
* For repair with an original array still shared, the first
  touched slot triggers a full copy at four per slot, reading and
  writing both fields. Each fork starts shared. A fresh result
  needs no copy. Pooling rebuilds the entire directory every step
  from suffix path results, so it needs no separate copy either.
  Pay one per old path reference read on each edit. Allow
  three per path to intern its spelling, miss count and
  outcome, one to write the reference and one extra dereference
  per reported site. This assumes a dictionary operation per
  fixed-size key with cost linear in the three fields, including
  installation. It omits collision penalties.
* With N sites, P path groups and G relative groups, sites hold
  2N result fields. Paths hold N links and 2P fields in addition
  to their fixed group keys. Pooling holds N links, P references
  and 3G fields including the spelling. The transient dictionary
  and retained earlier arrays can coexist. Even with free dictionary
  overhead, P plus 3G exceeds 2P on both initial inputs. An interned
  result saves too little here. This comparison leaves open sparse
  reporting and incremental maintenance of the pool.

The [probe](../../experiments/expressions/lexical/nested.py)
keeps expanded tuples, makes persistent Python copies and checks
that parent links form a tree. The price model uses the compact
representation justified in [Lean](../../Examples/NestedLookup.lean).
No correspondence proof covers the Python reader or its allocation
costs. The results concern fixed paths and atomic binding assignments.
Adding binders that change frame topology, moving syntax, inferring
arguments, ranking proof candidates and revalidating substitutions
remain separate tasks.

## Replay

Run in the development shell at the repository root.

```sh
lake build Examples.NestedLookup Examples.ExpressionLibrary
p=experiments/expressions/lexical
python3 scripts/forms.py check experiments/expressions/enclosure.forms
python3 scripts/forms.py check "$p/transfer.forms"
python3 "$p/test_nested.py"
python3 "$p/nested.py"
python3 "$p/charges.py"
```

Both source files are pinned by digest. The six diagnostic rows
show one-based use coordinates, spelling, answer, physical reads
from inner to outer, whether the query was checked, whether the
answer changed and whether the complete relative record changed.
The import frame is `[0, 0]` and a null answer means unresolved.
The counts print sites, paths, groups, frames and spellings for
each file, then work in table order. Exposure lists fork count,
changed sites, touched path groups and searches from edited frames.
