# Which rows need new visibility?

[Filtered first events](local-first.md) let an entire subtree answer a
query even if its earliest use is hidden. Changing one binding can
invalidate every copy of that answer on the way to the root. Keep a
summary of the names that occur, including hidden ones. A summary that
certifies absence permits reusing the subtree.

## A local rule for reuse

[Reweight an ordered tree](../../Applications/Incremental/Ordered/Reweight.lean)
with a Boolean test on its old effect. Two laws suffice. A skipped letter
has the same weight under the old and new functions. Skipping a product
implies skipping both factors. By induction the entire skipped subtree
then represents its rows with the new weights. Otherwise reweight each
child and join. Internal nodes need only test their own effect. The proof
never tests equality of stored trees.

[Apply the rule](../../Applications/Incremental/Affected.lean) to a pair
of summaries. The first is the earliest visible event with relative offset
and total byte width. The second is a bit mask. Every event key contributes
its bucket bit even when invisible. Combine masks with bitwise OR. A clear
bit in a product is clear in both factors. If the predicate can change only
in bucket i, skipping a leaf without that bit preserves its weight.
Buckets may collide. An extra visit can cost time, but never changes the
answer because the leaf is tested against the actual environment.

The [query](../../Applications/Incremental/LocalFirst.lean) reads just
the first component as it descends. The projection proof relates the
result to an ordinary first-event tree. The implementation creates no
such tree. The history law allows arbitrary orders of point assignment,
append and setting one key visible or hidden, with any byte origin and
cursor. Repeated changes, including no-ops, are allowed. A snapshot
still answers under its own visibility. Positive row widths can change
on replacement. The [examples](../../Examples/StyleTouch.lean) change
a four-byte use to a five-byte one, append a use and restore a binding's
visibility after hiding its key twice.

A test depending on two names needs both dependencies recorded. For
example, a row keyed by a might require b to be absent too. Recording
only a would wrongly skip that row when b becomes bound and their bits
differ. Store both bits or overestimate the affected rows. A changed
global test with no dependency information can still require a full
refresh.

## Billing an edit

For the compact mask a named use takes its Unicode scalar modulo
64 as the bucket. The unconditional event also uses bucket zero. The real
key retains the entire scalar. This adds one logical 64-bit mask per leaf
and branch to the filtered tree, with the same original row field and
relative event. Old versions retain the newly distinct paths. A generic
unbounded bucket function has no such fixed word guarantee.

The exact alternative reserves bit zero for the unconditional
event and uses the scalar plus one for a name. This is injective.
The driver checks that all positions in these trials fit in four
64-bit words. That bound depends on the alphabet. Covering arbitrary
Unicode scalars with a dense map could require 1,114,113 bits per node.
Both routes execute the same repair with natural-number masks. Prices
model fixed word arrays on the checked alphabet.

Use the [first-event prices](local-first.md#logical-costs) for setup
and queries. On these full trees of n named uses there are j = n−1
joins. A raw tree costs n+5j. Filtering adds two units for each use
under an initially empty environment. Compact masks add 2n+j for bucketing
and setting a bit at each leaf and an OR per join. The same surcharge
applies to newly weighted named leaves and joins during text edits.
Neither a changed origin nor a new cursor rewrites stored offsets.

One round binds a name and then removes it. For each operation, filter
the association list to remove earlier occurrences and prepend the
binding if hiding. All four pay for every old binding compared and
every new entry written. The supplied edit names the affected key.
Charge one extra bucket calculation per change on the masked route,
even if the driver reuses the bucket across rounds.

Full refresh pays 2n+5j plus visibility probes under the new environment.
Masked refresh visits the root, then both children of every positive
branch. For p tested nodes, a positive leaves and b positive branches,
charge one bit test per node, one visit for each of p−a−b skipped nodes,
the same 2a+5b for refresh, and 2a+b to rebuild masks. This totals
2p+3a+5b before visibility probes on the a leaves. Each such leaf tests
its key, compares environment entries through the first match and pays
one fallback on absence. Query work is identical to full refresh. The
raw tree does no repair and tests visibility on demand.

For four words add three units per new leaf and join, both at setup and during repair. This counts four
words written per mask instead of one, including four wordwise ORs
on a join. A known bit position selects one word for testing. Bucket
and exact position calculations each cost one. The trial's alphabet
check is a driver assertion. These logical prices exclude driver
cross-checks, allocator details, shared control overheads and elapsed
time. A 64-row full tree has 127 nodes. Its compact masks add 1,016
bytes per full version and its exact masks add 4,064 before sharing.

The generic history theorem uses a function updated at each binding
edit. Evaluating that representation directly could walk the whole
chain of changes. The measured client uses a filtered association
list instead. `revised` proves its visibility agrees pointwise with
that update at a named key. The proof `renew_answer` carries this
agreement through any sequence of changes from a represented tree.
The client pays for the current bindings.

## Nine histories

```sh
direnv exec . lake build Examples.StyleTouch
printf 'import Examples.StyleTouch\n#eval StyleRepair.TextEdit.Names.Relative.Touch.display\n' | direnv exec . lake env lean --stdin
```

Start with 64 uses and an empty environment. Ask from byte two at
origin two after each change. The first three cases place one a first
or last among uses of z. The fourth changes a missing m on the last
layout. The fifth places a every eight rows, starting with the first.
The sixth and seventh use only a. The last two use only á and change a
or m. Otherwise the changed key is a.

Each row gives length, rounds, questions per change, cumulative p, a,
b, masked visibility work during repair, common environment work, raw
and filtered query bills, then totals for raw, filtered and compact masks.
The last five columns give p, a, b, repair visibility work and the
total with exact masks.

```text
[64, 1, 1, 26, 2, 12, 4, 2, 59, 10, 440, 1724, 834, 26, 2, 12, 4, 1257]
[64, 16, 32, 416, 32, 192, 64, 32, 30208, 5120, 30619, 24939, 7834, 416, 32, 192, 64, 8887]
[64, 16, 32, 416, 32, 192, 64, 32, 7680, 5120, 8091, 24939, 7834, 416, 32, 192, 64, 8887]
[64, 16, 32, 32, 0, 0, 0, 32, 7680, 5120, 8091, 24955, 5946, 32, 0, 0, 0, 6327]
[64, 16, 32, 2016, 256, 992, 512, 32, 30208, 5120, 30619, 24827, 16154, 2016, 256, 992, 512, 20279]
[64, 16, 1, 4064, 2048, 2016, 4096, 32, 12272, 128, 12683, 18939, 29338, 4064, 2048, 2016, 4096, 41911]
[64, 16, 32, 4064, 2048, 2016, 4096, 32, 392704, 4096, 393115, 22907, 33306, 4064, 2048, 2016, 4096, 45879]
[64, 16, 32, 4064, 2048, 2016, 5120, 32, 7680, 5120, 8091, 24955, 35354, 32, 0, 0, 0, 6327]
[64, 16, 32, 32, 0, 0, 0, 32, 7680, 5120, 8091, 24955, 5946, 32, 0, 0, 0, 6327]
```

At one isolated leaf the mask tests 13 nodes per change. At eight
scattered leaves it tests 63. Asking 32 times after each change for
16 rounds, the isolated first leaf costs 7,834 with masks versus
24,939 filtered and 30,619 raw. Move it to the last leaf and the raw
tree costs only 8,091. With just one question and one round on the first
layout, setup alone prevents masks from winning.

When all rows name a, every bit test succeeds. The full refresh wins
at 32 questions per change. A false positive at every row can cost
even more. On the all-á layout, changing a costs 35,354 with masks
versus 5,946 for changing m, with exactly the same answers and no
affected leaves in either history.

The exact mask restores the missing-key price of 6,327 in the
collision case. It visits just the root on each change. With an
isolated first occurrence and repeated questions, its price of 8,887
still beats both baselines. With an isolated last occurrence it loses
to raw queries. When all 64 rows name a, its extra words raise the bill
to 45,879 at 32 questions per change. Use a compact mask when collisions
are rare and repeated queries justify it. Exact support benefits
the collision case only if the alphabet and storage costs allow it.
