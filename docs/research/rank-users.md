# Where should a gate find its consumers?

For the [editable word family](local-word-edits.md), compute consumers
from the source. For ranked graphs with frequent removals from large
buckets, compare a descending map with the existing lists. Keep the
lists for cheap construction and sparse changes until a workload
justifies replacing them. All three choices can drive the same
increasing pending queue.

## What the queue needs

The [bucket reader](../../Applications/Parallel/PrefixReader.lean)
returns a list on demand. Key 0 or 1 names an input. Key i+2 names
gate i. A bucket must contain exactly the consuming ranks. A gate using
an input twice can appear once or twice. The rank order in the bucket
can differ from the order of first registration.

`notify_eq` uses a strictly increasing initial queue. The two new queues
have the same members and are strictly increasing, so they are equal as
lists. Apply this to the combined initial notifications and after each
changed measure. By induction on fuel, `Reader.run_eq` gives equal stores
and the same ordered events after projecting each event to gate and
change flag. It deliberately drops the comparison field. A bucket read
for an unchanged gate could waste work. `signal` requests the list only
inside the active branch.

The [map](../../Applications/Parallel/PrefixRank.lean) keeps the outer
positive trie and replaces each bucket with a persistent `Std.TreeMap`
from rank to unit. The comparator reverses the order. Insert both
operands during registration. On an edit remove only disappearing
consumers and insert only new ones, once per key. The membership laws
`build_spec` and `adjust_spec` follow the list operations even when
the original linked a rank twice and later removes both copies.
Every common key avoids a bucket update. These statements compare
membership with the list directory. For agreement with the gates,
`Ranked.exact` needs each gate's rank to equal its array position.
`Exact.delta` needs the old and new gate at the stated position and
agreement everywhere else.

The [other reader](../../Examples/WordRoutes.lean) uses no directory.
For a chain with m middle gates, x feeds gates 1 through m. Endpoint
flags determine whether the final gate m+1 and gate zero also use x,
and whether either uses y. Internal gates except the last each have one
consumer, the next gate. Enumerate these ranks in descending order.
`direct_exact` checks the formula against the compiled graph. Its proof
relies on the restricted source and patches.

`Related` supplies the list directory for the proof. The device retains
the actual index, source, measures and inputs. Input changes preserve
the relation and the projected events.
Patching also requires a sound route and an exact old list directory.
Two stale directories could agree on membership. `correct_loadSource`
and `Correct.history` supply exactness throughout execution.
The source guard rejects the same stale
requests. Under the original ranked source invariant this gives
`after_edits` for every mixed history, with lookup equal to the
independent word at the queried position and the entire lookup result
equal to fresh execution. Even a swap with equal measures must change
the source. The two-gate `lookup_only` test changes bit zero from true
to false in two probes, with one unchanged gate event.

## Replay

In the [development shell](../../README.md#development-environment)
run `lake build Examples.WordRouteWork` and pass the following to
`lake env lean --stdin`.

```lean
import Examples.WordRouteWork
#eval StackMachine.Wiring.Incremental.Chain.display
```

[The driver](../../Examples/WordRouteWork.lean) checks propagation and
sampled old and new queries. Arithmetic below counts logical operations.
Oracle runs, replay to obtain counts and printing are outside the charge.

```text
inventory [2, 6, 6, 3, 4, 3, 3, 1]
inventory [513, 8250, 4639, 514, 1026, 1025, 513, 5142]
StackMachine.Wiring.Incremental.Chain.Patch.first false false true false [513, 6, 3, 513, 1, 10, 513, 513, 4135, 514, 514, 513, 513]
StackMachine.Wiring.Incremental.Chain.Patch.first false false false true [513, 6, 3, 513, 1, 10, 512, 512, 4132, 1022, 1022, 1020, 1020]
StackMachine.Wiring.Incremental.Chain.Patch.first true false false true [513, 4, 2, 0, 1, 1, 513, 513, 4134, 1025, 1024, 1023, 1022]
StackMachine.Wiring.Incremental.Chain.Patch.last true false true [513, 6, 3, 1, 1, 11, 513, 513, 4134, 1026, 1025, 1025, 1024]
StackMachine.Wiring.Incremental.Chain.Patch.first true true false true [513, 0, 0, 0, 0, 0, 513, 513, 4134, 1025, 1024, 1023, 1022]
middle 31 (1, (30, (false, (true, (526, 526)))))
middle 513 (9, (512, (false, (true, (132353, 132353)))))
cycle [513, 1, 515, 5142, 20, 1021, 1532, 511, 1022, 511, 1022]
cycle [513, 32, 16449, 5142, 640, 1021, 1532, 511, 1022, 511, 1022]
cycle [2, 2, 7, 1, 8, 0, 0, 0, 0, 0, 0]
```

## Construction and retained data

Inventory gives gates, outer trie reads, outer writes, retained trie nodes,
list cells, map entries, singleton map buckets and build key comparisons.
Start with xx, m copies of appending x and a final y. Both indexed routes
register two arcs per gate. Each registration reads the path once to
obtain the bucket and again to update it, then writes the path. The same
keys give the same outer shape. Lists prepend one cell each. Maps also
search for the rank, updating an existing entry on a duplicate.

For m = 511 both retain 514 trie nodes. Deduplicating xx saves only one
entry. The 513 singleton buckets each hold a tree node with rank, size
and children in place of a simple cons. The chain reader needs no
reverse data beyond the original descriptor.

For N = m+2 gates each installation builds
one network with N pushes and uses it to load the store. The list
and map routes also flatten that same network into N temporary array
rows. The direct route skips flattening. Inventory begins after this
step and counts only the directory.

The comparison observer walks Lean's pinned internal tree shape in
search order, one comparison per nonempty node visited until success
or an empty subtree. It follows the reversed comparator for insert and
erase. This is a source-specific count. It excludes rebalancing, joins
on deletion and physical copying. Retaining an old root keeps its old
data live. Unchanged buckets can be shared. A list removal filters a
whole bucket and can rebuild all survivors. A map update can retain new
search and balancing paths. Enumeration materializes a temporary key
list for a map. A list already has one. The descriptor can build a
range, reverse it, map it and concatenate endpoint lists, all linear
in the number of middle gates for the x bucket. Other descriptor
buckets take constant work. Queue and event lists are additional.

## Edits and subsequent propagation

The five patch lines give the new input flags of the edited gate, then
the new one-bit words x and y. Initially both words contain true.
Columns give gates, outer edit reads and writes, list cells filtered,
conses added, map key comparisons, gates visited and changed on the
subsequent input change, outer notification reads, enumerated list and
map ranks, then total queue comparisons for lists and maps. The
descriptor matches the map's queue counts without the outer paths.
Each queue comparison counts one examined head, even on equality.

* xx to yy loses both x arcs. List removal examines 513 cells, while
  the two map updates together compare ten ranks. Changing y afterwards
  reaches all 513 gates. Changing x instead misses gate zero.
* xx to xy leaves the large x bucket untouched. The list retains two
  copies of zero there. Adding y costs one cons or one map comparison.
* Changing the final y to x drops a singleton. Filtering one cell beats
  eleven key comparisons. Reinstalling xx at the start edits no bucket.

In these cases the patch itself visits one gate with unchanged measure,
hence no wake. The driver also applies the input change to the pre-edit
branch and compares old traces and lookups. Persistent versions can
answer independently. Enumeration is charged separately from queue
work. Each visited gate still needs the same descriptor lookup, operand
reads, combination, comparison and any changed measure write under
the [previous store accounting](local-word-edits.md).

## Separating workloads

Each cycle toggles xx to yy and back with equal inputs. After R positive
cycles at m = 511, lists filter 514R+1 cells. The first removal scans
513 x entries including the duplicate. Each later one scans 512.
Removing gate zero from y scans two each time. Each cycle adds two
conses, reads six outer nodes per patch, writes three and visits two
unchanged gates in total. The map spends 5,142 build comparisons then
20 per cycle in both reported runs. At R = 1 the list wins on the
comparison count including preparation. At R = 32 the map pays 5,782
against 16,449 list tests. A two-gate chain reverses the result again
at R = 2. These counts alone cannot predict elapsed time.

Finally flip x. The cycle lines report gate count, R, list scans, map
build and update comparisons, then initial and total queue comparisons
for lists, maps and descriptor respectively. Every gate changes. Gate
zero was prepended on the final list update. Its early insertion makes
the later decreasing ranks pass it, taking 1,021 initial comparisons.
The descending map and descriptor pay 511. Each route spends another
511 on propagation. For one map bucket entering an empty queue,
`notification_cost` proves exactly size minus one comparisons with
truncated subtraction.

The middle tests use a different graph. All n gates read both inputs.
Change gate floor(n/2) to yy. The tuple gives key comparisons, remaining
x readers, membership of the removed rank, initial queue equality before
the edit and both original queue counts with x and y active. At n = 513
the edit takes nine comparisons against a scan of 513. Nevertheless,
notifying both original buckets takes 132,353 comparisons on either
representation. The first costs n−1. Each rank in the second meets its
own copy in an already full queue, costing n(n+1)/2 together. This
suggests testing a sorted union when more than one large bucket wakes.
