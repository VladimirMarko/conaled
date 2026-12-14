# Which occurrence fails first?

Start with four requests from a [program with binders](../../../experiments/expressions/bindings/SharedCases.lean).
Red occurs in an ordinary position, blue in a value position, red
in another ordinary position and finally red in a value position.
If both replacements are computations, the error belongs to blue at
position 1. Change just blue to a value and the error moves to red at
position 3. We can omit position 2 without renumbering anything.

## What to remember

Use the [original traversal](slots.md) to assign zero-based ordinals
to free occurrences. They identify requests in this traversal of this
source. They are neither byte offsets nor persistent identities across
source edits. For each name, retain its first request. If this is an
ordinary request, also retain its first subsequent value request if
present. Keep the retained entries in source order.

The [compaction proof](../../../Examples/SlotLibrary/Share.lean)
only requires that passing a strong request implies passing a weak
one. It preserves the first reported position and the answer there,
even if the answer itself depends on the requested status.
[Classification](../../../Examples/SlotLibrary/Binding.lean) checks
the shape of a replacement once, then inspects its root to distinguish
an ordinary computation from a value. Forgetting the ordinal gives
exactly the previous first conflict. An empty report implies admission
only together with the original shape check. A malformed source stays
malformed.

There are two ways to see how much information is necessary.

* [Every retained occurrence](../../../Examples/SlotLibrary/Necessary.lean)
  can be reported in a grammar realizing all three statuses.
  Supply a malformed term to expose the first ordinary request for a
  name. Supply an ordinary computation to expose the first value request.
  Leave all other names at values. Thus every retained triple can be
  recovered from the answers. This is an information requirement.
  A different encoding can have a different size.
* For an [arbitrary grammar](../../../Examples/SlotLibrary/Binding.lean)
  with an available variable, equality of first reports on all assignments
  is equivalent to equality on the realizable single-name probes.
  The [first global failure](../../../Examples/SlotLibrary/First.lean)
  is the earliest local one. No probe with an always-passing replacement
  distinguishes lists. If every operation is a value and every slot is
  ordinary, all replacements pass. The same structural compaction can
  then retain unnecessary entries.

## Edits and composition

[Splicing](../../../Examples/SlotLibrary/Splice.lean) reports an outer
ordinal and an ordinal inside the replacement. For a replacement that
is a variable, the outer request determines the status tested inside.
For an operation the children have their own fixed requirements. Both
cases satisfy the implication needed for compacting the outer schedule.
Inner schedules can also be compacted. Forgetting both ordinals agrees
with scanning the fully substituted expression. The two-stage theorem
keeps the source check and the first substitution check.

This works for every new definition of a shared replacement. In the
example, red initially supplies a value containing a binder. Replace
it with the red variable, keeping blue unchanged. The source and
both first stages pass. Supplying computations for both names in
stage two now moves the first error from outer 0, inner 1 to outer 1,
inner 0. It does **not** license dropping the original
source. Consider a strong request followed by a weak one, or by another
strong one, on the same name. The schedules coincide. Deleting the first
request makes them distinguishable. Reconstruct the affected schedule
on this kind of edit. A flattened ordinal also needs information about
the lengths of earlier expansions.

## Replay

Run `bash experiments/expressions/bindings/shared.sh`. It replays the
authored definitions, checks the examples and runs the [timing
experiment](../../../experiments/expressions/bindings/Measure.lean).
The tables give microseconds per call, medians of three run means in
the Lean interpreter on one host. Sample counts were 240, 20 and 8.
The source is a balanced repetition of the four requests. Constructing
the source and the large trees is outside the timers. Assignment lookup
and construction of variable terms occur inside rechecks. Trace extraction
alternates the two orders of the subprograms. Schedule construction
includes numbering with a varying initial offset.

| Requests | Extract trace | Build schedule from trace | Retained |
|---:|---:|---:|---:|
| 4 | 19.14 | 2.42 | 3 |
| 128 | 1268 | 47.56 | 3 |
| 2048 | 29810 | 747.67 | 3 |

Rechecking starts with an existing trace or schedule and a new
assignment. The [eager table](../../../Examples/SlotLibrary/Cache.lean)
classifies every distinct name. The [on-demand scan](../../../Examples/SlotLibrary/Demand.lean)
populates its table only as far as needed. Neither cache survives
a change of assignment. The red value alternates between binary trees
of depth four and five. In the immediate failure case red is malformed
and blue would require a tree traversal.

| Input | Requests | Original scan | Eager | On demand |
|---|---:|---:|---:|---:|
| Value | 4 | 167.03 | 59.57 | 57.41 |
| Value | 128 | 5396 | 61.15 | 56.44 |
| Value | 2048 | 84535 | 64.07 | 59.84 |
| Variables | 4 | 1.53 | 4.62 | 2.04 |
| Variables | 2048 | 607.76 | 5.27 | 2.45 |
| Immediate failure | 4 | 4.75 | 65.10 | 5.35 |
| Immediate failure | 2048 | 6.44 | 64.55 | 5.81 |

For cheap replacements and a single check, the original scan avoids
setup. For repeated expensive replacements, try the on-demand schedule.
The comparison covers one stage. Splicing can construct an inner
schedule twice for one outer name if both requests survive.

Both caches use association lists. With n occurrences and d distinct
names, constructing the schedule takes O(n d) equality tests in the
worst case and uses O(n) temporary numbered entries. The retained list
has at most two entries per name with one ordinal each. Looking up
statuses costs up to O(d²) comparisons per recheck in addition to
traversing replacements. Boolean names make comparisons cheap here.
The [queue library](../../../Examples/QueueLibrary.lean) supports
insertion and deletion at opposite ends. This scan only consumes a
fixed list and needs membership tests by name, so a FIFO would not
remove the lookup cost.
