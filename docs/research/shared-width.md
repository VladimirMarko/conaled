# Who pays to count a batch?

For one reader, counting keys during grouping costs at least as
much as a scan can save over direct updates. Prefer a fixed policy
when that reader alone would pay for counting. If the producer
already supplies a length, selecting by size pays on the mixed and
burst trials below. The mix matters. With several readers, even
a paid count can win. On the burst trial the fourth reader turns
the loss into a saving of 36 units with local decisions.

## Which fact is shared?

Use the [count and positivity contract](trace-demand.md). Start each
reader cold with its own bags. Observe acceptance, total matching
pairs, signed change and positivity after every signed batch. Nobody
requests a trace at the end. Sum the two signed changes for each key
componentwise and remove zero vectors. This grouping depends only on
the batch. Whether subtracting one left occurrence succeeds depends
on the receiving bag. A rejected batch must leave that reader ready
for the next one.

The [producer](../../Applications/Incremental/Matching/Packet.lean)
increments the count exactly when it emits a group during drain.
`produce_eq` relates both the packet and the returned scratch to
ordinary grouping. A single clean scratch therefore suffices across
the stream. The [reader](../../Applications/Incremental/Matching/Delay.lean)
uses the same `prepared` step as the original raw-batch path, with
its own scratch unchanged.

At width k among n keys, direct costs 4k and scan costs 3n. Only
accepted nonempty packets reach this decision. Compare the supplied
size with floor(3n/4). An upstream producer can instead attach the
decision itself before knowing which readers will use it.
`receive_produce` and `runTagged_produce` identify both executions with the
[bounded list selector](../../Applications/Incremental/Matching/DelaySchedule.lean)
on an accurately counted packet. In particular its branch minimum
still applies. `encode_ok` proves the final invariant and the whole
list of observations against submission of the raw batches.

A caller can supply an arbitrary size. Under `Covers` the ordered
groups must still be exactly those produced from the raw batch.
`stream_ok` needs no size evidence for agreement, since any selector
preserves the answers. A false zero on two occupied keys makes direct
cost eight where scan would cost six. The deletion in `bad_size` also
checks that the earlier update actually reached the rows. A predicted
saving requires a separate reason to trust the size. Taking the
length of an ordinary list would add another traversal.

## Logical prices

Use [the previous tariff](trace-demand.md#paying-for-the-decision)
with B batches, R raw records, G emitted groups including rejected
batches, and m ≥ 1 readers. Pay 9R + G once for all policies.
Borrow the clean scratch
of the first reader's initial device. Grouping returns it clean.
Deliver one packet reference per reader per batch for mB. For each
reader with initial lengths l and u, C checks including failures and
K installed groups, add

```text
13n + 7(l+u) + 2l + 5 + 6C + 5K + 9B.
```

This includes a scratch of n slots for each device, responses and
downstream work. Sum 3n or 4k over each reader's active packets as
appropriate. Write A for the total number of such activations.
The fixed scan and direct controls receive the same grouped lists.
No selector or terminal fees apply to them.

| Policy | Extra work beyond common and branch charges |
|---|---:|
| Supplied length | 2m + 3A |
| Count during grouping | G + B + 2m + 3A |
| Count and send a shared decision | G + B + 2 + 3B + 2A |

Multiply and divide once per threshold. A local decision reads a
size, compares and dispatches. A shared decision reads and compares
once and stores the tag even on an empty or universally rejected
packet. Each active reader reads that tag and dispatches. Sharing
just the threshold would also save 2(m−1) on either local policy.

For a supplied length, sum min(4k, 3n) over all activations and
subtract that sum from the cheaper of the two fixed branch totals.
Select locally only if this saving exceeds 2m + 3A. This comparison
assumes a workload forecast. At 64 keys, one reader accepting widths
1 and 49 pays 200 for direct or 384 for scan, against 196 + 8 for
selection. Even an all-key insertion after 32 singleton insertions
saves only 64 over direct while selection costs 101.

The counted producer adds one increment per emitted group, starting
from literal zero, and one header store per packet. It keeps the
same group cells and drain stack. One counter travels back through
the recursion. The supplied-length row assumes that field is already
present for another reason. Charging its creation to this query gives
the next row. A tag can replace the count after selection. Keeping
both for replay adds one field per packet. With immediate delivery,
one packet suffices at a time. Materializing the lists as in the
driver retains G group cells and B headers for each packet stream,
with group lists shared. The harness also keeps m reader records.
These prices omit pointer traffic, stack
allocation, loop control and copying a shared vector. They describe
logical work with unit arithmetic and vector access.

## Reproduce the comparison

Build [the driver](../../Examples/PacketWork.lean) with
`direnv exec . lake build Examples.PacketWork` and run

```sh
printf 'import Examples.PacketWork\n#eval Examples.PacketWork.display\n' | direnv exec . lake env lean --stdin
```

Each line gives workload, m, B, G, A, common work, then total scan,
direct, supplied, counted and shared-decision prices. The driver
checks the outputs and stored counts against the raw reference,
including a stream with every threshold decision inverted.
Reference enumeration, repeated grouping to check prices and
comparisons are outside the bill.

```text
empty 5 3 1 0 4457 [4457, 4457, 4467, 4471, 4472]
rejected 5 2 128 5 9185 [10145, 10465, 10170, 10300, 10293]
sparse 5 32 32 160 7929 [38649, 8569, 9059, 9123, 9051]
dense 5 32 2048 160 138969 [169689, 179929, 170179, 172259, 172187]
mixed 5 6 130 16 12997 [16069, 15581, 14999, 15135, 15129]
bursts 1 52 304 52 7741 [17725, 8957, 8859, 9215, 9319]
bursts 2 52 304 104 12458 [32426, 14890, 14694, 15050, 15100]
bursts 3 52 304 156 17175 [47127, 20823, 20529, 20885, 20881]
bursts 4 52 304 208 21892 [61828, 26756, 26364, 26720, 26662]
bursts 5 52 304 260 26609 [76529, 32689, 32199, 32555, 32443]
```

At n = 64, alternate a singleton and its inverse for the sparse
control. Do the same with every key for dense. Fixed direct wins the
former and fixed scan the latter. The mixed row includes a deletion
at key zero that only some readers accept. Empty support and
rejection still incur production and delivery costs.

## Why four readers?

The branch saving over direct is exactly the sum of
max(0, 4k − 3n) over active packets (`exact_saving`). Each term
is at most k because k ≤ n. Thus a single reader can save at most
G, and `counted_loss` proves strict loss after selection and
headers even on an empty history.

One burst inserts twelve singleton pairs at key zero and one pair
at every key, then undoes the singletons and the dense batch. Two
bursts give four dense batches and 48 sparse batches. All readers
accept all 52 packets. Each saves 256 branch units over direct and
pays 158 for local decisions. The counted policy wins exactly when
98m > 356. With a shared decision the condition becomes
152m > 514. Both first win at four, by 36 and 94 respectively.
A further store per emitted count would add 304, erasing both wins
even at five. The small gain depends on how the producer carries
its count. Sparse packets alone never recoup that cost.
