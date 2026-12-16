# How many states does a retry deadline need?

For a 31-record tail, **16 persistent states suffice and 15 fail**
to keep the price within twice the future-aware minimum on every
stable successful retry. This uses four bits. [Accumulating excess
fetches](retry-budget.md) used five. The saving comes from counting
requests while the excess per request is constant. Changing the
rank can invalidate that calculation.

## Charge the path to purchase

Use the [same contract](retry-budget.md#why-the-bound-depends-on-the-workload).
Start after a common paid prefix with a fixed nonempty tail of length t.
Each request succeeds at the same rank e+1 until consolidation.
It pays one fetch plus e extra. After serving a request, either
retain the tail or fetch all t records again and publish a consolidated
directory for B = t+1 including its selector write. Later requests
pay one fetch each. No failures, appends, switches, final drain,
external clock, saved payload or purchase before the first reply.

Count all restart-visible choices before consolidation. A
deterministic rule can use t and the measured rank on every
request. For these fixed values its [transition](../../Applications/Durability/RetryMemory.lean)
maps each state to another state or a purchase. Charge one selector
write for changing state and zero for staying. A paid write that
leaves the same state cannot help. This is a logical price for
direct fetches and selector writes. It excludes pointer traversal,
trie staging, word width and the work of measuring the tail length.
There is no charge here for the common prefix.

For N positive requests the minimum with advance knowledge is

    N + min(N e, e+B).

Buying on the first reply costs no more than any later purchase.
The alternative is never to buy. For e at most one, paying for
every scan already gives factor two, even on an arbitrarily long
run. Use a single self-loop and leave the selector untouched.

For e at least two, a reader with that guarantee must buy eventually.
Otherwise its extra cost grows by e each request while the buyer's
extra cost stays fixed. Suppose it buys at request m. The m
pre-decision states must all differ, since each determines a unique
remaining delay to purchase. This is the earlier `delay_bound`.
In particular, all m−1 earlier transitions incurred writes. At that
horizon `at_purchase` gives

    m(1+e) + (m−1) + (t+1).

Even twice the cost of never buying must cover this amount.
Simplifying gives m e ≥ t. Therefore c available states require
c e ≥ t. The decisive excess is two, or rank three.

## Reach the bound

Use C = ⌈t/2⌉ states numbered from zero. For e ≥ 2 and counter i,
buy once (i+1)e ≥ t. Otherwise increment if possible and stay
at the last state on overflow. Starting at zero with C states,
`deadline` shows the first purchase occurs exactly at
m = ⌈t/e⌉. The overflow branch is unreachable on this stable run.

Before purchase, even including one write per request, the price
is at most twice the scan bill. Waiting is optimal there because
N e < t. From purchase onward the price is

    N + m e + (m−1) + B.

At N = m this is at most twice the scan bill by m e ≥ t.
It is also at most twice the first-purchase bill because
(m−1)e < t. Afterward each new request adds one to this reader
and at least one to the minimum. `threshold` proves both bounds.
`sufficient` covers all excesses with these states, and `sharp`
gives necessity from excess two for arbitrary deterministic
selectors. Thus C is exact when rank three is available. For
t = 1 or 2 the formula is one and an initial state is required.

## Check the boundary

The [driver](../../Examples/RetryMemory.lean) uses the same 31
lost acknowledgments as before, checks every requested rank in
that image, and runs the previous exact and coarse readers.
The new columns run the price recurrence directly on those ranks.
`uniform` identifies that recurrence on constant lists with the
state machine just analyzed. No new disk format or recovery
protocol is assumed.

```sh
direnv exec . lake build Examples.RetryMemory
printf 'import Examples.RetryMemory\n#eval StyleRepair.Publication.Restart.Maintenance.Budget.Memory.display\n' | direnv exec . lake env lean --stdin
```

Read each row as request count, first excess, total potential excess,
then the 15-state and 16-state deadlines, the exact 32-state excess
counter, the eight-state counter in units of four, and the minimum.

```text
[42, 1, 42, 84, 84, 137, 84, 75]
[15, 2, 30, 59, 60, 60, 45, 45]
[16, 2, 32, 62, 95, 95, 48, 48]
[54, 2, 108, 176, 133, 133, 162, 88]
[55, 2, 110, 179, 134, 134, 165, 89]
[42, 3, 126, 117, 117, 117, 168, 77]
[42, 9, 378, 113, 113, 113, 113, 83]
[15, 2, 68, 97, 98, 84, 96, 49]
[16, 2, 98, 160, 161, 85, 97, 50]
```

The first seven rows hold the rank fixed. On rank three, the
15-state deadline writes 14 changes, then stays at state 14.
It pays 3N+14 from then on. At 54 requests this ties twice
the minimum. At 55 it pays 179 against a minimum of 89. The
16-state reader pays for 15 changes and buys at request 16,
costing 134 at 55. These horizons concern the displayed rule.
The lower bound covers every deterministic 15-state rule.
Rounding each excess down to a multiple of four ignores excess
three completely. At 42 requests this costs 168 against 77.

## Changing ranks

The last two rows begin with excess two, followed by ⌊30/i⌋
for i from 2 through 15. The shorter run stops there. The
longer adds excess 30. The 16-state counter reaches state 15
without buying, then uses today's high excess to trigger purchase.
Its price reaches 161 against 50. The exact counter pays 85.

In fact this deadline has no constant guarantee over growing
tails. For m positive take t = 2·2ᵐ+1. For j from zero through
m−1 use a block of 2ʲ requests each with excess 2^(m−j).
All those ranks fit and each block incurs 2ᵐ excess. Even
at the last request of a block the request number times the
current excess is below t. No purchase occurs during the
2ᵐ−1 requests, and all increments fit. Immediate purchase
after the first answer costs N + 2ᵐ + t + 1, at most 5·2ᵐ.
Taking m = 5k+1 defeats factor k. `unbounded` proves this
for the deadline assuming the tail supplies those ranks.
It leaves open what a different selector could do with the
same number of states on changing ranks.
