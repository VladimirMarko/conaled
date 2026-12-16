# One selector for stable and changing ranks

The [deadline](retry-memory.md) needs four bits for 31 retained
records but can lose arbitrarily much as ranks vary and the tail
grows. The [excess counter](retry-budget.md) handles both kinds of
workload with five bits. A [paired counter](../../Applications/Durability/PairedCredit.lean)
gets both guarantees with four. It uses the current rank to decide
between two possible values of the old counter.

## Price and state

Start after the same paid prefix as the deadline. Use a fixed
positive tail length t. A successful hit of rank e+1 costs 1+e
fetches. After replying we may pay B = t+1 for a purchase, covering
a fresh scan and a selector write. All later hits then cost one.
Before buying, a changed state costs one write and a self-loop
costs nothing. There is no other persistent signal. For N positive
requests with excesses summing to S and first excess a, the
future-aware price is

    N + min(S, a+B).

Every purchase pays at least the first excess. Buying after the
first reply attains that branch. Never buying attains the other.
The empty run costs zero.

Use ⌈t/2⌉ states. This is optimal among deterministic rules with
a factor of two for every constant rank and unknown horizon when
rank three is available, by the [state lower bound](retry-memory.md#charge-the-path-to-purchase).
The selected directory distinguishes whether we have already bought.
There is no clock, stored prior rank or request count.

State i stands for 2i or 2i+1 and starts at zero. For e ≤ 1,
stay put. For e ≥ 2, take the odd value if e divides it and
the even value otherwise. Add e to this guess. Buy if the sum
reaches t. Otherwise store half the sum rounded down.

### Identical ranks

After k scans before purchase of a constant excess e ≥ 2, the true credit
k e is one of the pair. At most one member is a multiple of e.
Thus `exact_guess` recovers the true value, including at zero.
The next state represents (k+1)e or we buy.
Every scan and state change is charged.

`transfer` transports the old deadline to these states. The first
purchase still occurs at ⌈t/e⌉. The [earlier threshold argument](retry-memory.md#reach-the-bound)
counts the writes up to that point and proves factor two. Low
excesses still need no purchase. `stable` and [`bill_replicate`](../../Applications/Durability/RetryMemory.lean) cover
the resulting deterministic transition and list price.

### Changing ranks

Now neither candidate need be correct. Let P be the price of a
suffix starting at i, N its length and S its excess sum. For
each e ≤ B, `bounds` proves both inequalities by induction.

    P      ≤ 3(N+S) + 2i
    P + 2i ≤ 3(N+B)

The first compares with scanning, allowing for earlier credit that
might trigger an early purchase. The second reserves room for
buying late. At a high rank without purchase, the new state j has

    2i + e − 1 ≤ 2j ≤ 2i + e + 1.

One unit of uncertainty fits alongside the base fetch and write
in the second inequality. The first uses e ≥ 2. Low ranks leave
the state unchanged. At purchase, t ≤ 2i+1+e and e ≤ B control
the two comparisons respectively. Starting at zero gives a bound
of 3(N + min(S,B)), hence at most three times the future-aware
price even with its compulsory first excess.

This factor is sharp for this rule. Take excesses 0, t−1, t−1
with t ≥ 3. The first large hit misses the threshold by one.
The second pays again and buys. The price is 3t+3 by `large_jump`,
against t+4 for buying on the first reply. The ratio tends to
three. This example alone concerns one rule.

### Why more states cannot lower the uniform mixed factor

Take any deterministic reader with factor two on stable retries.
It may use arbitrary state, with the same write charges. Give it
m hits of constant excess e ≥ 2 with m e < t. The stable
[minimum purchase time](../../Applications/Durability/RetryMemory.lean)
proved by `purchase_floor` prevents
a purchase on that prefix. Since the reader has no view of the
future, the prefix must still cost m(e+2) when we follow it with
two hits of excess t−1. This includes m state changes. Those
last hits cost at least 2t together, whether the reader buys after
the first or scans again. This is `forced`. For t = 31, m = 6
and e = 5 it forces at least 104 against buying early for 45.

Now set e = m and t = m²+1 for m ≥ 2. All three kinds of charge
use the same t throughout each run. The lower bound is
3m²+2m+2. Buying after one hit costs m²+2m+4. Their ratio
tends to three. More precisely, `sharp_mixed` proves a ratio above
3 − 1/k whenever k is a positive integer and m ≥ 6k. The checked
case m = 60 gives a ratio above 2.9. No smaller constant than
three works uniformly over tails while keeping factor two on
identical ranks. This argument
allows more states but assumes deterministic choices without a
free clock. It does not show that three is optimal at each fixed t.

## Run a real selector

[Budget.Policy](../../Examples/RetryBudget.lean) factors the existing
post-reply choice out of the journal proof. Both the old counter
and [Pair.choose](../../Examples/PairedRetry.lean) use the same
response, commit, replay and validity laws. `projected` compares
the full reply list and every final keyed read against the reference
from any valid represented start, including failed selector updates.

The cost theorem is narrower. Configure the counter for the actual
tail length. Each request must satisfy `Stable` on the same initial
image, with its own rank. It must replay successfully, leave that
image unchanged before consolidation and have no tail access on
the flushed image. `cost_eq` then matches the price recurrence
exactly, including `chargeOne` for the selected action. `mixed`
transfers the changing-rank guarantee to the journal. Failures,
appends, switches and a required final flush are outside these
prices. Selector encoding, arithmetic, traversing to measure the
tail, staging nodes and durability barriers are separate costs.

Run the [comparison](../../Examples/PairedWork.lean).

```sh
direnv exec . lake build Examples.PairedWork
printf 'import Examples.PairedWork\n#eval StyleRepair.Publication.Restart.Maintenance.Budget.Pair.display\n' | direnv exec . lake env lean --stdin
```

Columns give N, a, S, the 16-state deadline recurrence, the 32-state
exact counter, the eight-state width-four counter, the 16-state
paired counter and the minimum. The driver checks ranks on the
31-record image, runs the latter three selectors and compares the
paired charge against its independently defined recurrence.

```text
[42, 0, 0, 42, 42, 42, 42, 42]
[42, 1, 42, 84, 137, 84, 84, 75]
[15, 2, 30, 60, 60, 45, 60, 45]
[16, 2, 32, 95, 95, 48, 95, 48]
[55, 2, 110, 134, 134, 165, 134, 89]
[42, 3, 126, 117, 117, 168, 117, 77]
[42, 9, 378, 113, 113, 113, 113, 83]
[15, 2, 68, 98, 84, 96, 84, 49]
[16, 2, 98, 161, 85, 97, 85, 50]
[16, 30, 98, 110, 81, 102, 81, 78]
[3, 0, 60, 96, 96, 96, 96, 35]
[3, 1, 61, 97, 98, 97, 97, 36]
[8, 5, 90, 106, 106, 106, 106, 45]
[13, 2, 60, 86, 117, 74, 82, 47]
[6, 30, 35, 43, 72, 42, 74, 41]
```

For the [descending sequence](retry-memory.md) ending in excess
30, pairing recovers 85 against 161 for the deadline. Reversing
that sequence costs 81. Six alternating pairs of excesses 2 and
3 followed by 30 cost 82 against 117 for exact counting. Starting
with 30, then 1, 1, 1, 0 and 2, pairing loses at 74 against 72
for exact counting and 43 for the deadline. On constant excess
two, the coarse reader wins at 16 requests by avoiding all writes,
but loses at 55. The advantage of pairing is the joint guarantee
at minimum stable capacity.
