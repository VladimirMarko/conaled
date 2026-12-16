# What a retry counter buys

In the [restart experiment](retry-policy.md), the system can answer a
successful retry and then choose whether to consolidate the directory.
The future workload is unknown. With a tail of 31 records, rank ten
and an intact selector, **five bits suffice to stay within twice the
best cost for every stopping point**. One bit cannot give that guarantee
for all ranks in this same tail. The price covers direct record fetches
and maintenance selector writes. It excludes traversal and trie
writes, which appear separately below.

## Counter and contract

Use the same selected image, ordinary publication, immutable staging and
serialized choices as before. [The reader](../../Examples/RetryBudget.lean)
adds a credit in 0 through cap to the selector. It learns a rank only
from a successful tail replay. The lookup reverses the recent list and
counts records tested in chronological order through the first match.
For such a hit the policy walks the selected tail again to learn its
length t. It never asks for the future number of requests.

* Add rank minus one to the credit. At t+1 or more stage the entire
  tail, select it and reset the credit together. Otherwise save the
  new value if it fits. On overflow below the purchase threshold leave
  the credit alone. The guarantee requires capacity at least t.
* The coarse alternative uses units of b records, rounding each excess
  **down** separately and comparing the resulting total times b to t+1.
  A credit capacity of seven units covers every unspent multiple of
  four below 32. This saves two persistent bits here.
* Any zero signal, including an indexed replay, asks to clear credit.
  Write a changed counter even on a reset. Identical credit needs no
  write. A failed selector attempt leaves the previous credit alongside
  the ordinary command result, even when a reset fails. Charge failed
  writes and any abandoned staging.

The credit can affect maintenance only. `next_eq` uses the existing
projection of a tagged search and preservation of the directory's
first match through a flush. `history` carries validity across arbitrary
commands and failed selections. From a valid represented image,
`correct` gives every reference reply and all final reads for every
finite history. The old immutable roots remain independently usable.

## Why the bound depends on the workload

For the price guarantee, take a common retained root at zero credit,
a fixed successful tail replay and no failures, appends, switches,
reset commands, final drain or pre-purchase before the first answer.
`Stable` checks that serving the replay preserves the ordinary image
and returns the same rank each time until purchase. Afterwards the
same replay preserves the flushed image with a zero signal. In this
selected successful case pay one indexed fetch. No reader may keep
a fetched record for use in the next request or reuse it in a flush.

For rank e+1 and N positive requests, pay N unavoidable fetches.
The purchase fee B = t+1 comprises t new fetches and one selector
write. A reader knowing the horizon also pays the first e extra
fetches. Its choices are to wait forever or buy at the first reply
boundary, since later purchase saves no more and costs the same.
Its minimum is N + min(Ne,e+B). Counter writes give the reader
with advance knowledge no advantage.

The [price calculation](../../Applications/Durability/RetryBudget.lean)
charges at most N counter writes. Before purchase the sum paid in
excess fetches is below B. The crossing request adds at most e.
Thus the total is at most 2N + 2B + e. It is also at most 2N + 2Ne
because purchase implies Ne ≥ B. These two bounds prove the factor
two. `accumulated_eq` uses the very same capacity test as the reader.
`replayCost_eq` transfers this calculation through the actual saved
states. `stable_price` combines the results. On the 31-offer example
Lean checked both stability and the specialization to every horizon.
The two concrete conversions reached the default recursion depth,
then passed at local depth 2,000 with the usual heartbeat limit.

When ranks vary, let E be their total excess without consolidation.
N + min(E,B) is a lower bound even if purchase were allowed at the
start. Every excess is at most B, so the same argument gives factor
three in `variable_price`. This rank model is sharp in the limit.
For ranks 2,t,t with t ≥ 3 the reader accumulates t before the last
request, then buys on that last request at total cost 3B+2.
Immediate purchase costs B+4 and waiting costs at least as much.
`large_last` checks the arithmetic. The workload comparison needs
a tail with available distinct keys at those ranks.

## Why fixed memory falls short

For a fixed identical retry let a deterministic reader have c possible
persistent states before consolidation. Include every surviving hint
in that count. If it ever purchases, it does so by request c. Otherwise
a pre-purchase state repeats and the delay repeats too. Formally,
`delay_bound` shows that every remaining delay through zero requires
a different state.

For any target factor k, take rank r with r−1 ≥ k and fee B > kcr.
If the reader buys, stop there. The fee alone exceeds k times the
cost of just serving these requests. If it never buys, choose
k(r+B)+1 requests. The repeated scans exceed k times the price of
buying after the first one. `limited_loss` needs only lower bounds on
these two costs. `floorCost_lower` instantiates them even if saving
every hint is free. With two states, rank four and B = 32 this
already excludes factor two. The argument concerns this menu and
deterministic choices, with no external clock or growing log for
policy state. It gives no lower bound for randomized readers.

## Replay and charges

Use the [comparison driver](../../Examples/RetryBudgetWork.lean).
Every row starts independently after 31 lost acknowledgments with
append period 64. The initial directory already exists. Selector
capacity is 31 unless stated otherwise.

```sh
direnv exec . lake build Examples.RetryBudgetWork
printf 'import Examples.RetryBudgetWork\n#eval StyleRepair.Publication.Restart.Maintenance.Budget.display\n' | direnv exec . lake env lean --stdin
```

Columns show direct fetches, lookup trie probes, tail reads for
reversal and staging, extra tail visits for length, maintenance trie
reads, staged trie writes, selected counter changes without a merge,
selected merges, failed selector attempts, final credit, reachable
directory nodes plus tail cells and the fetch-plus-selector bill.

```text
[10, 1, 31, 31, 0, 0, 1, 0, 0, 9, 37, 11]
[30, 3, 93, 93, 0, 0, 3, 0, 0, 27, 37, 33]
[71, 4, 155, 124, 6, 96, 3, 1, 0, 0, 96, 75]
[109, 270, 155, 124, 6, 96, 3, 1, 0, 0, 96, 113]
[109, 270, 155, 124, 6, 96, 3, 1, 0, 0, 96, 113]
[168, 42, 1302, 1302, 0, 0, 0, 0, 0, 0, 37, 168]
[106, 228, 372, 341, 6, 96, 10, 1, 0, 0, 96, 117]
[41, 10, 124, 124, 0, 0, 5, 0, 0, 9, 37, 46]
[72, 10, 155, 124, 6, 96, 3, 1, 1, 0, 96, 77]
[112, 5, 217, 155, 12, 192, 3, 1, 1, 0, 96, 117]
[686, 19, 1085, 589, 96, 1536, 3, 0, 16, 27, 37, 705]
[95, 7, 124, 93, 6, 96, 2, 1, 0, 0, 96, 98]
[42, 210, 1302, 1302, 0, 0, 0, 0, 0, 0, 37, 42]
[420, 42, 1302, 0, 0, 0, 0, 0, 0, 0, 37, 420]
[82, 288, 62, 0, 6, 96, 0, 1, 0, 0, 96, 83]
[91, 282, 93, 0, 6, 96, 1, 1, 0, 0, 96, 93]
[51, 2, 93, 0, 6, 96, 1, 1, 0, 0, 96, 53]
[20, 2, 62, 62, 0, 0, 2, 0, 0, 18, 37, 22]
```

1. Try rank ten for 1, 3, 4 and 42 requests. Three retries accumulate
   27. The fourth buys. Its bill of 75 compares with 40 for stopping
   without purchase. The 42-request bill is 113 against 83 with advance
   knowledge. These rows check the measured bill against the counter
   recurrence.
2. Repeat 42 times with three bits in units of four, first rank ten,
   then rank four. The latter never earns a unit and costs 168. The
   exact five-bit counter pays 117 on that same stream.
3. After three rank-ten requests, insert an indexed hit and retry rank
   ten once. Resetting costs a selector write. A failed reset leaves
   credit 27 so the next retry buys. In the next row the fourth
   rank-ten retry fails to select a merge. The fifth retries and
   succeeds, doubling staged trie writes. Now try 16 successive
   failures after the initial three successes. This costs 705 against
   60 if the reader buys after the first successful request and
   avoids all later attempts. Both readers face the same selection
   opportunities. The stable bound cannot cover these failures.
4. Ranks 2,31,31 cost 98. Repeating rank one 42 times never buys and
   costs 42 despite the high traversal cost.
5. Compare the [fixed, immediate at two and second policies](retry-policy.md)
   over 42 rank-ten retries. They cost 420, 83 and 93. On just two
   retries the second policy costs 53 and the counter 22. The
   one-bit policy's final credit column reports its bit.

The directory and traffic accounting follows the earlier grouped
reader. Count the prefix probes, reversed tail positions, tested
records, extra length passes and staged paths separately. A staged
merge rereads 31 records and writes 96 trie nodes even on failure.
The old root occupies 37 directory units, the selected new one 96.
These counts omit abandoned stages, journal payloads, temporary
reversal and batch space and allocator effects. Counters use
⌈log₂(cap+1)⌉ persistent bits under a packed representation, with
one atomic selector write per attempt regardless of that width.
This assumes it fits alongside the root. Local arithmetic, selector
reads and observer reloads are outside the bill. No runtime or
combined physical I/O guarantee follows.
