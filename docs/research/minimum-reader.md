# Nineteen states for a thirty-one-record journal

[Buying at 21 credits](trade.md) attains the best possible mixed
ratio 86/35 for deterministic readers on 31 records. We can eliminate
two of the 21 states. Four bits would give only 16, which cannot
attain the bound.

Use the same successful serialized hits of excess e between zero
and 30. A hit costs 1+e until purchase, then one. A changed
counter costs one extra and a purchase costs 32 including the
write. Current state and current excess determine the next move.
The first scan is compulsory. No clock or previous rank is free.

## Upper bound

Start with zero credit. Ignore zeros and ones. Otherwise add the
excess, buying at 21. Represent 19 and 20 by 19. This works because
either value buys on the next excess of at least two. Thus the
[smaller reader](../../Applications/Durability/Nineteen.lean)
uses zero and 2 through 19. All 19 are reached from zero by at most
one request. As before, the selected directory identifies a completed
purchase.

Delete all ones after the first request. Restoring any of them adds
at most two to our bill and at least one to the minimum with advance
knowledge. This follows from the two possible costs, scanning every
time or buying after the first request. The latter depends on the
first excess. Hence if the first excess is one, replace it by zero
instead of deleting it. Reversing that change adds one to both
costs. On the transformed list the compressed reader costs
at most as much as the exact reader. The proof of `simulate`
starts from any exact credit except one. The exact reader can reach
one on the original list, but filtering out unit excesses prevents
that transition from zero. Ignoring ones for credit can save writes
on the original list. Merging credits 19 and 20 saves states.
`achieves` handles the leading one separately and applies
`Trade.worst31`. This covers every finite horizon, including
arbitrarily long runs of cheap self-loops.

## Lower bound

Start with the weaker test of rank three alone. The reader must
eventually buy, because three exceeds 86/35. If it buys on hit k,
all k states through the purchase decision are distinct by
determinism. Its bill through purchase is 4k+31. To match scanning
it needs 35(4k+31) ≤ 86·3k, so k ≥ 10. This test leaves open four bits.

For the sharper test, assign a state two allowances a and b. For
every future list of length n and total excess S, require its
remaining bill P to satisfy

    35 P ≤ 86 n + min(a + 86 S, b).

The first branch compares with scanning. The second compares with
buying immediately on the original history. The allowances are proof
parameters. A reader does not get to store them without charge.

1. A purchase on e requires a + 51(e+1) ≥ 1120 by stopping there.
   For e ≥ 2 a self-loop is impossible, since repeating it costs
   at least three per hit forever. A change to another unbought
   state on e therefore gives that state allowances
   a + 51e + 16 and b + 16 − 35e. The proof truncates subtraction
   at zero, which only weakens the requirement.
2. Every such state needs b ≥ 2119. Give it excess 30. Buying
   immediately costs 63, hence requires 35·63 − 86 = 2119.
   Otherwise give it two more hits of 30. Even omitting a write,
   the three together cost at least 31+62, a stronger constraint.
3. The initial zero request cannot buy. If it changes state, the
   new allowances are 16 and 2768. Then 18 followed by 2 forces
   two changes. At the second decision even 16 + 51·18 + 16 +
   51·3 = 1103 falls short of 1120. The remaining b would be
   2768 + 32 − 35·20 = 2100, impossible.
4. Thus zero leaves the initial state intact. Compare each suffix
   directly with scanning, and prefix it with zero to compare with
   buying immediately. Together these give initial allowances
   0 and 86·32 + 51 = 2803.
5. Each first excess from 2 through 19 forces a change. For any
   two e < f in this interval, next request 20−e. After e, buying
   is too early because 51·20 + 16 + 51 = 1087. After f, waiting
   would leave b at most 2803 + 32 − 35·21 = 2100. The two states
   must therefore be distinct.

This gives 18 distinguishable states in addition to the initial one.
The proof of `capacity` constructs the injection directly. No search
or limit on the reader's state space enters the argument.

## Replay

Run the [journal comparison](../../Examples/MinimumReader.lean).

```sh
direnv exec . lake build Examples.MinimumReader
printf 'import Examples.MinimumReader\n#eval StyleRepair.Publication.Restart.Maintenance.Budget.Minimum.display\n' | direnv exec . lake env lean --stdin
```

Each row gives length, total excess, bills at 16, 21 and 19 states,
and the minimum with advance knowledge.

```text
[3, 50, 86, 86, 86, 35]
[3, 49, 85, 85, 85, 35]
[4, 50, 88, 88, 88, 36]
[4, 51, 89, 58, 58, 36]
[4, 51, 89, 59, 89, 54]
[3, 51, 87, 57, 87, 36]
[80, 80, 160, 153, 160, 113]
[10, 20, 40, 40, 40, 30]
[11, 22, 44, 75, 75, 33]
[30, 60, 109, 94, 94, 64]
[16, 98, 85, 77, 77, 50]
[16, 98, 81, 78, 78, 78]
```

For 0,18,3,30 the paired reader pays 89 against 36, exceeding the
target. Both exact and compressed readers pay 58. On 18,1,2,30
ignoring the one delays purchase and raises the bill from 59 to
89. Compression preserves the guarantee and still costs five bits.
These are logical charges on the same journal under the stable hit
conditions of the counter adapter. No storage encoding or physical
write latency is assumed.
