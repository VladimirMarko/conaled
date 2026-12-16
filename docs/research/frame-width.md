# Can a frame header stand in for a group count?

Yes, if the records are close to distinct and the stream mixes narrow
and wide updates. For one reader, five pairs of singleton changes and a
pair touching every key cost 4,341 by raw length against 4,407 direct,
6,159 scan and 4,467 with a paid count. But a frame can have 49 records
and only one net change. A selector fooled by two such frames loses
even to fixed scan on the cancellation trial.

## Contract and derivation

Keep one cold reader, signed changes to both bags, a count and positivity
answer after every batch, and no terminal trace demand. Use the same
[grouped packets](shared-width.md) with a different size field. Each
[frame](../../Applications/Incremental/Matching/Frame.lean) supplies its
raw length before grouping. Copy that length into the packet without
counting emitted groups. One scratch is reused. Each key emits at most
one group with its vector sum, and zero vectors emit nothing.

`delivered` gives every acceptance flag, count, signed change and positivity
answer against the raw oracle and the final invariant for any history.
`step` identifies the packet transition with the ungrouped choice used
in the price recurrence. These use the same ordered groups and reader
validation as before. Correct answers do not depend on an accurate
estimate of net changes. The price guarantee does use the actual raw
length. The Lean frame includes an equality proof, erased at execution.
The measurement harness constructs examples from lists, with no claim
that obtaining a list length is free.

For n keys, r raw records and k emitted groups, drain gives k ≤ r.
On an accepted nonempty update, use direct at cost 4k when
4r ≤ 3n and scan at cost 3n otherwise. Compute the threshold once
as ⌊3n/4⌋. Compared with the exact choice, the only possible mistake
is a scan when direct suffices. The loss is then

    3n − 4k ≤ 4(r − k).

Rejected and empty updates pay no branch cost. Both moves leave the
trace cold, and inactivity preserves the prior status. Thus the bound
adds across the whole history, even with an initially warm reader
paying a common first drop. `regret` sums over all frames, including
any suppressed entries on inactive ones.

## What the producer pays

Use the [one-reader prices](shared-width.md#logical-prices). With B
batches, R raw records, G emitted groups, C validation checks, K installed
groups and initial bag sizes l and u, the common cost including grouping,
packet delivery, validation, installation and answers is

    13n + 7(l+u) + 2l + 5 + 9R + G + 10B + 6C + 5K.

Add the branch costs and, except for fixed policies, two units to set
the threshold and three per active packet for reading the hint, comparing
and dispatching. A supplied exact group count pays nothing else. Counting
it in the producer instead adds G increments and B header stores. The
raw variant adds 2B to read and copy the existing input length, even
on rejection. All three selectors use one size field in the output
packet. There is no new index. If the producer starts with bare lists,
add the work to create raw headers. Even just R increments and B stores
on top of this route erase any advantage over counting groups. The common
vector, storage and unit arithmetic assumptions are unchanged.

Let P be the total with supplied exact count. The framed total is
at most P + 4(R−G) + 2B. Since P ≥ 9R + 10B, it is at most 13P/9.
`with_delivery` proves the ratio using only that lower bound on the
work common to both variants.

The fixed direct policy has a better worst-case guarantee. Each accepted
group already pays at least 21 common units, nine for a contributing
record, one for emission, six for validation and five for installation.
As k ≤ n, even the cheaper branch costs at least 3k. By
[`exact_saving`](../../Applications/Incremental/Matching/Packet.lean)
the branch penalty of direct is the sum of savings foregone, at most k
per active packet. Thus `direct_bound` gives a factor of 25/24 against
supplied exact even before charging exact for selection. For full packets
of n distinct keys, every group costs 21 common units plus four direct
or three exact. Repeating enough such packets to amortize setup and
letting n grow makes the fixed batch and selection overheads negligible.
The case for a header depends on knowing the mix of workloads.

## Why 13/9 is sharp

Take d positive, n = 4d and start empty. Repeat d times a pair of
frames, first adding 3d+1 copies of (1,1) at key zero, then subtracting
the same copies. All 2d frames succeed. Each checks and installs one
group and pays for exactly one dispatch. Raw length always exceeds
the threshold by one, choosing 12d over four. Substitution gives

    supplied exact = 54d² + 128d + 7
    raw header     = 78d² + 124d + 7.

Their ratio tends to 13/9. The family and the substitution above
explain sharpness. The Lean example `limiting` checks the arithmetic
approach to the bound for these polynomials, and the driver checks
the actual frames for four sizes. The universal upper bound applies
independently of this family.

## Replay

Run the [comparison](../../Examples/FrameWork.lean).

```sh
direnv exec . lake build Examples.FrameWork
printf 'import Examples.FrameWork\n#eval Examples.FrameWork.display\n' | direnv exec . lake env lean --stdin
```

Read each row as B, R, G, active packets, decisions different from
supplied exact, common cost and five totals in order of direct, scan,
supplied exact, counted exact and raw length. The first twelve trials
have 64 keys and all start with empty bags. The last four use the
family above. The driver checks the raw observations, downstream count
and resulting rows and compares realized branch costs with the recurrence.

```text
empty [3, 3, 1, 0, 0, 901, 901, 901, 903, 907, 909]
rejected [2, 128, 128, 1, 0, 2847, 3103, 3039, 3044, 3174, 3048]
sparse [32, 32, 32, 32, 0, 1829, 1957, 7973, 2055, 2119, 2119]
dense [32, 2048, 2048, 32, 0, 44165, 52357, 50309, 50407, 52487, 50471]
mixed [6, 132, 130, 3, 0, 3640, 4156, 4216, 4039, 4175, 4051]
bursts [52, 304, 304, 52, 0, 7741, 8957, 17725, 8859, 9215, 8963]
helpful [12, 138, 138, 12, 0, 3855, 4407, 6159, 4317, 4467, 4341]
repeat [4, 256, 130, 4, 2, 4741, 5261, 5509, 5147, 5281, 5531]
cancel [4, 226, 130, 4, 2, 4471, 4991, 5239, 4877, 5011, 5261]
zero [4, 256, 65, 0, 0, 3258, 3258, 3258, 3260, 3329, 3268]
edge [2, 97, 97, 2, 0, 2894, 3282, 3278, 3286, 3385, 3290]
padded [2, 98, 97, 2, 1, 2903, 3291, 3287, 3295, 3394, 3299]
stress1 [2, 8, 2, 2, 2, 173, 181, 197, 189, 193, 209]
stress4 [8, 104, 8, 8, 8, 1325, 1357, 1709, 1383, 1399, 1751]
stress16 [32, 1568, 32, 32, 32, 15653, 15781, 21797, 15879, 15943, 21959]
stress64 [128, 24704, 128, 128, 128, 228485, 228997, 326789, 229383, 229639, 327431]
```

The burst history loses by six against direct despite making every
decision correctly. Charging both sides of the header copy matters.
The helpful case has fewer small packets per dense pair. In repeat
and cancel, the first two frames collapse to one group each. The latter
uses 24 cancelling pairs and one leftover change per frame. Both pay
two unnecessary scans. The zero case includes rejected removals,
complete cancellation and an empty frame. It pays for every header,
yet makes no decision. Padding a 48-key packet with one duplicate at
the threshold changes the decision without changing its branch cost.
These are logical prices for given workloads. Picking a policy for a
future stream still requires information about that stream.
