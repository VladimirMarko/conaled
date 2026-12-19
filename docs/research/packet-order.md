# Can a cheaper decoder keep the chosen answer?

**Yes on this input, but the first cheapest plan loses it.**
The [packet project](packet-parser.md) needs an exact witness even when
a cheaper caller sees only success. The independent
[17-coordinate decoder](packet-sharing.md) exposes the same issue when
choosing the order of computation. In [#1487](https://github.com/VladimirMarko/conaled/issues/1487)
we can certify the cheapest plan for the stronger demand without a
general law saying that ties survive reordering.

## One problem, three callers

Number bits from zero. Write each three-bit column as an integer with
the low bit first. Use five copies of 1, five of 2, two each of 4, 7
and 3, then 5. A legal assignment chooses columns whose XOR is zero.
Minimize Hamming distance from the word with its only one at position
5. No decoding order enters this specification.

There are five optima. Flip exactly one bit in positions 5 through 9.
The input itself violates the constraint. Any one-bit repair must
supply the missing column 2. The [proof](../../Examples/DecoderSelection.lean)
checks this argument. The identity order selects {5,9}. A caller can
request the distance, any minimizer or the exact original assignment.

The work unit is one binary extension tested against suffix feasibility,
including one symbol cost. The cap counts the maximum number of **live
syndromes** at a cut, including endpoints. The comparison family for the
lower bound is all permutations of the 17 labels with this decoder.
The following orders use six contiguous groups A through F in the
column order above, ascending original indices within each group.

| Order | Peak | Tests | Selected support | Meets the exact request |
|---|---:|---:|---|---|
| Direct ABCDEF | 8 | 130 | {5,9} | Yes |
| Hand swap positions 0 and 5 in direct | 8 | 146 | empty | No |
| Four-state ABEFCD | 4 | 102 | {5,9} | Yes |
| Eight-state ACEDFB | 8 | 98 | empty | No |
| Eight-state ACEFDB | 8 | 98 | {5,9} | Yes |

All five score one. A two-state cap is impossible. In particular, a
failed attempt to use the direct route with four states is a failure of
that plan alone. ABEFCD works. At eight states, reject ACEDFB for the
exact request even though it saves four tests over ABEFCD. On zero
input the unique optimum is zero and all the orders agree.

## Which laws reach the executable?

The [client](../../Examples/PacketOrder.lean) composes these steps.

1. Each labelled factor offers two contributions at their signed fees.
   [Min-plus convolution](../../Applications/Matroid/SyndromeProduct.lean)
   takes the minimum over decompositions of a syndrome. The empty
   product has cost zero at zero and infinity elsewhere. With distinct
   labels, `score_le` identifies a bounded score with an assignment on
   those labels. Coverage makes this the original objective. Rearranging
   distinct labels preserves assignments and the sum of their fees
   (`score_perm`, `same_product`). Repetition would allow independent
   choices for one coordinate.
2. At a cut, retain the syndromes reached from the prefix that can
   still reach zero through the suffix. [Pruning and reconstruction](../../Applications/Matroid/SyndromeScores.lean)
   use the stored suffix reduction and minimum score per key. Two
   prefixes at the same syndrome have the same available extensions.
   Additive costs preserve dominance. `all_cuts` checks both directions
   of live support, every stored score and the final distance on
   the actual prepared layers. The [execution meter](../../Examples/DecoderMeter.lean)
   counts two trials per key before each letter, including candidates
   pruned immediately. Counts of surviving edges can be smaller.
3. To count minimizers, [change coefficients](../../Applications/Matroid/SyndromeMultiplicity.lean)
   to costs with multiplicity. Forgetting counts respects both operations
   and the units, so maps through the product. The count of optimal
   assignments uses a permutation with no duplicate labels. `stable_result`
   checks count five and distance one. This is a mathematical observation.
   The installed winner table does not compute the count.
4. A key's earliest minimum wins when candidates are traversed in their
   given order. The [decoder](../../Applications/Matroid/SyndromeDecoder.lean)
   folds from the right, retaining the position of the last occurrence
   of a syndrome and replacing its contents on an equal score. Permuting
   the factors need not preserve the selected history. Equal score and
   count do not imply equal witnesses. The two eight-state winners even
   have the same list of live widths. A proof of uniqueness suffices
   (`unique_choice`). Otherwise compare with an authenticated witness or
   supply a selection law.

The exact request takes a target vector. `authenticated` proves this
particular target agrees with the reference using the earlier identity
proof. This evidence matters at cap four, where running the reference
to obtain the target would violate the cap. With only a request for
the unknown reference witness, these checks cannot justify inventing
one. Charge prior reference work separately or refuse that route.

On the parser, ordered concatenation and first success have no general
permutation law. The [origin trial](packet-origins.md) transported the
chosen slot through reversal by changing how it was read. Discarding
duplicate witnesses or treating the first remaining entry as the
original witness can change the answer. Checking demand before pricing
and keeping a verified witness transfer both carry over. Binary span
ranks and the order theorem depend on this code's particular algebra.

## Replay a bound without finding an order

[The earlier planner](matroid-coefficients.md#choosing-under-a-state-budget)
can charge a penalty for each cut whose dimension exceeds w. Our state cap
is 2^w. A feasible order costs at most U = 17 × 2 × 2^w. One violation
adds U+1, so a lower bound above U excludes every feasible order.
Parallel columns satisfy the existing [block theorem](../../Applications/Matroid/BlockOrder.lean)
for this penalized objective. Its best grouped value equals the unrestricted
best value. The theorem does not group arbitrary witness requirements.

The proposed evidence consists of a permutation and 64 natural numbers
indexed by subsets of groups. The low bit denotes A. Use the existing
boundary and internal charges for each remaining set and possible first
group. [The verifier](../../Applications/Matroid/SubsetLower.lean) checks
zero on the empty mask and 192 inequalities of this form.

~~~text
bound(S) ≤ boundary(S, internal(x, S minus x, bound(S minus x)))
~~~

The two charges must respect permutation of their set arguments and be
monotone in the incoming bound. Induction gives a lower bound on **every**
order of that subset. The checker never has to pick a minimizing next
group. A weak table can pass but fail to meet the measured work of
the proposal. Equality is essential. A missing array cell reads as zero,
so it too must pass the inequalities. Inflating the final eight-state
entry to 99 fails the local check.

`screen` checks the cap before executing a proposed exact comparison.
`choose` filters the supplied catalog before ranking by tests. `verify`
can instead check an individual plan with no catalog or search. It
requires admission, equality with the full-mask lower bound and the
local inequalities. `verified` gives the requested observation, the
actual test count and its global minimum under the cap. For this input
the stronger caller also attains the unrestricted lower bound. Where
this fails, a restricted minimum needs further evidence. A missed plan,
a timeout and a loose lower bound each leave that question open.

At two states the bound is 512 against U = 68. At four and eight the
bounds are 102 and 98. A separate [enumerator](../../experiments/packet-sharing/orders.py)
visits all 720 permutations of groups. It uses XOR spans and an ordered
dictionary for tie handling. Filtering by the reference support before
minimizing tests and then taking the lexicographically first order gives
ABEFCD and ACEFDB. Of the 40 cheapest grouped plans at four states, 28
keep the witness. At eight, 12 of 16 keep it. Enumeration of all 131072
assignments independently checks the live widths at each reported cut,
minimum, count and assignment membership. The Lean proofs establish the
unrestricted bounds even though these proposal counts concern groups.

## When to pay for a better order

Observed milliseconds on dalco in one Lean interpreter replay, rounded.
Preparation constructs 17 layers. Cold execution includes its own
preparation. The last column runs 16 identical inputs on the prepared
layers, retaining the vectors. It does not reuse a prior output.

| Plan | Prepare | Cold one | Prepared sixteen |
|---|---:|---:|---:|
| Direct | 9.12 | 22.05 | 204.10 |
| Swap | 9.12 | 23.23 | 228.50 |
| ABEFCD | 9.11 | 18.32 | 151.79 |
| ACEDFB | 9.64 | 17.03 | 123.34 |
| ACEFDB | 9.55 | 17.37 | 123.95 |

The ordinary block search took 99, 99 and 101 ms at the three caps.
It compares 192 possible deletions across 64 entries per cap. The
separate Python proposal pass over all grouped orders took 138 ms,
including the zero-input control and excluding full assignment enumeration.
The Lean checker spent 150 ms on the obstruction and 188, 170 and
187 ms on the three admitted plans respectively. It checks inequalities
individually, recomputing some common boundary costs. An exact comparison
also runs the candidate to check the target. No timing includes imports,
the Lean proof audit or subsequent display of the reported vectors.
The execution figures exclude the separate run that collects widths.
These observations depend on load, order and implementation.

At cap eight with the original exact request, even 16 runs saved only
about 80 ms relative to retaining the direct layers. That does not repay
a new 187 ms check. Keep direct for a short workload when evidence is
absent. At cap four the reference exceeds the limit. With checked
evidence amortize across compatible calls. The order certificate and
suffix reductions depend on columns and order. The lower table also
depends on the cap, grouping and tariff. Its inequalities are independent
of input and fees. A new input or fee can change the exact selection.
Recheck that observation, including where the reference evidence came
from. Past timing samples have their own context requirements.

These counts are for the particular pruned decoder. The cap excludes
candidate lists, predecessor chains, retained reductions, returned
vectors, search and certificates. The full interpreter replay peaked
at 3,946,148 KiB for the process including imports, measured by
`resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` in a fresh
Python parent on Linux. It cannot isolate decoder allocations. Neither
a reduction in peak live syndromes nor four fewer tests implies a
particular byte or elapsed-time saving.

**Decision.** Keep finite admission and the independent lower-bound
checker. The author still supplies the assignment semantics, tariff,
legal permutations, grouping proof, target evidence and charging boundary.
The successful exact plan came from changing which proposals we consider.
No new optimizer syntax was needed. Do not infer a global optimum for
an arbitrary extra constraint from an optimum over the four offers.

## Replay

From the development shell, build the certificates and run without
search. The first command after the build exercises only the four-state
case. The second compares all plans, including the direct and swapped
controls, each with its own peak. Output shows order, tests, widths,
support, distance and nanoseconds for preparation, one cold call and
16 prepared calls.

~~~sh
lake build Examples.PacketOrder
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean four
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean
~~~

Separately reproduce the original search, regenerate the three bound
arrays and check the independent proposals. The printed search times
exclude regenerating the arrays for comparison.

~~~sh
lake env lean -EhasSorry --run experiments/packet-sharing/Replay.lean search
lake env python3 -B experiments/packet-sharing/orders.py
~~~
