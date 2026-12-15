# How much repair follows from meaning?

[Comparison protocol](https://github.com/VladimirMarko/conaled/issues/1134#issuecomment-7738530198)
for [#109](https://github.com/VladimirMarko/conaled/issues/109) and
[#1012](https://github.com/VladimirMarko/conaled/issues/1012). The trials
take the initial input alone at preparation and require an exact answer
at every boundary. Unobserved intermediate work inside a batch is permitted.

**Use the laws to derive the local update and prove what must survive.
Keep representation and scheduling decisions explicit.** Changing both factors
inside the sum requires accounting for their joint change. For a concatenation, the
left result must become the right input. For an increasing operator,
the previous least solution is safe to grow. None of these facts gives a
cheap way to find the next affected item. They lead to different executable
algorithms even under the same observation contract.

## What was calculated?

| Client and independent meaning | Given by the author or caller | Calculated for the fragment | Chosen for execution |
|---|---|---|---|
| [Matching pairs](matching-pairs.md) by enumeration, acceptance flag, raw total, its change and positivity | A sum over fixed keys, arithmetic on two counts, simultaneous signed batches legal at final nonnegative counts | Interpret each supported body as old value with finite difference, or construct a dependency mask and a cache of intermediate results. Lift the local equation through a sum. | Index keys directly, group by accumulating into clear scratch, validate before installation. For a direct product only, specialize and skip zero factors. |
| [Ordered recognition](ordered-recognition.md) by machine run, Boolean only | Numbered finite states, executable transitions and final test, letter substitutions at fixed ranks | Tabulate the action of a letter, compose in reading order, cache at balanced splits. A substitution determines one path. | A whole vector per segment or the states of one run with replay until convergence. A closure representation can put the traversal back into observation. |
| [Reachability](least-reachability.md) by finite paths, every vertex including the source | Finite graph, fixed source, arbitrary edge assignments, monotone operator and a bound on strict ascents | Ascend to the new least solution on insertion. Old closure and distribution of successors over union give the seed and the rule for expanding only new marks. | Indexed adjacency lists, Boolean vectors, synchronous rounds or mark on push and drain a stack. Restart on deletion. |

Edits across boundaries are sequential. For pairs we group a batch before
validating it. A negative intermediate record can cancel. The word trial
requires a valid substitution index, including on a repeated edit. The graph
trial allows repeated assignments of either value. All three trials retain
changes even when today's observation is unchanged.

The arithmetic route interprets arbitrary supported scalar terms. Let-bound
uses can be visited repeatedly. The other two start with supplied functions
or a graph operator. No compiler discovers an adjacency structure, infers
a finite state enumeration or converts arbitrary recursion to these cases.

| Correctness boundary | Termination | Where fresh evaluation occurs |
|---|---|---|
| Both scalar calculations restore exactly the auxiliary state of a fresh row. [Updating a sum after one assignment](../../Applications/Incremental/VectorSum.lean) and [stateful composition](stateful-incremental.md) connect an integer delta to positivity. | Structural expression recursion and finite list traversals | Evaluate every initial contribution. Refresh recomputes affected nodes. The scan folds counts after accepted nonempty changes. A rejected batch retains the old index and emits zero change. |
| Multiplication of [ordered summaries](ordered-summary-implementation.md) agrees with concatenation. The unchanged right table accepts any new left output. A state link suffices for suffix replay. | Height decreases on descent. Replay consumes at most the remaining letters. | Prepare the whole tree or prefix trace. Rebuild one path or replay the suffix, possibly the whole word. The scan always runs all letters. |
| Path induction selects leastness. Both the scan and the stack restore marks for the exact edited graph. A closed set can contain a disconnected cycle. | Rank increases or pending work plus unmarked count decreases. | All routes start fresh. Both retained strategies restart for every deletion. Even growth can expose nearly the whole graph. |

The [existing repair laws](../../Applications/Incremental/Stateful.lean)
and [replay](../../Applications/Incremental/Pass.lean) lift these distinct
steps to finite histories. The underlying work does not disappear at
this interface. [The compiler client](style-repair.md) already composes
supplied stages including scans. [ADR 0007](../adr/0007-incremental-and-enclosure.md)
already gives exact finite multiplication. [Mapped aggregates](compiled-mapped-aggregate.md)
keep a contribution per key and a total for assignments of new raw values.
That assignment interface supplies the new input. A signed increment may
need both old counts even when their contribution is known.

## Which information is forced?

For a finite product with unrestricted independent overwrites there is an
exact [coordinate test](../../Applications/Incremental/Coordinates.lean).
At each position, keep the function taking a context of all other values
to the observation with this position left intact. Two stores are
indistinguishable after every finite overwrite sequence **iff** these
functions agree position by position.

For necessity, write the same context everywhere else. For sufficiency,
replace the coordinates of one store by the other's one at a time.
Every replacement preserves the current observation by the hypothesis
for that position. Common writes preserve agreement of all coordinate
functions. [Future.Stable.least](../../Applications/Incremental/Future.lean)
then gives agreement after every continuation. `necessary` applies even
to a history-dependent realization with several valid internal states.
This characterizes information without constructing a small code or an
efficient decision procedure.

For n ≥ 1 positions a distinguishing continuation, when one exists,
can always be chosen with at most n−1 writes. Use a list covering all
positions without repetitions. The context construction leaves one
position intact and overwrites every other position once.
This is sharp in the worst case. For Boolean AND, compare all zeros with
a single one amidst zeros. Any other position left untouched forces
both answers to be false. Setting all the other bits to one distinguishes
the pair, even when that means doing nothing for a single bit. The
[checked example](../../Examples/Coordinates.lean) concerns
witness length. Finding a context can still involve a large search.
For an empty set of positions there is only one input.

This extremal observer is itself a two-state word machine. It starts
in the accepting state and falls into a rejecting sink on the first zero.
In fact **every** pair of distinct words of the same length can be
distinguished. At a differing position keep the letter and overwrite
all the other positions with ones. Acceptance reveals the retained bit.
So a Boolean observation, even on a fixed two-state machine, can require
distinguishing all 2ⁿ inputs if the original word is unavailable. The
`ones_distinguishes` proof makes no assumption about the update algorithm.

[Three checks](../../Examples/Coordinates.lean) delimit the result.

* Word contexts have a fixed position and length. Identity and reset
  agree in the first position of the two-letter example and can be
  distinguished in the second. A machine that always accepts can still
  have different transition tables. The whole table is a compositional
  summary, generally richer than required by Boolean observation.
* Each directed edge is a bit. Setting a bit is exactly the graph edit,
  including redundant writes. To expose u→v when v differs from u and
  the source, clear the other incoming edges to v and ensure the source
  reaches u. Only loops and edges into the source can be ignored forever.
  The checked `retained_edges` result therefore applies to any implementation
  whose state supports these edits and exact set observations without
  consulting an external graph.
* Under whole-row replacement on one key with product observation,
  (1,2) and (2,1) agree forever. Under independent increments, one left
  insertion gives 4 and 3. The legal insertion probes in the matching
  trial reveal every opposite count. The coordinate theorem's overwrite
  hypothesis is essential.

There is a second, executable transfer. The ordered tree with addition
stores a sum of products. [`update_pairs`](../../Examples/OrderedRecognition.lean)
proves agreement with pair enumeration for a legal one-key change once
the new row is supplied. The client still locates that row and computes
both new counts. Conversely, the sum shortcut of removing the old
contribution and adding the new one fails for general word actions.
The reset example has equal whole actions and the same replaced letter
but different resulting acceptance.

## When does retention pay?

These are cumulative logical events within each experiment, including
initialization and observation. Each linked trial defines its own tariffs,
replay commands, storage model and losses. No trial measures allocator
peaks or machine time. Estimates charge the execution paths reported by
the drivers. The tree path, suffix correctness and frontier expansion
theorems are separate from those weights.

The table splits each replay into setup including the initial observation,
all subsequent edits including their observations, and the full horizon.
Within each group the inputs and outputs are identical. Each trial links
the other workload rows and the formulas for reproducing the split.

| Trial and replay | Implementation | Setup | Edits | Total |
|---|---|---:|---:|---:|
| [Pairs](matching-pairs.md), sparse | Scan | 324 | 7,040 | 7,364 |
| Pairs, sparse | Specialized product | 837 | 1,184 | 2,021 |
| Pairs, sparse | Dual traversal | 1,029 | 1,280 | 2,309 |
| Pairs, sparse | Subtree refresh | 1,285 | 1,376 | 2,661 |
| [Words](ordered-recognition.md), early | Run from the start | 1,026 | 16,480 | 17,506 |
| Words, early | Suffix replay | 1,796 | 49,280 | 51,076 |
| Words, early | Ordered tree | 5,113 | 3,872 | 8,985 |
| [Paths](least-reachability.md), chain | Scan from bottom | 541 | 6,994 | 7,535 |
| Paths, chain | Warm scan | 541 | 6,801 | 7,342 |
| Paths, chain | Fresh stack | 223 | 290 | 513 |
| Paths, chain | Retained stack | 223 | 253 | 476 |

* **Pairs.** Starting empty at 64 keys, alternate a simultaneous insertion
  and deletion at one key for 32 batches. Common work is 324 at setup and
  28 per batch. Direct, dual and refresh first beat scanning after 3, 4
  and 6 batches respectively. Scanning wins for dense changes and full
  cancellation.
  Direct, algebra and refresh all keep two counts per key,
  reusable scratch and a total. The downstream keeps its own total.
  Refresh adds a trace per key. Two passes over the raw records discover
  exact support. Cancellations avoid scalar work but still cost both
  passes. At peak there can be a grouped list and a recursive drain stack.
  Initial source lowering is outside the data-dependent tariff.
* **Words.** Alternate advance and keep 32 times at the head of a
  256-letter word of keeps on two states. The tree first wins at edit 11.
  Reset at the second position instead gives suffix replay 2,276 events.
  With 32 states and no convergence a scan wins over this horizon.
  The supplied vector position or a tree descent locates the
  change. The suffix route retains n+1 states in addition to the word.
  The tree stores q entries per nonempty segment and retains the letters.
  A new path can coexist with old nodes. A root lookup and nullable test
  suffice for observation. Supplying a smaller state enumeration could
  change both storage and the preferred algorithm.
* **Paths.** Start with a 31-vertex chain disconnected from the source.
  Initialization installs 30 edges for 122 events and delivers 32 marks
  for 64 events. Insert the bridge. Retaining marks saves at least
  n + 4r − 1 stack events per insertion for n vertices and r previous
  marks. A deletion ties the corresponding fresh route. A wide row can
  dominate an invisible edit.
  All four retain the edited adjacency and marks. Inserting a
  missing destination scans the old row before propagation. The scan uses
  a second mark vector, the stack at most n pending entries. Enumerating
  and delivering the result costs 2n each time. A handle to immutable marks
  would give cheaper delivery and different sharing and lifetime costs.

To reproduce the setup column in the
[development shell](../../README.md#development-environment), run
`lake build Examples.MatchingWork Examples.RecognitionWork Examples.ReachWork`
and pass the following to `lake env lean --stdin`. Read the last vector
of each line. The edits column subtracts these setup counts from the
corresponding totals in the linked trials.

```lean
import Examples.ReachWork
import Examples.RecognitionWork
import Examples.MatchingWork

open Examples
#eval MatchingWork.line "sparse" [] [] ([] : List (Incremental.Matching.Batch 64))
#eval RecognitionWork.line OrderedRecognition.toggle 0 "early" (List.replicate 256 OrderedRecognition.Letter.keep) []
#eval ReachWork.line "chain" (0 : Fin 32) (ReachWork.chain 32).tail []
```

Changing representation changes repair even before considering physical
copies. In [sparse word evaluation](sparse-words.md), a fixed schedule and
a dynamic reverse directory both reach one of 513 gates on one chain edit.
On the 114-gate grouping both reach every gate. Directory maintenance and
the support distribution matter. In [retained first hit](retained-first-hit.md),
both routes take fourteen continuing steps. Retention cuts store reads
from fourteen to four but costs 205 including setup versus 182 fresh. Fewer revisited nodes alone is a poor decision rule.

## Outside comparisons on the same client

[Liu and Teitelbaum](https://www3.cs.stonybrook.edu/~liu/papers/Inc-SCP95.pdf#page=19)
show how to retain a sum alongside a product for two list lengths.
For one key suppose both sides change by the same signed amount d.
Apply the [paired formula](../../Examples/MatchingPairs.lean) to product
P and sum S, obtaining (P + dS + d², S + 2d). Our
[signed extension](../../Examples/Coordinates.lean) accepts exactly
when **both** proposed components are nonnegative. A negative product
exposes opposite signs. With a nonnegative product the sum rules out
two nonpositive counts unless both vanish. From (1,2), the change
−1 succeeds. Changes −2 and −3 propose (P,S) of (0,−1) and (2,−3)
respectively. Both fail only the sum check. From (1,3), a change
of −2 proposes (−1,0) and fails only the product check. Rejection
leaves the stored pair intact.

This is the exact information required by future product observations
for this edit interface. The present answer gives P. One paired
insertion always succeeds from legal counts and gives P + S + 1,
revealing S. Conversely, the update and legality equations suffice
to answer any continuation, including reporting rejection. With
independent edits the swap control invalidates the argument. Thus this
alternative can omit the side ordering only under the extra promise.
It still stores two integers and a product can be wider than either
count. A cost advantage is a hypothesis to test under paired workloads.
The general transformation has not been run on the three programs.

Two other hypotheses deserve a trial before attributing the grouping plan
to a particular compiler.

* [Self-adjusting computation](https://software.imdea.org/~rleywild/publications/popl09/popl09.pdf#page=13)
  can exploit alignment with an earlier execution. The implementation's
  allocation and memo matching policies matter to a distance bound. Give
  a matching-pair reduction stable keyed cells and measure which reads
  resynchronize after the swap. Compare a balanced reduction with a
  left-to-right accumulator. A small trace with cheap matching that avoids
  hand-coded grouping or support discovery would favor that approach.
* [Cozy](https://homes.cs.washington.edu/~mernst/pubs/generalized-synthesis-icse2018.pdf#page=7)
  searches for a maintained representation and uses bounded verification.
  Supply bag semantics, a grammar of operations and the admissible batch
  interface if expressible. Test whether it finds indexed counts from
  enumeration without receiving the grouped program. A successful search
  with lower setup plus repair work and a separately checked unbounded
  invariant would change the case for choosing the representation by hand.

## Recommendation for the compiler

Keep the existing stateful laws and expose local constructors with their
actual premises. The ordered fold is shared by two executable clients.
The coordinate result applies to two edit interfaces but is an information
test. It gives no storage bound. Use a finite-change identity where the
change action supplies one, ordered composition when a segment can summarize
every required input, and an ascending seed when the solution order permits.
Require separate evidence for support discovery, propagation and setup
recovery. There is no current reason to force all three schedules through
one representation.

[Prepared queries](prepared-query-contracts.md) require preparation without
future input. Delaying requests could let a producer collapse several
edits or defer a scan. Under [#31](https://github.com/VladimirMarko/conaled/issues/31)
one would have to preserve the command-dependent response trace, including
pending work and delivery, before collapsing those events. Under
[#711](https://github.com/VladimirMarko/conaled/issues/711) reuse instead
needs a certificate relating error through the surrounding computation,
with fresh fallback when certification fails. Approximate agreement at a
single boundary need not remain within tolerance under later changes.

A next test is [#1143](https://github.com/VladimirMarko/conaled/issues/1143).
Can a policy choose a scan or a local calculation from current support and
beat both fixed choices on alternating workloads after charging the cost of
leaving a valid cache for the next edit? If either branch leaves a different
representation, today's cheaper branch may be tomorrow's expensive one.
