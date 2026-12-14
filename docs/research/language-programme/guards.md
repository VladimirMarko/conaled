# Which branch observations survive substitution?

Take the [packet machine](feeds.md) with two available bits a and b.
Ask for a. If false, return zero. If true, ask for b and keep the
successor of the packet index exactly when b is true. This computes
conjunction. Now substitute a for b. The second question has a known
answer whenever it is reached. May the compiler erase it?

* The packet client gets the same two fields and the same stack tail.
* On input (true, false) the decision client sees [true, true] change
  to [true].
* A client recording which variable supplied each decision can detect
  even more changes. Swap a single read of a for a read of b on inputs
  where a and b agree. Both the packet and the decisions agree everywhere
  in that domain. The names differ on every run. Away from that domain
  even the results can differ.

Run `lake build Examples.GuardCases` in the project shell for the
[examples](../../../Examples/GuardCases.lean) and the proofs below.

## Executing the same request

The [tree](../../../Examples/GuardChoice.lean) names a variable at
each test. False as a **name** denotes the original slot and true the
fresh slot. A name identifies the supplying variable after substitution.
Repeated reads have the same name. Neither the source location nor
the expression that computed a bit is recorded.

[Native typing](../../../Examples/GuardNative.lean) checks both
guards in the existing scope. Renaming slots, including identifying
them, is a typed substitution of the original native expression.
`read_rename` pulls back the input and renames the actual guard log.
The [typed machine](../../../Examples/GuardMachine.lean) emits a
note for the variable, retains the environment, loads the bit and
executes the selected branch. The route records decisions in order.
The marks record variable names in the same order. The leaf uses
the existing packet machine. The resulting payload agrees with the
native packet interpretation for every index and input, preserving
any stack tail. This compares emitted code with the native semantics.
It does not recover a two-guard tree from arbitrary target syntax.

[Pruning](../../../Examples/GuardPrune.lean) filters the admitted
inputs at each branch. An empty arm can be discarded. Identical
remaining arms collapse to one. The result theorem holds on the
given domain. In particular the original conjunction needs both
guards on unrestricted inputs, but can be reduced to the first on
the diagonal. This reduction also works after identifying the guards
on unrestricted inputs. Keeping only the first guard before either
restriction fails on (true, false).

## What must an observation distinguish?

Fix the program, index and stack tail. Vary the bits over a supplied
domain. The index field is fixed and positive, so testing the payload
for nonzero recovers the Boolean output. For any view of the result
and logs the [criterion](../../../Examples/GuardCriterion.lean) is
exact. Every admitted pair that disagrees on the view must also
disagree on the supplied observation. This is factorization through
the observation on that domain. `Choice.exact_test` relates the
decision to the executed view.

For a fixed program, the route alone identifies each guard visited
and the final leaf. Consequently `route_conflict` proves that the
route and the entire record impose exactly the same distinctions.
This is compatible with the swap example, which changes programs.
Even equal arms require a decision for the trace client. Counting
the guards that occur in the syntax gives the wrong answer for a
constant output or a correlated domain.

## Direct checks and reuse

The [work comparison](../../../Examples/GuardCosts.lean) counts
pair visits and calls to the requested view of the program. The
simple scan tries 16 ordered pairs. The six-pair scan skips self
comparisons and symmetry. Both stop at the first conflict and only
compare outputs when the pair is admitted and the observations agree.

For reuse, the [product representation](../../../Applications/Memoization/Representation.lean)
tabulates the four outputs once. Compare the six
unordered pairs once. Store only pairs with distinct outputs. This
list works with any new restriction or observation. Each consultation
visits at most six pairs, with zero further calls to the program.
These counts model evaluations, excluding allocation, equality costs
inside views and the cost of computing a supplied observation.

| View and observation | Domain | Sufficient | Full visits / calls | Six visits / calls | Reuse visits |
|---|---|---|---:|---:|---:|
| Conjunction result from a | All | No | 12 / 12 | 6 / 4 | 3 |
| Conjunction result from a | Diagonal | Yes | 16 / 4 | 6 / 0 | 3 |
| Repeated result from a | All | Yes | 16 / 16 | 6 / 4 | 4 |
| Equal-arm result from nothing | All | Yes | 16 / 32 | 6 / 12 | 0 |
| Equal-arm route from nothing | All | No | 2 / 4 | 1 / 2 | 1 |

The six-pair check can cost less for one query. Use the list when
repeated calls to the program dominate. Scaling beyond two slots
would need another comparison before recommending tabulation.

For the repeated example, pruning cuts the typed flow from 135 to
87 stored steps. On index 3 and bits (true, false), it executes 47
steps instead of 55 with an empty tail. Both counts include notes.
These machine costs are separate from constructing the optimizer's
domain and checking the criterion.
