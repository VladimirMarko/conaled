# What can a sequence implementation hide?

The [filtered zip](held.md) has three implementations. An author can
write a pipeline, use a machine with two counter pairs, or just keep
the two sums and a pending slot. For every pair of natural filter
periods all three have the same sequence meaning. For positive periods
p and q the result at index i is (p·i, q·i). With periods 1 and 0 we
get (0,0), then silence forever. The right clock keeps advancing and
each positive value fails the test because Lean defines n % 0 as n.

Run `bash experiments/expressions/fusion/replay.sh` in the project shell.
It rebuilds the [installed comparison](../../../../experiments/expressions/fusion/InstalledPairs.lean)
from the same authored counter and includes the interruption checks.

## Choose what a consumer can see

A finite observation is a list of labels with an unknown or completed
end. A sequence is a nonempty downward closed directed set of finite
observations. No transition count occurs in this description. The
empty completed sequence admits the completed empty list. An endless
unsuccessful search admits only the unknown empty list. At zero fuel
both machines have supplied only the latter observation so far.

[Binary zip](../../../../SquareKit/PartialSpine/DemandZip.lean) pairs
the lists to the shorter length and uses that side's end. At equal
length look left. For an unknown left and completed right this gives
unknown. Reversing the arguments gives completion. This decision is
visible even if the label types are empty. Close the results downwards
over all pairs of finite observations. The operation is Scott continuous
in each argument. When the left input is a total stream, one extra
left label past the observed right prefix suffices to expose a right
end. This recovers the existing `zipStream` exactly.
`pair_again` uses the positive-period result as the left input to
another zip, leaving the new right input unrestricted.

## Write a program or a step

In [SequencePrograms](../../../../Examples/SequencePrograms.lean),
`selects` combines two filtered ports. The second example substitutes
a successor on the right before filtering and reports the difference
of each pair. Starting with two copies of the naturals, we pair
(0,3) and (2,6), giving 3 and 4. Both examples get their meanings by
applying a [general theorem](../../../../Applications/Progress/SequencePipeline.lean).
Each input supplies a state type, a seed and a step. Repeated occurrences
start independently. The typed signature supplies the input sorts,
including both sides of a heterogeneous zip. Primitive squares use
the old ideal operations for map and filter and the binary operation
above. Folding composes the squares. Substitution uses the same fold law.

In ordinary Lean a [step](../../../../Applications/Progress/Sequence.lean)
can finish, continue silently or supply a label and a successor.
A fuel bound gives one finite observation. Taking their downward closure
gives the meaning. A map or filter passes completion through unchanged.
Filtering may turn a yield into silence. For zip the budget n on the
combined machine is covered by n on **each** input. Conversely, budgets
m and n on the separate inputs are covered by m+n on the combined
machine. The induction includes a pending left value, prepended free
of charge to the remaining left observation. Only the empty slot
demands a new left step.

The ordinary small scheduler needs a direct state simulation, including
the pending value. The pipeline author avoids that proof by sticking to
the library operators. Both use Lean functions for maps and tests. The
project supplies the counter via Twin.forms. The open syntax, connection
to the installed update and the simulation proofs still live in Lean.
Keep the typed operators in the library. Use a direct step for a new
schedule and state exactly which observations its proof preserves.

## Where cancellation stops

* `cancel` applies any function of the resulting ideal after replacing
  inputs by representations with equal meanings. This includes questions
  about observed completion and availability of arbitrarily long prefixes.
  It gives no decision procedure for such questions.
* `shifted_same` adds one initial silent step to each input. The whole
  result agrees. At ten pulls the ordinary machine gives [3,4] and
  the delayed one gives [3]. At eleven the latter gives [3,4].
* Rewinding the pending cursor of the installed example preserves its
  entire future ideal by `same_future`. It takes two pulls to get the
  next answer instead of one. Keep the stronger residual and clock
  contracts for interruption. Even matching clocked steps leaves the
  cost of executing each step to the compiler study.

[Totality](../../../../Applications/Progress/SequenceTotal.lean) also
needs evidence. Embedding a producer without completion preserves the
older observations. Given a next yield in finite time and closure
of an invariant, we can choose a coalgebra on that invariant and
identify its unique stream unfolding. The choice proof supplies no
executable search bound. For positive periods the installed proof uses
a concrete coalgebra on indices and two initial pulls followed by
p+q per pair. `boundary_stream` uses the same progress proof to
recover an unfolding on the set of reachable pair boundaries without
retaining the index. `same_budget` also compares finite observations
for every projected cursor.

In the [transport study](transport.md) the forward comparison commutes
with unfolding without any invertibility premise. The mapped stream
coalgebra is final exactly when the countable coordinate comparison
is an isomorphism. Even invertibility of every finite comparison can
leave this condition unsatisfied. A change of setting
for partial sequences would also need a comparison for the observation
order and the directed limits used here.

The [finite comparison](https://github.com/VladimirMarko/conaled/issues/774)
still owns its allocation and peak storage questions. Counting pending
slots and silent steps alone gives neither measure.
