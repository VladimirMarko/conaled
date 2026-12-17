# Which guarantees belong to the same program?

For #1368, keep a candidate until its neighbours have said what they need.
One extra pair constructor and its second component can look entirely
dispensable from the final result.

## A checked join

[JointChoices](../../Examples/JointChoices.lean) asks for n+2 in a setting
with that primitive available. A raw consumer keeps the value. A checkpoint
consumer requires the encoded pair (n+2,n+1) and projects its first component.
The intermediate value is part of this contract, even though it is absent
from the final answer. The three producers and two readers give six pairs.
Three agree on the interface. The join stores the producer, reader and an
equality of their interfaces. `linked` proves both the intermediate and
final value for every input. The code is obtained from these same choices.

| Joined candidate | Relative code | Emitted tokens | External calls | Price at 1 | Price at 4 |
| --- | --- | ---: | ---: | ---: | ---: |
| remote | query | 1 | 1 | 2 | 5 |
| direct | successor after successor | 3 | 0 | 3 | 3 |
| saved | left after pairing query and successor | 5 | 1 | 6 | 9 |

The price adds the token count to the call count times a user tariff.
Both quantities are exact in [these execution models](execution-choices.md).
`usage` constructs a completed execution at every n. By uniqueness of plan
expansion and completed run, every admitted execution at that n has that
count. This is independent of any proposed native performance model.

* One token and zero calls each have witnesses. Their conjunction has none
  in this family. `enumeration` checks coverage by cases on the two inputs
  to the join. `table` independently checks all compatible cases against the
  three hand entries. `no_witness` links exhaustion to arbitrary compatible rows.
* At five tokens and one call the first two alternatives are incomparable
  on these resources. The price change switches the chosen implementation.
  Hard constraints are applied before ranking.
* The saved producer alone costs three tokens and one call, worse than
  remote at one token and one call. Only saved fits a pinned checkpoint
  reader. Substituting the raw query there would project 2 to 1 at n=0.
  The two properly joined final answers agree everywhere. Searching just
  the first two rows with the pin gives unknown.

## Replaying a stream choice

[JointPull](../../experiments/expressions/typedpull/JointPull.lean) checks
two generated implementations of the unbounded 2/3 [paired iteration](language-programme/projects/typedpull.md)
and adds the handwritten rich program as an ordinary control. Each starts
from its own actual initialization. One invocation of its tick determines
the branch route, instruction charge and flattened result including saved
state. The input to the check is the version, never three independent receipts.
Lean checks all three equations by reduction. The existing independent
listing replay in [observe.py](../../experiments/expressions/typedpull/observe.py)
also checks the emitted histories.

| Candidate | First route | First tick charge | First result with cursor |
| --- | --- | ---: | --- |
| full generated | 00 | 105 | 1,0,0,0,1,0,0,1,0 |
| reduced generated | 00 | 91 | 1,0,0,1,0,1,0 |
| handwritten rich | 00 | 105 | 1,0,0,0,1,0,0,1,0 |

Require 00 and at most 91 instructions. Only reduced fits. Also request
the exact full result with its cursor and no version fits. It would be
incorrect to combine the reduced charge with the handwritten checkpoint.
At 105 both full versions qualify, with the earlier one winning the tie.
A different route 10 fails even at 105. The constructor checks in
`tight`, `denied` and `other_branch` do not call the search. This concerns
the first tick at these seeds only. The earlier all-history simulation
uses a projection of state and gives no such instruction bound.

## Search, checking and scope

[Search](../../Applications/Optimization/Joint.lean) filters a prefix then
uses the existing [ordered minimum](../../Applications/Optimization/Thinning.lean).
For k examined rows, m feasible, the list algorithm makes k accept tests
and max(0,m−1) price comparisons. Each comparison evaluates two prices
without a memoization guarantee. For example the unconstrained-by-reader
trade in the first table takes three tests and two comparisons, the full
pinned search three tests and zero comparisons. Joining lists of lengths
p and q first creates p×q pairs and checks their interfaces. The search
budget does not limit this setup or the length check after a miss.

One feasible claim can be checked directly by inspecting one row,
its boundary and its hard tests. In the oracle example use `linked`
and `usage` with the table bounds. In the second example check one actual
receipt, including initialization, against the requested tests. A claim
of optimality additionally needs the competing prices or a separate bound.
`replay` uses the search equation and verifies optimality only over the
examined feasible prefix. `excluded` requires full coverage of the supplied
list. Exclusion of all possible programs is outside both examples.

Run `lake build Examples.JointChoices` and
`bash experiments/expressions/typedpull/replay.sh` in the project shell.
The deterministic counters exclude elaboration, initialization in the
tick table, and downstream execution. Checking the concrete stream receipts
can itself execute the first step again during kernel reduction.
