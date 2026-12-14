# Which packet selection ran?

An author writes a request in one branch and an automatic selection
in another. Both can emit exactly the same packet code. A reviewer
looking for unused requests and an operator inspecting one run need
different evidence.

## Try the two observations

```bash
lake build Examples.PacketBranchControls
lake env lean -EhasSorry --stdin <<'LEAN'
import Examples.PacketBranchControls
open SquareKit.FinalPacket SquareKit.FinalPacket.Origin
open SquareKit.FinalPacket.Origin.Plan
#eval (pair true false).positions
#eval (pair true false).ran ((),0)
#eval (pair true false).ran ((),1)
#eval (stage (two Late.free Late.inner true false)).monitor.read ((),3)
#check reconstruct
#check oneBit_iff
#check execute_selected
LEAN
```

The first line gives `[true, false]`, then the answers are false,
true and true. A true leaf mark means a request. A true route step
means the nonzero alternative. Those two bits can vary independently.

[Plan](../../../Examples/PacketPlan.lean) adds three constructors around
the [existing source](origin.md). Wrap an old program in `leaf`, put
a shared index in scope with `bind`, or select the first of two plans
when an index is nonzero with `branch`. The two sides have the same
input context. Their returned packets may have different indices.
The existing packet algebra, quotation, local certificates and compiler
are unchanged. An old program remains usable with no branch handler.

## Decide what to retain

| Question | Sufficient data | Limit |
|---|---|---|
| Where did the author request a selection? | Original shape and marks in left-to-right leaf order | An erased tree misses the marks. Even all runs miss a dead leaf. |
| Which full plan was written? | Exact emitted tree with its tests and binders, plus the ordered marks | Moving a binder into a leaf can change that tree without changing any selected program. |
| What source fragment ran? | Selected exact target and one executed mark | This recovers the selected source including its bindings. It loses the route to that source. |
| Which leaf was taken? | The unpruned tree of tests and bindings and the input, or the actual branch directions within that shape | A mark alone can be shared by both exits. |
| Was this run requested? | The executed bit, or a monitor and the input | A single bit saved before knowing the input may fail. |

[Reconstruction](../../../Examples/PacketPositions.lean) is uniqueness on
the image. Given equality of the emitted trees, the left mark counts
agree. Split both mark lists at that count and use the previous
single-selection theorem at each leaf. The result neither authenticates
a supplied list nor decodes an arbitrary target. For one run,
`picked_iff` instead recovers the exact selected fragment.

[Information bounds](../../../Examples/PacketBounds.lean) fix the test
and vary two marks independently on eligible extra selections. All four
sources can have identical emitted trees. If both branches are reachable,
reading the answers at two suitable inputs distinguishes all four.
No single saved Boolean can do that, even if the decoder also gets the
whole emitted tree and the run input. Conversely a constant guard
needs just the live mark. `oneBit_iff` makes this criterion precise given
a reference environment. It does not bound programs with linked marks,
host selections that cannot be marked, or a different encoding that
also changes the target.

## Spend work only on the observation

[Two optional clients](../../../Examples/PacketMonitor.lean) illustrate
the difference. `onDemand` asks for a request interpretation only under
a proof that the chosen fragment needs it. The environment specializes
the plan first. Interpreting that fragment in a different environment
does not rerun the branch decision. The mark monitor builds a Boolean
test without constructing packets. When both child monitors return the
same constant, it drops the decision. A binding around a constant
monitor drops out too. This uses a sufficient syntactic test. It can
miss semantically constant monitors.

[Execution](../../../Examples/PacketMachine.lean) compiles both branches
ahead of use, with the ordinary categorical stack compiler for the
tests, shared indices and leaf programs. Lean supplies the conditional,
environment extension and control flow between those instruction
sequences. The machine returns the fields of the selected dependent
packet and preserves every stack tail. The existing journal supplies
the specification. The machine does not return a journal or a mark.
Substitution lifts through binders and agrees with pulling back the
environment for the selected source, executed mark and machine result.
The static marks stay in place under substitution alone.

A successor test is always positive. `prune` can remove the other
branch before compilation. Execution and the selected mark agree, but
the static list and path generally change. Replacing a variable by a
successor can enable a new simplification. In the example the original
list is `[true, false]`. Pruning after substitution gives `[true]` and an
empty path. Pruning before substitution keeps both marks. Retain the
original review data when a consumer needs the source locations.

## Capture and branch controls

[The controls](../../../Examples/PacketBranchControls.lean) bind
`a = x+1` and `b = 2*a`. At input zero a test on the free variable
selects the automatic alternative. Testing the outer binding selects
the request. The erased selected source stays identical, so all old
interpretations agree, including exact quotation and the journal.
After two substitutions at input 3 the slots are 7, 8 and 16. The three
selections give fields (8,9), (9,10) and (17,18). Reversing substitution
order changes the free-variable answer to (9,10).

The comparison with [native branches](native-bit.md) reuses their
policy grammar. Every test reads one fixed bit from a nonzero check.
The policy answer equals the executed mark for every such tree,
while the selected code always erases to the same extra selection.
This compares decisions only. The native policy can change a dependent
payload, whereas this control deliberately holds it fixed.

[Explicit control flow](dispatch.md) replaces the host dispatcher in a
separate experiment while retaining these packet and request guarantees.
