# A branch you can inspect

For [#960](https://github.com/VladimirMarko/conaled/issues/960) keep the
[straight-line machine](../../../Applications/Stack/Machine.lean) as it is.
Use [Flow](../../../Applications/Stack/Flow.lean) when a consumer needs to
inspect decisions or change the representation of a guard. For a caller
that just needs a packet, the [host version](branches.md) is simpler.

## Change a branch

Open [sample and its checks](../../../Examples/PacketControlTests.lean).
The input is x. Both arms have access to x and the shared x + 1.
The high arm binds twice the shared value. Its inner test of x + 1
always succeeds. The low arm binds twice x. Change the second parameter
of sample to mark the low result as requested. At zero this changes the
request while keeping the same fields. At three it changes nothing.
Changing the first parameter alters the unreachable mark. The theorem
`idle` proves that the static list changes and the whole execution
stays identical on **every** input and stack tail.

| Plan and input | Packet | Route | Executed request | Stored instructions | Executed instructions |
|---|---|---|---|---:|---:|
| Original at 0 | (1, 2) | low | no | 96 | 40 |
| Original at 3 | (9, 10) | high, high | yes | 96 | 48 |
| Pruned at 3 | (9, 10) | high | yes | 66 | 39 |

The first two rows use both parameters false. The listing records block
lengths, tests, marks, alternatives and joins in order. Only the chosen
arm executes. The counted instructions are those inside blocks, plus
one per test and executed mark. Alternative and join delimiters are
metadata. Stored size counts both arms. It bounds the count for any run.
These numbers measure neither time nor bytes.

## Where control lives

[Dispatch](../../../Examples/PacketDispatch.lean) emits a tree of
straight-line programs, marks, sequences and typed branches. The
[retain block](../../../Applications/Stack/Retain.lean) saves the
environment, computes an expression using the categorical compiler
and pairs its result with the environment. For a binding that pair
is the extended environment. For a branch the machine tests the second
field, consumes it and passes the first field and unchanged stack to
the selected arm. Both exits must have identical register and stack
types. No instruction embeds a host dispatcher.

`dispatch_correct` recovers the existing machine result with its tail,
the exact route, one executed mark and the instruction count.
`source_result` compares with the erased source run and its independent
reviewer. `marks_dispatch` recovers all stored positions. After pruning,
`dispatch_prune` preserves the packet, tail and executed marks. Keep the
original plan for source provenance. The shortened route cannot stand
in for it.

The [cost comparison](../../../Examples/PacketControlCost.lean) starts
with the original selected blocks (26 and 29 instructions at 0 and 3).
Add four per executed binding for environment handling, five per decision
for handling and testing, and one for the final mark. The old host does
work outside those blocks, so this does not rank runtime performance.
[Uniformity](../../../Applications/Stack/Uniform.lean) follows through
categorical composition and pairing and lets the count ignore a temporary
extra stack slot. At a join, `share_join` lets an author store a common
continuation once with identical results, route, marks and cost.
`duplicated_size` gives the exact saving, one copy of that continuation.

## What a representation must preserve

For **all** flows, related inputs must produce related outputs and
identical logs exactly when primitive interpretations respect the relation
and related guard values give the same decision. The
[proof](../../../Applications/Stack/FlowRelation.lean) composes both
laws locally. Single instructions recover the primitive law. A branch
with idle arms still records its decision, recovering the guard law.
This necessity uses the route observation and the universal program
quantifier. A particular program can have unreachable tests.

A guard exists exactly when the source decision is constant among all
values related to the same representation. This is an existence argument.
An implementation supplies a test. [Two one-bit examples](../../../Examples/PacketControlBits.lean)
both implement successor and doubling. A nonzero bit supports the identity
test and preserves the full log. The result bits indicate which fields
are nonzero. They cannot reconstruct the numbers. With parity, 0 and 2
share a bit but require opposite tests. They even give different requests
in this sample.

Keep the structured target as a separate experiment. It exposes the exact
additional contract while reusing the existing compiler inside blocks.
This comparison leaves jumps, loops and general control-flow optimization
open.
