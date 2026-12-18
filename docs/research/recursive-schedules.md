# Which recursive work can we avoid?

The [partial loop](recursive-execution.md) gives a finite decision tree one
recursive continuation per tick. These clients change where the pending work
lives. All comparisons use pure operations. Counts are logical charges.
They exclude Lean reduction, word sizes, host allocation and collection.

## Branching and repeated work (#1459)

[BranchExecution](../../Examples/BranchExecution.lean) specifies a binary
tree by a fold with any ordered natural-number algebra. At a fork both
answers matter for the example op(x,y) = 10x+y. Swapping the leaves of
the small tree changes 12 to 21. Repeating that tree at both children of
a new root gives 132.

The compiler appends a pending join to the continuation, compiles the right
child in front of that and then the left child in front of both. For every
instruction suffix k and operand tail vs the checked square is

~~~text
tree t ─────────────── fold ──────────────────────► value
  │ emit before k, start with vs                      │ push onto vs
  ▼                                                   ▼
instruction and operand lists ── nodes(t) ticks ──► k and new operands
~~~

The left induction hypothesis holds with the entire right computation
pending. The right one holds with the left result live. Thus every emitted
join has two arguments. Malformed hand-written programs have no guarantee.
One final tick delivers the stack. This is a first-order schedule for a
known tree. Generating code traverses the tree and creates one instruction
per node. For a run-time tree, `dynamic` compiles a fixed body independent of
the input. A fork expands to two pending trees followed by a join marker.
The `pending` theorem preserves arbitrary work lists and operand tails.
After two ticks on the repeated pair, two leaves, a join, the second pair
and the final join are pending. The program can suspend in that state.
Both schedules share the same ordered reduction. The dynamic one pays
an additional control tick for every fork.

Memoization looks up the exact subtree and passes the left cache to the
right child. Validity requires every key to have the fold value under the
current algebra. A cache containing 21 for the original ordered pair fails.
`memo_correct` preserves validity, and `memo_stack` compares the delivered
answer even with a valid preloaded cache.

| Repeated pair | Work | Storage |
|---|---|---|
| Direct | 7 node calls | Recursion depth 3 |
| Postfix | 7 instructions created, 7 executed and 1 return | 7 instructions, peak 3 operand slots |
| Dynamic | 7 node inspections, 3 joins and 1 return | 5 pending items after two ticks, plus live input and operand stack |
| Memoized from empty | 5 calls and 2 key comparisons | 4 retained key and value entries |

`peak_emit` counts stack height through the actual instruction order with
an arbitrary starting height and suffix. For memoization one probe compares
whole keys. Structural equality can inspect a large tree. Key entries can
also retain input subtrees, and recursive execution needs temporary space.
Equal unit charges for calls and probes already remove the apparent saving
in this example. Keep #174's representation choice separate from the fold law.

## Simultaneous execution (#1460)

[JointExecution](../../Examples/JointExecution.lean) tests both forms of
[decomposition](simultaneous.md) with executable bodies.

For the least system X = F(Y), Y = X, F is the continuous interpretation
of any partial loop. Both tables start at bottom. The joint worker redirects
every recursive jump into the relay. The relay transfers control back.
`redirect_correct` derives the decision map by induction on the typed body.
`schedule` matches n eliminated ticks to 2n joint ticks at the worker
boundary, including the remaining registers. Completed answers absorb
surplus ticks. Doubling any successful joint budget therefore gives an
even witness for the reverse implication. `joint_delivery` identifies both
entry points with the selected pair by the earlier Bekić theorem.
`partition_delivery` also allows two call tables on the eliminated side.

With the enabled countdown from 2 the eliminated worker returns at tick 3.
The joint program then has counter zero and a pending relay. It returns at
tick 5. Both perform the same two saves and one reversal. The joint state
adds a phase bit and spends two extra control ticks. With an identity worker,
any equal pair is fixed, including two successes. The [extra witness](../../Examples/Simultaneous.lean)
disagrees with bottom. The simulation compares selected answers.

For the guarded system, both registers start at a. At each tick x advances
to the old y and y to p of the old x. These are delayed dependencies.
Substituting the second equation gives x at i+2 equal to p of x at i,
with the first two x values both a. For a requested index 2n+b with
b either zero or one, the joint program applies p exactly 2n+b times
and keeps two payloads. The eliminated one keeps one iterated payload,
applies p n times and uses b extra applications for reconstruction. Each
loop also has a countdown and a final return. Index 5 at seed 0 with
successor gives (2,3) in both. These are single-index queries. Repeating
queries from the seed can redo work that a continuing clock shares.
No rescheduling of external effects follows from the equality.

## Replacement and deletion (#1461)

[BranchRepair](../../Examples/BranchRepair.lean) derives a retained
interpretation from the same ordered algebra. Initialization records each
subtree answer. An edit supplies a path and a replacement. False goes left.
Replacing by a leaf deletes descendants. Continuing past a leaf leaves the
input unchanged. At an ancestor, combine the repaired side with the retained
sibling in its original operand position. This uses neither monotonicity of
the edit nor an inverse for the algebra.

As in [least reachability](least-reachability.md), deletion can invalidate
an earlier answer. As in [edited scans](edited-first-hit.md), a retained
dependency must still describe the current input. Here the path and tree
shape identify every affected ancestor. The [general path construction](../../Applications/Containers/Path.lean)
also reuses siblings under a correctness law. This specialization directly
handles invalid addresses, tracks creation counts and exports
[Stateful.Laws](../../Applications/Incremental/Stateful.lean) with replacement
output changes.

`repaired` restores the entire initialized representation by induction
on the address. `history` preserves it over arbitrary edits, so it applies
at every prefix. `fresh` connects its root both to both fresh schedules
and to the least solution for the postfix program. Keeping the old root after the
first edit would give 132 instead of 332.

| State after action | Answer | Cumulative creations | Rebuild creations | Retained nodes |
|---|---:|---:|---:|---:|
| Initialize repeated pair | 132 | 7 | 7 | 7 |
| Replace leftmost leaf by 3 | 332 | 10 | 14 | 7 |
| Delete right children by installing 0 | 320 | 12 | 19 | 5 |
| Attempt to edit below that leaf | 320 | 13 | 24 | 5 |
| Reinsert the pair | 332 | 17 | 31 | 7 |

Charge one per new saved node, including initialization. Rebuilding charges
one per node of each resulting tree. The invalid edit still rebuilds the
ancestor above the tip. `history` proves the cumulative inequality. Retained
nodes count the current version only. Traversal, input edits, boundary
messages, retaining old versions and reclamation are outside this tariff.

## Adoption

Retain the suffix and tail contract for ordered branching, the relay
simulation for a pure two-stage system and the change interpretation for
fixed tree algebras. Each depends on a concrete scheduling choice. There
is no automatic memoization policy, compiler for arbitrary recursive graphs
or general derivation of repair from a Lean definition. For #1462 freeze
the body and observation vocabulary before asking independent authors to
change the algebra, branch order or clock and record the adapter work.
