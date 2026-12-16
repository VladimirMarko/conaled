# Minimum state for a tagger beside a parser

An observer records a Boolean mark only for an accepted word. The
tagger reads every letter, including those in rejected prefixes.
It has no access to the recognizer state. For the unary language with
words of lengths two and four, require false at two and true at four.

| Information kept | States | Witness |
|---|---:|---|
| Pairwise distinctions from common accepted continuations | 2 in a largest such set | [pair](../../../experiments/expressions/tagmemory/Clients.lean) and [no_triangle](../../../experiments/expressions/tagmemory/Gaps.lean) |
| Smallest separate tagger | 3 | [cycle and lower_bound](../../../experiments/expressions/tagmemory/Gaps.lean) |
| Smallest factor of the original trajectory, allowing new labels | 4 | [factor_lower and factors](../../../experiments/expressions/tagmemory/Quotient.lean) |
| Original tagger | 5 | Count to four, then saturate |
| Smallest joint recognition and tag machine | 6 | [six and joint_lower](../../../experiments/expressions/tagmemory/JointSize.lean) |

A common suffix distinguishes only prefixes whose lengths differ
by two. No triple works. Nevertheless the states after zero, one and
two letters must all differ. Repeating either adjacent state forces
a constant tail. Identifying zero with two forces two to agree with
four. A cycle of length three with just phase one marked works.
This argument covers every deterministic transition function.

A factor cannot split visits that reached the same old state.
In particular visits four and five must still coincide. If visits
zero and three agree, then two and five agree, contradicting the
required marks. The other collisions among visits zero through three
also fail. Saturating at three and moving the positive label to three
works. This permits relabelling rejected lengths. Ordinary minimization
preserving all old labels needs all five states, as seen by
[accepting every word](../../../experiments/expressions/tagmemory/Clients.lean).
The three-cycle fails immediately at length one on that wider grammar.

The parser still needs its own memory. Six states counting up to five
suffice for the joint decision with mark, including a dead state.
Even recognition alone distinguishes any two lengths i < j ≤ 5 by
appending 4 − i letters. Separate machines keep six recognizer states
and three tag states, with nine transition entries and up to 18 pairs.
The six-state joint machine has six transition entries. This counts
decision and mark only. An actual witness-producing parser has more work.

The [concrete parser](../../../experiments/expressions/tagmemory/Parsed.lean)
has two ways to recognize length two. Reusing the same inner parser on
both sides guarantees equality of the **selected** marked trees at
every depth and of all continuation queries, including after rejection.
This uses [the earlier equivalences](projects/visibility.md) on the whole
accepted language. Equal decisions alone would allow changing the parse.

## Entry conditions

Choosing another initial tagger state on the same grammar differs from
resuming a residual after reading a prefix. For the former the parser
starts afresh. With the original tagger already at two, both accepted
lengths must be marked. No phase of the single-positive cycle works.
[Adding a second positive phase](../../../experiments/expressions/tagmemory/Incoming.lean)
still respects the requested initial behavior and supports every
incoming state. Map zero and one to phase zero, all others to phase
two. This assignment fails to commute with transition, even on the
first letter. Converting an initial state this way does not justify
converting a running one in the middle of a parse.

## Search and verification

[Search](../../../experiments/expressions/tagmemory/Search.lean) ranges
over labelled tables on Fin n, including the start choice. Reindexing
preserves behavior. The original table supplies an upper bound.
At the minimum size the finite set of solutions is nonempty and
every smaller candidate is excluded regardless of its state names.
[Trimming](../../../experiments/expressions/tagmemory/Reachable.lean)
proves every state of an optimum reachable. This argument allows
unreachable input states. For any proposed table the independent
[product check](../../../experiments/expressions/visibility/Monitor.lean)
covers all words by exploring the recognizer and two taggers together.

[Labels](../../../experiments/expressions/tagmemory/Labels.lean) removes
the factor of 2ⁿ for output labellings. For each transition table
and start, mark exactly the states reached by some accepted positive
word. If a correct labelling exists, no accepted negative word can
reach any of those states. Hence this choice works whenever any choice
works. Recheck the result independently. This still leaves n choices
of start and n^(n·alphabet size) transition tables. These finite-set
specifications are expensive even before searching several sizes.

The [Lean counts](../../../experiments/expressions/tagmemory/Counts.lean)
enumerate through size three for the unary example. Twelve labelled
solutions occur on six successful transition tables with start.
For [pulse](../../../experiments/expressions/visibility/Minimum.lean)
the counts stop after exhausting the smaller sizes. The common-suffix
argument proves three states necessary, and the supplied pulse policy
suffices. Reusing its parser still costs two recognition states and
four transitions, in addition to six tagger transitions. The joint
policy in [Remember](../../../experiments/expressions/visibility/Remember.lean)
has four reachable summaries and eight transitions.

The [independent census](../../../experiments/expressions/tagmemory/trial.py)
uses a breadth-first product check for each labelling. Its second search
forces both labels on demand in depth-first order and stops at the first
conflict. It cross-checks feasibility for **every** transition table
and start through the first successful size inclusive. Verification
below checks the first successful forced candidate from scratch.

| Input and method | Candidates | Products visited | Edges followed | Peak distinct products stored |
|---|---:|---:|---:|---:|
| Two lengths, all labels | 682 | 2,764 | 2,094 | 8 |
| Two lengths, forced | 90 | 468 | 384 | 8 |
| Two lengths, verification | 1 | 8 | 8 | 8 |
| Pulse, all labels | 17,626 | 37,291 | 39,654 | 12 |
| Pulse, forced | 2,220 | 18,940 | 33,764 | 13 |
| Pulse, verification | 1 | 6 | 12 | 6 |

Counts exclude candidate construction, hashing and equality costs,
queue references and the table storage described above. Peak counts
include discovered but unprocessed states. A forced search can visit
more states on a particular candidate because a poor fixed label can
fail early. Python is a measurement control. The lower bounds and
winning examples are checked separately in Lean.

## Replay

Follow the [visibility replay](projects/visibility.md#replay-and-work).
Pass the stream, challenge and visibility evidence directories, in
that order, to the command below.

```sh
bash experiments/expressions/tagmemory/replay.sh "$base" "$challenge" "$visibility"
```
