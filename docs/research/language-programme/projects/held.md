# Pause a filtered zip between outputs

Run `bash experiments/expressions/held/replay.sh` in the project shell.
[Two independent copies](../../../../experiments/expressions/held/Gaps.lean)
of the installed [Twin](codata.md) update start at (0,0). Each reports
the **sum** of its state before advancing. Pull the left until an even
value arrives. Save it while pulling the right until a multiple of three
arrives. Emit the pair and return to the left.

| Pull | Input | Action | Next left and right indices | Held |
| ---: | --- | --- | --- | --- |
| 1 | Left 0 | Save | 1, 0 | 0 |
| 2 | Right 0 | Emit (0,0) | 1, 1 | Empty |
| 3 | Left 1 | Skip | 2, 1 | Empty |
| 4 | Left 2 | Save | 3, 1 | 2 |
| 5 | Right 1 | Skip | 3, 2 | 2 |
| 6 | Right 2 | Skip | 3, 3 | 2 |
| 7 | Right 3 | Emit (2,3) | 3, 4 | Empty |

## Which observation?

[Pulls](../../../../experiments/expressions/held/Pulls.lean) composes two
`Progress.Producer` values. Each step advances just the selected producer.
`run` spends the entire input budget. `history` identifies the full list
and final cursor through any list of interruptions, including zeroes.
It uses a list append to join answers. It assumes a fixed program.

A [delivery](../../../../Applications/Progress/Streams.lean) stops exactly
on the last requested output, or immediately for the empty request.
`complete` proves agreement at this budget. The converse fails after
six pulls by uniqueness of the delivery time for [(0,0)]. Even the
**residual** differs from the one after two pulls.

For arbitrary positive periods p and q, the counter sum equals the
source index by `user_square` and the formula for the two halves.
The first match costs one pull per side. From the match at p·i each of
the next p−1 inputs fails before the next match at p·(i+1).
`pair_next` adds the costs. Thus `delivers` proves the first n+1 pairs
are (p·i,q·i) for i from 0 through n in order at exactly 2+(p+q)n
pulls. The next input positions are p·n+1 and q·n+1 with no held
value. `exact_history` proves the same result and cursor for every list
of budgets with this sum. Changing q to four now requires another pull after the seventh.

## What can absence mean?

[Controls](../../../../experiments/expressions/held/Controls.lean)
uses [search](../../../../Applications/Progress/Evaluation.lean)
to ask for just the next answer. Dropping the held value leads to
(4,3) in three pulls. Rewinding the left instead recovers the correct
pair and both cursors, but costs two pulls instead of one. Search
with one unit of fuel distinguishes those last two executions.

For a right side that rejects everything, no finite fuel succeeds from
the paused state. Search completeness rules out termination. A separate
machine models an explicit right limit by checking it **before** the
next attempted read. At limit three, zero fuel gives no answer and one
step reports end. At limit four one step emits (2,3). An end test costs
a machine step without reading an input. The unbounded producer uses
one input pull per step and never reports end.

## How much state is necessary for this implementation?

[Schedule](../../../../experiments/expressions/held/Schedule.lean)
replaces each pair cursor by its sum. Every update increments that
sum even off the initial trajectory. The direct scheduler uses that
number both to test the filter and as the accepted value. `replay`
proves the same outputs, cursor sums and exact held slot under every
budget history. This projection discards information about the two raw
components. A client asking for them on arbitrary states needs more.

Count one setup per session, two initial cursors and one empty slot.
The composed version retains four naturals and the direct version two,
plus one option tag and at most one held natural in either. This counts
coefficient slots, excluding parameters, reports, stack and integer bit
sizes. In particular a fixed number of slots does not bound bytes.
For a budget k both programs perform k logical pulls and k remainder
tests. `spent_exact` and `budget` show that the sum of the two input
positions increases by k. The change on each side counts its pulls.
Each logical pull in the composition uses a pair update and a sum,
while the direct loop increments a scalar. Each output builds a list
cell. Resumption also copies the accumulated list spine once per append
under the usual source list tariff. Many small requests can therefore
be expensive even when they save the same cursor.

[Report](../../../../experiments/expressions/held/Report.lean) runs both
programs for every budget from 0 through 129 for periods (2,3) and (2,4).
The [independent calculation](../../../../experiments/expressions/held/oracle.py)
uses division by the gap sum, then assigns remaining pulls to the left up
to its next match and the rest to the right. It checks both ordered lists,
all four counter components, both scalar positions and the held slots.
Zero encodes an empty slot and a successor encodes a value.

This is a source comparison. For example, the library filter can mention
the same step twice. Actual calls, temporary constructors and machine
allocations require separate inspection of generated code. The direct
schedule was written by hand. The [fusion study](../../stream-fusion.md)
also asks whether an author or compiler can derive it.
