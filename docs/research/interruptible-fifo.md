# Pausing inside a FIFO operation

The [author trial](recursive-fifo.md) changed both queue layout and accounting
at a logical tick. A caller could still wait for a whole reversal. In
[#1473](https://github.com/VladimirMarko/conaled/issues/1473) the caller can
resume between any two cell transfers. Keep the actual residual to resume
on the same schedule. Its projection suffices to continue on the logical
machine, but loses the split and the amount of work already spent rotating.

## Which square commutes?

The [checked client](../../Examples/InterruptibleFIFO.lean) returns the earnings
when no job remains. Otherwise it earns the oldest signed job x and may append
a job y selected by a total policy on x. The middle machine keeps credit c.
Removing x leaves credit unchanged. Appending y adds y to credit.

~~~text
physical state  ───────── n compiled ticks ─────────► answer or residual
    │                                                       │
    │ flatten, then subtract pending sum                     │ same projection
    ▼                                                       ▼
jobs, earnings  ───────── m logical ticks ──────────► answer or jobs, earnings
~~~

For every n there is a matching m ≤ n. The projection acts identically on
answers. A logical step may repeat a state, so the observation need not
determine a unique m. The proof splits into two parts.

1. Credit to earnings is synchronous. Given the existing
   [FIFO simulation](../../Applications/Sequences/AbstractFIFO.lean) and a
   view agreeing with related lists, `accounting` derives the client step
   from head, tail and snoc preservation. For tail xs and an appended y,
   the new earnings are (c + y) − (sum xs + y), exactly the old earnings
   c − (x + sum xs) plus x. The same proof serves lists and valid symmetric
   queues. The author supplies the simulation and view, including validity
   where needed. The accounting identity is proved once for this client.
2. A ready state represents front ++ reverse rear. A rotating state
   represents reverse todo ++ acc. Moving the head of todo onto acc
   preserves that sequence by append associativity. Entering and leaving
   rotation also spend one silent tick each. A nonempty front processes
   one job, adding a new job by cons. Only the proof and observation need
   reverse, length and sum on this path.

## How long can an interruption last?

[Bounded refinement](../../SquareKit/BoundedRefinement.lean) lifts local
zero-or-one logical steps to arbitrary budgets and lists of cuts. For a
pending result u from t the proof retains

~~~text
n + φ(u) ≤ φ(t) + k m.
~~~

Each silent step spends at least one unit of potential. A ready state has
zero potential for an empty rear and rear length plus two otherwise.
A rotating state has todo length plus one. The first enqueue into an empty
rear can add three, so k = 4 pays for the transition too. From any residual,
after φ(t) + 1 ticks there is either delivery or a matching positive
logical prefix. In rotation, `finish_rotation` gives the precise return to
ready after the remaining transfers and one phase change.

A completed run can leave unused fuel. For positive k, if the logical machine
delivers by m, the implementation delivers by φ(t) + k m. The proof uses
persistence of delivery and the pending inequality. In the other direction
projection witnesses finite delivery. [Loop adequacy](../../SquareKit/PartialLoop.lean)
then equates membership in the selected partial answers. Re-enqueuing zero
forever has no answer despite bounded internal work.

An outer implementation of rate l, potential ψ and projection g gives
combined rate l k and potential ψ + l (φ ∘ g). The
[worker relay](../../Examples/JointExecution.lean) adds a silent handoff
after each jump. Starting at the worker gives a deadline of twice the
initial rotation debt plus eight ticks per logical decision. These are
upper bounds on compiled transitions. They give no bound on policy time,
integer costs, total allocation or peak space.

## A restart that distinguishes the schedules

Start with empty front, rear [5,2], credit 7. Only job 2 appends 3.
Cuts of 2, 0, 1, 2, 3, 2 and 1 ticks include an empty restart and pauses
inside both reversals.

| Physical ticks | State | Ordered jobs | Earned |
|---|---|---|---|
| 2 | todo [2], accumulator [5] | [2,5] | 0 |
| 5 | front [5], rear [3] | [5,3] | 2 |
| 8 | todo [], accumulator [3] | [3] | 7 |
| 10 | ready, empty | [] | 10 |
| 11 | delivered | — | 10 |

Dropping the accumulator at tick two invents earnings of five. Matching the
first physical tick to one logical tick also fails. Four logical decisions
deliver ten, so the conservative physical deadline is 20 and the worker
deadline is 40.

## Library decision

Use the [seeded clock](../../SquareKit/SeededClock.lean) for autonomous total
updates. A guarded solution at coordinate n agrees with a compiled counter
query using n + 1 ticks. The final tick returns the coordinate. In `snapshot`
the coordinate itself records n physical ticks. Preserving the seed and
one update suffices for pointwise stream transport, as `synchronous` shows
for credit and earnings. Applying that rule directly across rotation would
erase the scheduling distinction.

Keep the [named loop trial](recursive-author-trial.md) experimental and
defer syntax. The reusable parts are the clock, the scheduling proof and
the FIFO client law. Representation design, phase invariants and choosing
a potential still require mathematical input. A useful next test for #235
is a client whose representation is genuinely relational, with several
possible observations and no single decoding function. The current
schedule composition uses a function at each boundary.
