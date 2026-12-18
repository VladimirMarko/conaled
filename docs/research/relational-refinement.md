# Interrupted execution with several logical interpretations

[Issue #1482](https://github.com/VladimirMarko/conaled/issues/1482) asks
whether the [FIFO bounds](interruptible-fifo.md) need a decoding function.
They hold for every related start. The logical time matching a physical
pause can depend on that start.

## A sum with several valid residuals

The [signed sum](../../Examples/RelationalSum.lean) uses the FIFO earnings
program with reinsertion disabled. One transition earns the next job and
removes it. The transition on an empty queue returns the balance.
Interpret a physical state (xs ++ ys, c) as (ys, c + sum xs) with potential
length xs. The logical machine has already earned the prefix xs. Processing
one prepaid cell takes zero logical ticks and spends one unit of potential.
With an empty prefix the two machines take the same step. Associativity of
integer addition justifies the change of balance, including negative jobs.

Consider ([7, −2, 4], 0). Two interpretations give the following observations
after the first physical job.

| Starting interpretation | Starting potential | Logical ticks | Logical residual | Remaining potential |
|---|---|---|---|---|
| ([7, −2, 4], 0) | 0 | 1 | ([−2, 4], 7) | 0 |
| ([], 9) | 3 | 0 | ([], 9) | 2 |

The first row cannot spend a silent tick with zero potential. The second
cannot advance because it would deliver while the physical run is pending.
The checked negative controls `no_decoder` and `no_shared_tick` rule out a
single function preserving every pair and a common first logical budget
under this contract. Choosing just one valid pair would lose information.

The [worker and relay](../../Examples/InterruptibleFIFO.lean) add another
schedule. After the worker processes 7, the relay has one handoff pending.
The two remaining potentials become 1 and 5. Starting at the worker, both
interpretations guarantee delivery of 9 by tick eight. One pays 0 + 2 × 4,
the other 6 + 2 × 1. This is a deadline, and delivery already occurs at
tick seven.

## What commutes

The [relational law](../../SquareKit/RelationalRefinement.lean) quantifies
over every witness R(t,s,p) of a physical state, a logical state and an
available potential. For every physical budget n it supplies some m ≤ n.

~~~text
        t ─── run n ───► delivered x     or     pending u
        R(t,s,p)             equality            R(u,v,q)
        s ─── run m ───► delivered x     or     pending v
~~~

In the pending case the same q must satisfy n + q ≤ p + k m for rate k.
There is no charge for unused fuel after delivery. A one-step obligation
suffices by induction. A pending prefix longer than p must match positive
logical work. With k positive, delivery in m logical ticks guarantees
physical delivery by p + k m. Finite delivery in the other direction
follows from matching. [Adequacy](../../SquareKit/PartialLoop.lean)
gives equality of selected answer membership, including for partial loops.
The bound concerns transitions and does not imply termination.

For two relations P and R, compose through a common state t with
P(u,t,q) and R(t,s,r). If the outer rate is l and the inner rate k,
the combined potential is q + l r and the rate is l k. Multiply the
inner inequality by l and add the outer inequality. The intermediate
tick count cancels. The remaining potential uses the same intermediate
residual for both proofs. No global function selects t.

## Consistency across cuts

Independent endpoint proofs could conceal a change of intermediate state
between pauses. `History` records a physical budget list and its logical
budget list. The next segment starts at the previous residual pair with
its remaining potential. A zero budget is allowed. The logical list stops
at the first delivering segment because subsequent fuel leaves the answer
unchanged. `History.total` proves the cumulative inequality for that very
schedule whenever the result is pending.

`History.comp` pastes two histories whose intermediate schedules agree.
To construct them, obtain the first history and run the second proof on
its logical budget list. In `split_sessions` the same three prepaid jobs
can be split after 7 or after −2. The intermediate states are respectively
([−2, 4], 7) and ([4], 5). Both splits work for every finite list of
physical budgets, even though the endpoints and total potential coincide.

## Integration decision

Use [functional bounded refinement](../../SquareKit/BoundedRefinement.lean)
when the decoder and potential are functions of physical state. The
[ordinary graph](../../SquareKit/Relations.lean) paired with the potential
recovers exactly the previous observation and run contracts. The old
one-step, composition, progress, deadline and selected-answer theorems
now use the relational proofs. The FIFO client needs no changes.

Use the relational interface when a choice of representative would discard
required observations. It requires agreement on delivered answers and
deterministic compiled loops. It supplies proof witnesses for finite
schedules. It does not synthesize a runtime scheduler, identify a unique
logical time, or prove fairness for nondeterministic machines.
