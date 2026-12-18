# Productive codata with relational observations

[Issue #1488](https://github.com/VladimirMarko/conaled/issues/1488) extends
[interrupted relational execution](relational-refinement.md) from one
answer to an unbounded succession of related emissions. A yield must
leave enough potential to pay for the next observation. A delivered
loop answer had no such obligation.

## A stream with two readings

The [checked example](../../Examples/RelationalStreams.lean) counts from
zero, inserting one silent transition before each number. The reference
counter can consistently read all numbers positively or negatively.
The sign belongs to the reference state. A single physical number n
can represent either integer z of magnitude n.

Both pipelines keep odd magnitudes and double the retained values.
The test agrees on related inputs, and doubling preserves the magnitude
relation. Each physical reading below follows the same execution.

| Physical ticks | Ordered physical output | Positive reading | Negative reading |
|---|---|---|---|
| 3 | [] | [] | [] |
| 4 | [2] | [2] | [−2] |
| 8 | [2, 6] | [2, 6] | [−2, −6] |

At tick three the physical counter has rejected zero and spent the silent
step before one. The cuts 3, 0, 2, 3 test an empty restart and a pause
after the first yield. The proof log stores the newest value first.

Theorem `both` identifies one physical stream and proves the pointwise
list relation for every finite prefix of both independently defined
reference coalgebras. No single function on output values can recover
both readings of 2. Determinism fixes each stream once its seed is given.
The relation allows several seeds, without choosing a different sign
at each observation.

## Progress and costs

The [step law](../../Applications/Progress/RelationalStreams.lean) relates
states with potential p and uses a separate relation on emitted values.
A physical tick can wait, match a silent step, or match an emission.
Waiting must leave a related state with 1 + q ≤ p. Either matched step
must leave 1 + q ≤ p + k for rate k. Matching an emission also relates
its values. This rules out infinite unmatched waiting.

For a finite delivery at either endpoint, the other endpoint delivers a
related ordered list of the same length. If n counts physical transitions
and m counts logical transitions, the related residual carries q with

~~~text
m ≤ n                 n + q ≤ p + k m
~~~

Projection follows the physical evaluation. Realization uses induction
on p + k m, decreasing even during a wait. Both extend by induction over
[finite deliveries](../../Applications/Progress/Streams.lean). Thus
productivity transfers in both directions. It means delivery for every
finite demand. No fixed delay per output is assumed.

The example composes a rate-two delay with a rate-one change of reading.
The logical filtered counter delivers n outputs in exactly 2n steps from
zero. The physical prefix bound is 1 + 4n, including the initial wait
potential. This is a transition deadline, not an allocation or latency
measurement. Composition through an intermediate value uses an existential
witness. State potentials compose as outer potential plus outer rate
times inner potential, just as for partial loops.

For pauses between yields, `compiled` applies the
[existing history theorem](../../SquareKit/RelationalRefinement.lean)
to instrumented tail calls. Every tick updates a cursor and a reverse
log. `record_delivery` identifies the complete log and successor at any
delivery boundary. `sessions` covers arbitrary finite cuts, including
pauses during silent work. The log is proof instrumentation. No buffering
or memory claim follows for a target implementation.

## The meaning layer and the compiler

The [fusion proof](../../Applications/Progress/RelationalFusion.lean)
uses the existing [pipeline compiler](../../Applications/Progress/SequencePipeline.lean)
and its independent interpretation on observation ideals.

~~~text
delayed source ── fused filter/map ──► physical producer ── observations ──► I
   related                               related                         related
signed source  ── fused filter/map ──► logical producer  ── observations ──► J
~~~

For each row, `fuse_step` identifies the embedded transition with the
compiled filter followed by map. Then `fuse_square` uses the compiler's
commutation theorem to identify the observation ideal with the semantic
fold of that pipeline. The vertical law `pipeline_related` proves that
every open prefix in either ideal has a pointwise related prefix in the
other. On productive inputs to the stream theorem, the ideals are total
stream meanings. The proof uses the [productive invariant](../../Applications/Progress/SequenceTotal.lean)
and determinism to align prefixes of each length.

Use this law for pure, deterministic, nonhalting producers. The filter
decisions must agree, and the map law is required only for retained
values. A matched rejection becomes a matched silent step. Even if the
original producers are productive, both filters may reject everything.
Theorem `starvation` checks this case. Prove productivity for at least
one filtered endpoint before claiming total output streams.

Keep the existing [partial sequence semantics](../../Applications/Progress/Sequence.lean)
for explicit ends. Open prefixes alone cannot distinguish completion from
permanent silence. This result covers filter followed by map. Extending
the relational law to zip would also have to track a held value and the
demand schedule of two inputs.
