# Relational fusion with two sources

[Issue #1489](https://github.com/VladimirMarko/conaled/issues/1489) extends
[unary relational fusion](relational-streams.md) to two independently
advancing producers. The [binary implementation](../../Applications/Progress/RelationalZip.lean)
uses the [existing left-first cursor](../../Applications/Progress/Sequence.lean).
Its state consists of both source states and an optional left value.

## A restart that changes the answer if information is lost

The [signed product](../../Examples/RelationalZip.lean) combines two
filtered counters. Each keeps odd numbers and doubles them. The delayed
left starts at zero and produces 2, 6, 10, … in four ticks per output.
The undelayed right starts at two and produces 6, 10, 14, … in two.
The logical counters independently choose positive or negative readings.
Multiplication preserves magnitude for all four choices.

| Physical ticks | Left state | Right counter | Held | Ordered products |
|---|---|---|---|---|
| 0 | waiting at 0 | 2 | empty | [] |
| 4 | waiting at 2 | 2 | 2 | [] |
| 5 | waiting at 2 | 3 | 2 | [] |
| 6 | waiting at 2 | 4 | empty | [12] |
| 10 | waiting at 4 | 4 | 6 | [12] |
| 12 | waiting at 4 | 6 | empty | [12, 60] |

At tick five the right counter has rejected two. The logical cursor at
tick three still holds 2 or −2. The next physical tick emits 12. Clearing
the held slot would pull a fresh left value and emit 36 after five ticks.
The cut list 4, 1, 0, 1, 4, 2 includes a zero-budget restart during this
pause. The instrumented log records newest first.

If the left stays silent, the right counter never moves. Prefetching even
one rejected right input changes its residual. If the right stays silent,
the machine keeps the first left value and never advances the left again.
The proofs cover arbitrarily many silent steps.

## The two squares

~~~text
physical inputs  ── left-first zipWith ──► physical producer ── observations ──► I
  related inputs                             related yields                  related
logical inputs   ── left-first zipWith ──► logical producer  ── observations ──► J
~~~

For each row, the [pipeline compiler](../../Applications/Progress/SequencePipeline.lean)
has an independent interpretation on observation ideals. Theorem
`compiled_binary` equates the machine fold of two filter/map inputs, zip
and a final map with the fused source, including the initial cursor and
its step function. The proof uses `zip_step` on every cursor. Theorem
`zip_square` takes meaning laws for arbitrary child pipelines. It uses
the existing map and zip squares to derive the semantic fold of the
parent. In the example `pipeline` relates those two semantic folds.

A suspended cursor needs its own meaning. Given residual observation
ideals L and R, the empty cursor denotes map op (zipLeft L R).
Holding a denotes map op (zipLeft (cons a L) R). Theorem `held_square`
restores the consumed observation before applying the independent
[partial-spine zip](../../SquareKit/PartialSpine/DemandZip.lean).
It requires no replay of the left source and no productivity premise.

Vertically, `Paired` relates both input states and requires either two
empty slots or two related held values. With no held value only the left
source runs. Its yield fills the slot and counts as a silent zip tick.
With a held value only the right source runs. Its yield consumes the
slot and applies the binary operation, which must preserve the chosen
output relation on related arguments. Both cases leave the other
source's potential unchanged. Adding the potentials and taking the
maximum of the two rates therefore satisfies the
[stream refinement law](../../Applications/Progress/RelationalStreams.lean).
This transfers ordered prefixes, productivity and arbitrary finite
interruption histories. The instrumentation stores a reverse log for
proofs and replay.

## Exact cost and scope

From an empty slot, equal-length input deliveries of costs m and n give
the mapped zip in exactly m + n transitions. Conversely, `split_delivery`
recovers the two input deliveries, their residuals, the empty slot and
that same cost decomposition. No injectivity of the binary operation is
needed. With a held value the next result costs just the remaining right
delivery. These counts stop at the last emission, excluding any following
silent work. Zip is productive exactly when both inputs are productive.

The example proves exact costs of 6n physical ticks and 4n logical ticks
for n outputs. The generic comparison also gives the looser deadline
1 + 8n from initial potential one and rate two. The exact costs count
source transitions, including rejections. They make no claim about
allocation, arithmetic cost or parallel speedup.

## Three independent inputs

The nested example adds a third filtered counter starting at four. The
outer zip holds 10 after two ticks. At tick seven the inner zip holds 2
while waiting for 6. The cut list 2, 4, 1, 0, 1 restarts with both slots
occupied. Tick eight emits 120 and clears both slots. Theorems
`nested_pipeline`, `nested_restarts` and `triple_streams` reuse the binary
laws for all eight choices of signed readings. Theorem `triple_cost`
proves exact cost 8n from this seed.

Use the binary rule recursively for independent, pure, deterministic
producers with left-first demand. Each node carries its own held slot.
An explicitly ending sequence, a shared mutable source or a scheduler
that speculates on the other input needs its own demand contract.
