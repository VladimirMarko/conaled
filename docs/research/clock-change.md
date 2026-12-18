# Which temporal guarantees survive a change of clock?

For #1363, keep the ordinary value interface. Add a clock comparison only where a
caller needs one. In particular a proof about completed values cannot license an
optimization for a caller who inspects a pending request. There are two useful
tests before reusing a proof in #1348.

1. Does the observation determine the requested output for every permitted
   completion of the hidden data?
2. Does the comparison preserve the relevant time or cost bound in the
   caller's units?

The [checked cases](../../Examples/ClockChange.lean) separate these questions.

## A stream seen on two clocks

Time starts at natural tick zero. A prefix of length n sees exactly the
coordinates below n. Longer prefixes extend shorter ones by list prefix order.
[Sampling](../../Applications/FRP/Sampling.lean) proves that
`Temporal.Synchronous` on all such prefixes agrees with coordinate causality.
For output tick n, causal dependence allows inputs through n, strict past
dependence allows only indices below n, and `Ahead k` allows through n+k.
Thus the first strict output must be independent of input. The empty output
prefix always agrees.

Deleting the first tick of input and output is our one-sided shift test.
Commuting with this shift implies commuting with each finite iterate, by
repeated substitution. The shift itself commutes yet reads one tick ahead.
Adding the absolute tick number to the current input is causal, fails the
shift test already at zero, and needs the current input. A prefix delay
with fixed initial value is strict. Its initial value matters when shifting
the origin.

For a delivered [processor](../../Applications/Progress/Processors.lean),
input length at most n+1+k for request n+1 suffices for `Ahead k`.
In a cascade f then g, the existing machine requests f's demand at g's
demand and adds their work bounds at those respective requests. Semantically
the lookaheads add, since g can ask about every intermediate tick through
n+l, each of which needs inputs at most through n+l+k. This upper bound need
not be minimal. A constant output can ignore the entire intermediate result.

Now let the slow clock read fast ticks 0, 2, 4, …. Require a square for
**all** fast inputs. Without it even one tick of anticipation can ask for an
invisible odd coordinate. With it, we can fill each odd coordinate by
repeating the preceding value. Fast tick 2n reads at most through 2n+k, so
this completion needs slow ticks only through n+⌊k/2⌋. This is why
`downsample` can round down. In the other direction, fast outputs at odd
ticks could secretly read the next input, even if the slow operation is
identity. Slow causality cannot certify fast causality.

The concrete cascade drops two fast inputs and adds the current tick.
The first square uses the delivered drop processor. The second adds twice
the tick number at the slow clock. Pasting gives slow output x(n+1)+2n,
where x is the sampled input. Slow lookahead one is necessary at tick zero.
The proof concerns the meaning of the cascade. It supplies no implementation
cost for the second stage.

Strict past dependence passes forward even for an empty alphabet, where
identity is vacuously strict and there is no stream. For feedback supply
a filler value for each solver. The two values may coincide. The
[guarded solver](../../SquareKit/GuardedStreams.lean) constructs a fast fixed
point. Its sampled value solves the slow equation by the square, and slow
uniqueness identifies the independently solved stream for any solver filler.
The test prefixes 4 and 9 at the fast clock. Only 4 initializes the slow
loop. In contrast, shifting after a single delay cancels its guard, leaving
identity with multiple fixed points. The proof needs strictness of the loop
body for this solver. Other selection principles, including least solutions
and decomposition of mutual systems, remain with #763.

## An event trace seen after a finite pause

[Trace](../../Applications/FRP/Trace.lean) counts processing actions, including
idle steps. Event timestamps instead index the batches a query asks about.
For fixed starting states and packet streams, `run_persists` keeps an answer
on the same schedule. `interleavings_agree` equates returned answers across
schedules. Neither promises an answer. For `eventual_observation` each source
must have an available finite prefix closing the queried timestamp, and
processing must be fair. Relating the result to an external truth also
requires the initial and packet obligations of `traceRep`.

[Idle](../../Applications/FRP/Idle.lean) keeps the availability functions
unchanged and inserts k idle actions at startup. Monotonicity makes every
delayed read legal. Every originally processed prefix is reached k steps later,
preserving fairness when supplied. The full state at m is the original state
at m−k with subtraction truncated at zero. An answer present initially is
still present. An answer first available at positive step r now first appears
at r+k, by persistence and absence at r−1. This exact comparison requires
no fairness.

For the [ordered batch](../../Examples/FRPTrace.lean) at rational timestamp 2
the right source certifies silence and the left supplies [3,4,3]. The original
right-first schedule needs two steps. For any proposed processing deadline m,
choosing k=m misses it while preserving fairness and every eventual value.
The early absence is visible to a caller checking interruption state.
The bound counts actions. [Digital](../../Applications/Timing/Digital.lean)
instead propagates stability intervals under specified signal delays.
Converting between these units would need a separate realization contract.
Runtime policy and partial-spine demand stay with #27 and #526. The restricted
[stream interpretations](stream-settings.md) and
[finite clock clients](clock-observations.md) need no new temporal premise
for their original observations.

## Replay

Run `direnv exec . lake build Examples.ClockChange` at the repository root.
The examples are named private theorems included in the integrated proof audit.
