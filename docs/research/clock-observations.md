# Which observations can a clock client request?

[Study #1340](https://github.com/VladimirMarko/conaled/issues/1340)
uses the [paired clock](stream-settings.md) and the
[observation contracts](codata-elaboration-termination-contracts.md).
Keep bounded execution available everywhere the steps and lists are available.
Offer a proof of equality of whole behaviors through a rule indexed by the
commands and replies. Adding a close command shows why the index matters.

## A finite client

[Bounded](../../experiments/expressions/observeclock/Bounded.lean)
imports only Init. It requires finite data per request, including unbounded
natural numbers represented by finite values. It assumes neither a fixed
machine word size nor a finite set of states. `run` makes one total step per
input and retains the last state. The paired clock records the two totals and
an optional left sample. `tick` reports a quiet pull or a delivered pair.
`serve` additionally accepts close and retains an ended state.

[ReadClock](../../experiments/expressions/observeclock/ReadClock.lean)
has no stream argument, finality premise or global solution. It checks
the following run using computation alone.

| Request | Response and checkpoint |
|---|---|
| Six pulls from start | One (0,0) and five quiet steps. Totals (3,3), holding 2 |
| Zero more | No replies. The checkpoint survives |
| One more | (2,3), totals (3,4), empty slot |
| Instead close at six and pull again | Two explicit end replies, no live cursor |

Exhausting the request says nothing about future replies. Termination of
the loop follows by induction on the input list. It assumes a total step,
provided here by case analysis and natural arithmetic. It gives no uniform
cost bound for that arithmetic.

## External proofs and their scope

[Behaviors](../../experiments/expressions/observeclock/Behaviors.lean)
works in small Lean types with total functions. For command type I and reply
type O, consider the functor taking X to I → O × X, acting on the successor.
Its final coalgebra has carrier List I → I → O. After a finite history,
ask what reply a further command produces. The next behavior prefixes this
command to future histories. `unfolds` gives the morphism and `unique`
uses induction on histories and function extensionality. This is a direct
universal property for this functor. It needs no choice of productive hits.

* `cuts` takes a step square to every finite run, including its residual
  state. In particular `replay` relates each finite execution to the final
  coalgebra with the whole remaining behavior.
* `coinduct` uses the same square as a graph bisimulation. Pasting with
  the target unfolding gives a second morphism into the final coalgebra.
  Uniqueness identifies it with the source unfolding.
* Equality is pointwise at every finite history and next command.
  `later` constructs two behaviors agreeing up to any given history length
  and differing beyond it. Even all pull-only tests lose information.
  [`hidden`](../../experiments/expressions/observeclock/ClockExamples.lean)
  compares a service that ignores close with the actual service. They agree
  after every number of pulls on the next pull. They disagree immediately
  on close. Restricting the observation type fails to reflect equality.

[InterpretClock](../../experiments/expressions/observeclock/InterpretClock.lean)
instantiates these facts. For a single command the ordinary stream object is
final for O × X in small types by the existing
[stream proof](../../experiments/expressions/codata/StreamEquations.lean).
`stream_eq` recovers its coiteration by that uniqueness rule. `all_pulls`
proves equality of the rich and reduced streams of replies. Finite positions
determine these streams by extensionality. For arbitrary input streams
`streamed` reuses [Mealy prefix agreement](../../Applications/Progress/Processors.lean).
That module also defines infinite inputs and processors, so the finite
module implements its own small loop returning the residual state.
`replies` proves the projection to the installed list evaluator.

The [guarded library](../../experiments/expressions/guarded/Feedback.lean)
solves the two delayed equations starting at (0,0). Next left reads current
right and next right reads current left plus one. `mutual_eq` identifies
both coordinates with the installed trajectory. `feeds` connects them to
the counter that supplies both filters. `clock_square` reuses the existing
[sum simulation](../../experiments/expressions/held/Schedule.lean).
`budget_eq` recovers its ordered deliveries by removing quiet replies.
`progress` imports the separate [gap proof](../../experiments/expressions/held/Gaps.lean)
to obtain exactly n+1 pairs and the projected endpoint after 2+5n pulls.

The proof that a step returns does not rule out silence forever. The
[controls](../../experiments/expressions/observeclock/ClockExamples.lean)
reuse the never-matching right filter with a waiting left sample. No finite
search yields a pair there. A separate body applies a constant function to
an undelayed reference. Its denotation is guarded, yet the syntactic check
rejects it. These results test distinct obligations. Using constructors to
write the delayed body and destructors to read the service makes no decision
about induction or coinduction.

## What to expose to authors

[Admission](../../experiments/expressions/observeclock/Admission.lean) is
a small typed Lean interface. Given a comparison with a checked step square,
`check` returns evidence for the requested claim and `ask` returns the
corresponding target observation or an error. The rule argument concerns
uniqueness for the indicated behavior object. Existence comes from
`unfolds`. Without the rule a word still works, including the pending
sample request. A whole request fails with advice to give a finite word or
install the matching rule. The API never substitutes a finite answer for
that request.

| Route | Single command | Adding close |
|---|---|---|
| Explicit library | Prove the sum square once and use uniqueness | `explicit_rule` checks four state/command cases. Three compute, one applies the old square. `explicit_service` repeats the uniqueness application |
| Derived proof | Apply `coinduct` to the square | `serve_square` discharges the four cases once generically. `all_commands` applies the same proof rule with no new machine proof |
| Typed surface | Package the local proof once as `clock` | `clock.closable` needs no new local proof. Give the command-specific rule once per whole request, zero times for finite words |

The surface experiment measures written obligations in one project. It
does not measure author time or add parser syntax. Keep the derived library
rule and the specific diagnostic. The evidence here does not justify a
general coinduction primitive. The optional rule is a policy in Lean, where
the proof exists for both alphabets. The finite client is separately built
without either presentation. In another category, the issue can be
mathematical. The [constant sheaf example](../../Examples/ConstantSheafStreams.lean)
preserves every finite Boolean prefix comparison but loses finality for the
transported stream in sheaves over Cantor space. Its local coordinates lack
one locally constant lift. `missing_lift` checks the actual nonfinality
theorem. No stream instance supplies arbitrary final coalgebras.

## Replay

Run `bash experiments/expressions/observeclock/replay.sh` from the development
shell. It builds the two finite modules before adding project dependencies,
records their imports and checks that the stronger unfolding is absent.
Then it runs the held-pair regression, audits the six modules and the reused
feedback module, and rejects a unary certificate at the branching request.
The expected errors are part of the replay.
