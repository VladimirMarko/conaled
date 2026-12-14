# When can the backend execute just the policy?

Suppose we recognize a gate that returns the successor of its input
when a flag is true and zero otherwise. Replacing the flag by a literal
does nothing to the policy. Replacing the *input* by its successor
also leaves the policy intact. Both edits can change the answer.

[Three executable tests](../../../Examples/NativeBitDomain.lean) decide
whether we may feed the original slots to the observed policy after
such an edit. Choose the test by what the client observes.

| Client | Input index must agree when | Flag must agree when |
|---|---|---|
| Selected result | Some flag makes the policy keep the key | The answers on false and true differ |
| Key and result | Always | The answers differ |
| Executed decisions | Never | The policy starts with a branch |

These conditions quantify over all assignments in the following
family. [Extend the open context](../../../Examples/NativeBitFeed.lean)
with one more bit. Supply the old index after any number of successor
steps, and the old bit, new bit or either literal. Zero steps and the
old bit give exactly weakening. Each substitution is typed. For
arbitrary substitutions the policy still reads back, and whenever
the supplied expressions evaluate to a number and bit the translated
target has the corresponding selected result.

The [machine equivalences](../../../Examples/NativeBitExecution.lean)
hold at every fixed stack tail. A failing test rules out universal
agreement. It can still be safe for one particular assignment.
For example, selecting zero hides any change to the index in the
result. The packet always exposes the index through its successor.

## Recover enough information from the target

[Recognition](../../../Examples/NativeBitRecognition.lean) uses the
policy and the depth of its key as hints. For each of four possible
flag sources it re-emits the plan and compares the **entire** target
using [binding syntax equality](../../../SquareKit/DependentTheoryMaps/Compare.lean).
This accepts precisely the image of the family. There is no fallback
input. A leaf erases the flag, so several plans can match. Even a
branch with equal arms retains the flag in its syntax. The
[exact equality criterion](../../../Examples/NativeBitImage.lean)
uses a separate algebra to inspect the root test. This algebra
distinguishes syntax and carries no model validity claim.

[Execution](../../../Examples/NativeBitControl.lean) first compiles the
chosen argument expressions. The eager machine uses the existing mux
code. The branching machine evaluates only the chosen arm and records
each decision. Both return the intended fields and preserve the stack
tail. For every plan that recognition returns on a family member,
`run_recognized` also identifies the selected field with independent
[evaluation of the translated split](split-semantics.md).

[Examples](../../../Examples/NativeBitFeedCases.lean) separate three
equivalences. Changing an unreachable arm can preserve the packet and
the decision list while changing syntax. Repeating the same gate on
the true arm preserves the packet but adds a decision there. A test
whose arms agree still records its flag. The route records outcomes
in order. It omits costs, instruction locations and argument loads.

## What has to survive uniformly?

For any family of supplied pairs and any observation, ask whether
equal observations force equal client outputs. This is
[semantic factorization](../../../Examples/NativeBitObservation.lean).
A decoder on the range exists exactly in this case. The general
existence proof uses choice. The concrete recognizer is executable.
The [decoder example](../../../Examples/NativeBitFeedCases.lean) applies the
general theorem directly to emitted syntax in a larger universe.

To support **every policy** even for just the selected result, the
observation must determine the entire supplied pair. Keeping the key
recovers the index by cancellation. The gate distinguishes both flag
values because the key is positive. For all packets the gate alone
suffices as a test. For all routes exactly the flag must be recoverable.
These conclusions concern information, not a prescribed representation.

The single repeated flag matters. With independent guards, an inner
branch cannot in general assume the outcome of the outer test. The
tests above make no claim for those programs or for arbitrary raw
terms outside the recognized image.
