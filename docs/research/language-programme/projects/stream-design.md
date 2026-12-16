# What should an author have to say about a stream?

**Keep the coalgebra, guard and transport laws in libraries.** For an
executable counter, start with an ordinary transition. For simultaneous
equations, expose the initial values and delays and derive the solver.
Both routes should let a caller ask for a prefix without choosing a
representation of the infinite result. A later compiler can change the
representation if it proves the same request law.

The most useful improvement to the current author interface would be to
make groups of library operations and their laws cheaper to import and
specialize. We could write the recurrence itself quite directly. Repeated
name bindings, arithmetic proof steps and host diagnostics accounted for
much of the remaining work. There is little evidence here that new
primitive syntax for streams would help with those costs.

## One change through four interfaces

Start two counters at zero and expose both before updating them
simultaneously. Change (y, x+1) to (y+1, 2x+1). At tick one the new
answer is (1,1), which already separates it from (0,1). At tick two,
(2,3) tests the use of both new values. Here is how the proofs fit
together. Each report gives a replay command and the sources.

| Question | What the author supplies | What the library or checking client derives |
| --- | --- | --- |
| [What stream is this?](codata.md) | A transition, a proposed value at time n and one step of arithmetic | Uniqueness by head and tail, then every requested prefix. The client checks the independent even and odd formulas and the transition on arbitrary inputs. |
| [Do the two equations determine it?](guarded.md) | Two updates, a delay with its initial value and the earlier clock equation | A unique pair of streams satisfying the simultaneous equations. An accumulator references their sum. |
| [Can we get the answers?](delivery.md) | A guarded body, initial state and solution proof, choosing the library evaluator `emit` and its correctness theorem | The library proves delivery for each length the caller requests, using a simulation with an agreeing history. Separate measured programs compare three ways to serve the same requests. |
| [Can we change setting?](transport.md) | A bit observation of the original pair and a preservation or obstruction proof | Agreement with target unfolding in two settings. The comparison for all coordinates decides finality of the mapped stream object. |

One implementer wrote both routes. A second session chose the change after
the first pair and shared support were frozen. The later tests reused
that change with full knowledge of it. The transport test deliberately
uses just the original clock. These are comparisons of work and expressed
obligations. Independent usability by a new author remains unmeasured.

## Which presentations recover each other?

A stream determines its head and tail and conversely. For a command
that observes coordinate i and passes the answer to a continuation,
we can recover the answer by choosing the identity continuation.
Recovering the entire command from that answer requires the naturality
law in the result type. Even a pure Boolean command can combine two
calls and escape this representation. The
[producer and consumer study](../../symmetric-producer-consumer-assessment.md)
gives the wider design context.

The [equation table](codata.md#recovery-boundaries) recovers its old
cells under transposition. A new coordinate column can survive the
same round trip while always returning the head. Independent coherence
with actual indexing detects that error. Likewise, even the complete
observed run leaves the transition unconstrained at an unreachable
state. In the [bounded parser](stream.md), exact witnesses at
the prefix and on fitting suffixes can distinguish policies that agree
on recognition. Still,
an edit to a branch outside the accepted inputs can escape those checks.
Choose the observation and retain separate policy evidence when clients
depend on it.

## What would justify more language support?

* **Copatterns.** The paired equations project and reassemble using one
  library proof. Test a notation only if authors repeatedly have to
  construct these adapters themselves across different observation
  families. Compare the resulting proof obligations and errors with an
  ordinary library call. A notation should expose what generated the
  uniqueness argument.
* **Guard checking.** Keep the current decidable check available as
  sufficient evidence. Rejection includes both an instantaneous swap
  with multiple solutions and a constant function that ignores its
  argument. Permit stronger, explicit proofs when a client has one.
  Removing a delay can even leave an evaluator that produces every
  requested length using a fallback. Inspect the values as well.
* **Execution.** Sixteen requests for 64 values reduce primitive calls
  from 1024 to 64 with retention. Requests for 64 then one increase
  list reads from 6048 to 6177. The direct machine needs just one pair
  to continue. Deriving a bounded history from delays, and specifying
  what happens when earlier answers are requested, is worth testing
  before adopting a default. #1195 tracks that experiment.
  #1162 separately tests suspension during
  silent work. None of this requires a general lazy evaluator.
* **Transport.** Keep the comparison visible at the call. Every finite
  observation can survive even when the comparison needed for full
  finality fails. An automatic transfer rule would still need evidence
  for precisely the requested conclusion.

Ordinary Lean supplies the mathematical library, dependent comparison
proofs and execution environment. The project supplies real definitions
and proofs via explicitly selected declarations. In the guarded trial the
two projects spend 62 lines on bindings alone. Ordinary Lean takes 40
lines for both versions together. Before extending the language, test
whether ordinary grouping and reuse can narrow that gap without hiding
the origin of a proof. Keep both the direct route and an inspectable
translation. No trial here verifies the translator or the host runtime.
