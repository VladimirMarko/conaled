# An update that inspects the oldest bit

A private event consumes the oldest bit if one exists. Red appends
two blues to what remains. Blue appends a red. An empty queue stays
empty. A public event always appends blue.

In the [earlier trial](change.md) an author could choose a sequence
of fixed edits. **No fixed edit sequence implements this update.**
Enqueuing and deleting preserve equality of lengths between two
inputs. Our update returns lengths two and one on the two singletons.
The [obstruction](../../../experiments/expressions/front/Independent.lean)
applies to fixed FIFO commands. It does not classify all possible uses
of the author library.

## Where the missing operation belonged

The reader accepted a use of the name `oldest` and emitted a reference
to that name in the author namespace. Lean rejected the missing export.
The earlier queue API exposed edit lists, simulations, append and
reversal but no head case analysis. The underlying
[FIFO interface](../../../Applications/Sequences/AbstractFIFO.lean)
already had both observations.

The [new library](../../../Examples/FrontLibrary.lean) exposes
`byFront` for any queue of bits and any small result type. The author
provides an empty answer and a function of the oldest bit and the
remaining queue. The host supplies queue operations and a lifting
lemma. Two empty answers must be related. For each common head, the
branch functions must send related residual queues to related results.
A queue simulation provides head agreement and related tails.
`inspected` applies this rule to the existing symmetric queue and list.
Its concrete conclusion requires the representation invariant on the
input. The author can use that rule without handling instance search
or implicit arguments. No parsing or evaluation rule changed.

## Author work and checks

One author wrote both versions from public examples. This checks
capability and reuse. It cannot compare independent discovery times.

* [Expressions](../../../experiments/expressions/front/peek.forms)
  supply the branch, the two updates, a second implementation on
  symmetric queues and the proofs. The equation for a nonempty
  queue separates the choice of the final bit from the choice of
  which word it follows. The author proves it for **every tail** by
  splitting the head bit. The representation proof splits that same
  bit and applies the enqueue rule once or twice.
* [Direct Lean](../../../experiments/expressions/front/native.lean.txt)
  matches on the optional head, then branches on the supplied bit.
  It uses ordinary cases and rewrites the observed head directly with
  the old simulation theorem. Its relation proof needs no new exports.

The two versions share the existing experiment language, handlers
for ordered answers and acceptance contract. Each reuses its own
six-case simulation proof verbatim from the prior trial. The reader
takes an explicit library name for each imported operation. It
requires ordinary word tokens, so the author-facing proof names
avoid underscores.

The [common checks](../../../experiments/expressions/front/Independent.lean)
use a separate list definition. They verify the private update on
every word, the symmetric implementation at every related pair, and
the whole fold from empty. For every generated experiment the checked
collection is the original ordered answer with the reference fold
applied to each history. A wrong implementation that keeps only the
first cell before stepping passes the empty and singleton checks.
Two public events followed by a private one expose the missing tail.

## Preparation and reuse

Library preparation added one 43-line file and one import. The two
author fragments before adding the existing simulation proofs are
36 lines (1,711 bytes) of expressions and 39 lines (1,333 bytes) of
Lean, counting newlines and blank lines. Lean includes a namespace
opening and reuses its earlier closing line. These counts exclude
the common verification harness. They describe text size only.

Now change the first appended blue in the red case to red. Either
author changes one constant. The law and proof are parametric in
that choice. For each run the checker pins the constant separately,
so forgetting the edit fails even if the law holds. Each version
pays for a fresh Lean check. Expression replay also checks the exact
emitted bytes, then checks the emitted module again for the common
comparison. The [binding experiment](bindings.md) concerns the choice
of symbols and scoped arguments. Here the language of experiment
terms stays fixed. Inspection belongs to the chosen history algebra.

## Replay

From the repository shell run
`bash experiments/expressions/front/probe.sh`. The script checks all
four combinations in separate directories and prints per-step
timings. It imports the old trial unchanged. The host provides the
reader, Lean checking, queue implementations and the independent
comparison. The reader's interpretation of source bytes remains in
the trust boundary.
