# Adding an interpreter after the packet language is frozen

A [new interpreter](../../../Examples/FinalPacketLate.lean) records the
values of packet bindings, outermost first, alongside the selected packet.
An inlined program and a retained binding return the same packet on
every input. The journal contains one entry for the binding and none
for its inlined counterpart. This remains true under any typed
substitution. No decoder of the complete packet function can recover
these entries.

**Use the final interface for new interpretations of this fixed vocabulary.**
Keep the existing [explicit tree](../../../Examples/PacketInteraction.lean)
for induction and reference. The experiment changes how authors express
the interpretation and obtain its laws. Both presentations describe
exactly the same packet programs.

## Work through a case

After `lake build Examples.FinalPacketLate Examples.FinalPacketComparison Examples.FinalPacketControls`,
pass this to `lake env lean -EhasSorry --stdin` in the project shell.

```lean
import Examples.FinalPacketLate
open SquareKit.FinalPacket.Late

#eval read (staged (nested .extra free)) 3
#eval read (staged (nested .extra inner)) 3
#check subst
#check execute
```

The two substitutions supply x = 2·3+1. The outer binding holds 8 and
the inner holds 16. Both runs record [8,16]. Choosing from free x gives
(8,9), while reading the inner binding gives (17,18). Thus a journal
without the packet can miss capture. Reverse the substitutions and
the intended case gives [9,18] and (9,10). `quoted` checks the tree,
including both weakenings. The stack target executes the packet and
preserves the tail. There is no claim that the machine emits the journal.

## Write an interpretation

The [frozen interface](../../../Examples/FinalPacket.lean) takes up the
idea of interpreting a typed expression by choosing an algebra, as in
[Kiselyov, §§3.3 and 3.5](https://okmij.org/ftp/tagless-final/course/lecture.pdf).
Here the packet layer uses an explicit Lean record. Index expressions
remain the original first-order syntax. In particular the author can
inspect that syntax. This is a bounded comparison of presentations.

1. Give a carrier at each context, two ways to select a packet and
   one binding clause. The journal evaluates the index and conses
   the value onto the body's entries. Lets inside an index and
   administrative lets introduced by the emitter contribute nothing.
2. To compare with an existing interpreter, supply a `Hom`. Show
   that the map commutes with both selections and binding. For example
   `forget` projects the packet. All three equations reduce directly.
   Uniformity of the program supplies agreement without an induction
   over that program.
3. To relate substitution to an action on observations, provide
   `Hom A (shifted A)`. A shifted observation awaits a substitution
   and runs in its destination context. The journal's `pull` maps
   an environment function to precomposition with the environment
   action of that substitution. The binding case needs the existing
   lifted-environment and evaluation laws. Apply uniformity to this
   map and specialize the resulting equality at the substitution
   and the destination environment, as in `Late.subst`.

## What is guaranteed?

The evaluation and exact quotation interpreters are separate. The
locally certified [packet implementation](../../../Examples/OpenPacket.lean)
maps to each. `Code.correct` and `Code.execute` use these two maps to
prove agreement and stack execution without an explicit packet tree.
`Code.subst` itself uses the shifted algebra. Its binding clause extends
the substitution while preserving the fresh variable. The old local
substitution proofs give the map from the certified interpretation to
its shift, which suffices for substitution on both projections.

The host type alone permits inconsistent answers. In the
[negative controls](../../../Examples/FinalPacketControls.lean), a
classical definition tests whether binding an index and immediately
selecting it is equal to direct selection. Evaluation satisfies that
equation. Exact quotation distinguishes the extra let. The definition
uses different selectors in the two cases and the packet fields
disagree. This counterexample is logical. It requires no claim that
arbitrary equality tests are executable.

Requiring uniformity under all the specified homomorphisms excludes
this case. It still matters which operations a map preserves.
`missing_bind` gives observers agreeing at the leaves and disagreeing on
the retained client. Also, running a program after substitution need not
be recoverable from its previous result. In `no_result_action`, two
variables initially pass a variable test. The same substitution replaces
only one by a successor. No operation on the cached Boolean can
implement that change.

The [earlier selective inliner](../../../Examples/PacketVariant.lean)
also runs as a late interpreter. It keeps the administrative let for a
variable and removes it for a successor. `selective_agrees` proves packet
agreement for every uniform program by projecting to evaluation.
`selective_fails` starts with a variable, then substitutes its successor.
Reinterpreting removes a let that remains if we substitute in the old
output. Uniformity guarantees agreement along the supplied projection.
Commutation with substitution on exact targets requires a separate map
into the shifted algebra, and the proposed action fails here.

## What the other presentations can recover

The [checked comparison](../../../Examples/FinalPacketComparison.lean)
uses the explicit packet tree as an algebra. Folding into any algebra
gives a homomorphism. Hence `uniform_iff` characterizes uniformity by
equality with the fold of the program's own tree. Both round trips
hold. This supplies induction and imports the existing composition
theorem for substitutions. The original capture, reversed order and
both selection controls from [#903](interaction.md) still pass.

Even exact quotation determines every uniform interpretation in this
fragment. The emitter is injective. The body of the outer let is
another let for a packet binding or a pair for a selection. The
second component distinguishes the selections. This argument yields
uniqueness on the image. It supplies no inverse parser for arbitrary
targets. No algebra can distinguish writing a selection directly
from obtaining that same selection by a substitution already erased
in the program.

A cheaper target observer counts consecutive lets down the body. It
gives two for the retained binding and one for the inlined version,
unchanged by substitution on this image. An arbitrary product variable
can acquire a let by substitution. The count can also miss capture
and the selected element. A change of lowering could invalidate this
observer without affecting packet execution.

## Independent assessments and costs

For [#917](https://github.com/VladimirMarko/conaled/issues/917) the
[brief](final-trial/brief.md), operations, clients and both interpreters
were frozen before three independent assessments. The original Trial
module is published as FinalPacket. The late author's source changed
only its import. The other two reports refer to private scratch modules.
Their overlapping arguments are combined in the comparison and controls.
The initial reports retain their original names and limitations.

* The [author](final-trial/author.md) wrote the journal and local
  comparison proofs. Its eight-line algebra needs no change to a prior
  definition. The journal still repeats both choices. Keeping the
  projection next to it checks that duplication.
* The [contract assessment](final-trial/contract.md) independently
  recovered the round trips and composition and supplied the failure
  of substitution on a cached result. It motivated the explicit recipe
  for observation actions above.
* The [alternative](final-trial/alternative.md) supplied the count
  and independently established quotation injectivity. The count
  takes three lines. Its stability proof still uses the source grammar.
  Prefer that narrow observer if the exact lowering itself is the
  desired observation.

In one local run with prebuilt imports and Lean's profiler, the frozen
141-line interface took about 59 ms elaboration and 11 ms type checking.
The 115-line late submission took about 59 and 23 ms respectively.
The original OpenPacket, PacketBinder, PacketVariant and PacketInteraction
modules individually ranged from 36 to 176 ms elaboration and 9 to 61 ms
type checking. These are different workloads, including controls.
Reproduce the measurement on each file with
`lake env lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 FILE`.
It excludes a fresh build and measures neither editing time nor an
overall saving. Served model diversity and comparable token costs
were unavailable.

The next discriminating test is a fourth operation with the same
lowering and result as an old one but different author-visible
provenance. Check which interpreters and comparison proofs must change,
whether old authors can still run their programs and what remains
observable after compilation. This trial supports adding observers
to a fixed vocabulary. Extension of the vocabulary remains open.
