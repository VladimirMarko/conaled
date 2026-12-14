# Interpret one vocabulary by another

Assess the experiment proposed in [#941](https://github.com/VladimirMarko/conaled/issues/941)
against `299051c34d0dd03e633f778be4b7dbcbc2301f92` in VladimirMarko/conaled.
Use that committed tree. Concurrent #940 source reuse work is outside
the decision. No change to the language specification has been approved.

The goal is for authors to invent languages, interpretations and proofs.
Vladimir wants expressive power with a small general core. He is concerned
that current mathematics might shape the semantics too narrowly and
that opaque generation may conceal important choices. Library constructions
and multiple language experiments are welcome. Surface syntax is open.

## Question

Should this trial interpret a primitive from input A to output B by a
target term with one free variable of type A and result B? The candidate
uses capture-avoiding substitution at each application, including below
lets. Target semantics pulls back by evaluating the image at the argument.
This could give syntactic identity and composition, model agreement and
stack execution using existing machinery. Duplicating or ignoring the
argument may change work. No effects or divergence are assumed. The
choice of representation and exact laws are open.

Read FirstOrder.lean, SquareKit/FirstOrderContext.lean, the finite
examples in Examples/FiniteTheory.lean and Examples/TheorySource.lean
and the issue's controls. Test two composable nonidentity interpretations,
an order-sensitive observation and a changed target. Author edits outside
Lean, independent source linkage and exact checking matter. No migration
or general representation of binding or theory laws is required.

## Independent questions

* Contract. Which guarantees follow and what needs separate evidence?
* Author. What work and hazards face a file author implementing or
  changing the maps and their checks?
* Alternatives. Which formulation or counterexample best tests the
  proposed scope and its costs?

Inspect the pinned code and reason from concrete examples. No builds,
checkout changes, external research or tracker activity. Save a short
self-contained assessment under the assigned perspective in the private
task directory. The coordinator will preserve all three reports alongside
the synthesis. Identify unchecked claims and exposure.
