# Should a typed branch be a local theory extension?

For [#909](https://github.com/VladimirMarko/conaled/issues/909), the user
wants authors to invent languages and interpretations without fixing the
mathematics of a language core prematurely. Test whether adding a bit
and choosing a dependent section can be done as an ordinary library
extension. This is an exposed follow-up to the previous experiments,
not a repeat of the independent #903 author trial.

Freeze commit `e7e1f170182bf1a7bc4ad8b6b4e2ca9211c2a628` for this assessment.
See Examples/IndependentPacket.lean, Examples/FlagPacket.lean,
Examples/DoubleSubstitution.lean, SquareKit/DependentTheoryMaps.lean,
SquareKit/DependentPairPresentations.lean, the adjacent judgment and
administrative proof libraries and docs/research/language-programme/
{selection,flag,elimination,guarded-choices}.md. The #911 changes in the
checkout are unrelated.

The candidate is a disjoint extension of a binding signature with
nullary bit type, two bit values, two sections in B(k) and a conditional
indexed by k. Use the existing judgment and rule infrastructure and
embed old derivations. Try substitution into the previously typed
open body. Compare with interpreting a flag as selecting an existing
substitution or semantic input. A candidate rationale is that the syntax
of both branches can survive even when the answer does not distinguish
them. All of this is provisional.

Preserve the old declaration signature, checker, old clients and
categorical backend. Address arbitrary well-formed open context and index,
typed bit and zero, selection at the index, computation on both bits,
weakening, substitution including an unused binder, exact translated
syntax and the #908 results. Keep the nonconstant index, swapped branches,
and nested policy with identical meaning but distinct syntax. Distinguish
embedding, admissibility for a fragment, and full conservativity.
The frozen requirements are in the supplied preview.

Three lenses test different failure modes.

* Contract. Which rules and certificates suffice, and which additional
  laws would be needed for erasure or conservativity? Check a separating
  case or an obstruction.
* Author. Try one small use of the existing language for declaring this
  extension. Locate the repeated author obligations and identify a
  reusable or missing operation. Test a hard step in Lean.
* Setting. Test an interpretation through existing structure. Can it
  recover the same observations? Check a counterexample or positive
  comparison. Consider alternatives outside this presentation where useful.

Use the repository guidance for your lens. Work independently in the
assigned private directory. No source changes, shared rebuilds, issue
operations, delegation or reading other reports. Use the project shell
from the root with existing imports for any private Lean probe. Save
report.md for publication with evidence and a brief reproducible
discriminating case. Include prior exposure, assumptions, retention
case, concerns, recommendation, smallest useful change, costs and limits.
Keep private probes and results available. Do not refer readers to
private paths or rely on inaccessible files. Keep the report concise.
