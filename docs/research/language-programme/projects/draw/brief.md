# Compiling a single draw used twice

For [#1108](https://github.com/VladimirMarko/conaled/issues/1108),
decide how to support an author who wants finite bit draws,
sequencing, variables and a binder that evaluates its argument
once. Can a reusable library handle state under binders while
authors still define syntax, interpretations and proof obligations?
The programme seeks an expressive language with a small core and an
ordinary compilation route. A successful application need not
commit the language to a particular model of effects.

One candidate is to thread the tape explicitly through first-order
terms. Compile each phrase to produce a word and the remaining tape
or exhaustion. Bind this product with a target let, and pass a
fresh variable to the body for the value and a separate projection
for the remaining input. Derive open correctness by comparing a
direct fold with this interpretation, then use the existing stack
compiler theorem. This could keep the target machinery unchanged.
An outstanding question is how the child receives a fresh variable
when the target context grows beneath a binder. The source observation
on exhaustion, choice of representations and library boundary are
open. No primitive may evaluate the whole source.

A draw returned twice must differ from two draws even on 00 by
remaining tape. Include short inputs, nesting, open terms and an
arbitrary saved stack. Compare the off-diagonal frequencies with
the repository's probability example. Two authors will later
attempt an independently selected extension after a freeze. Leave
the choice and hidden tests to that future trial.

Inspect commit 026e3073bd6642c3784ec2844a00221d2434e44a,
especially experiments/expressions/scope/words.forms,
Examples/ScopeLibrary.lean, Applications/Resources/FirstOrderSharing.lean,
Applications/Stack/Machine.lean and Examples/ProbabilityCorrelation.lean.
The early project interface in #1107 and the variant client from
#1104 are still private drafts at assessment time. Account for the
limits of that evidence.

* Contract. Identify sufficient semantic invariants, including the
  distinction between duplication of a result and reevaluation.
* Author experience. Trace both author routes to find the first
  operation or proof with a material host cost.
* Alternatives. Compare different representations of binding and
  effectful operations. Test what the proposed interface commits to.

These separate meaning, feasibility and the risk of specializing the
language prematurely. Read-only local inspection and paper arguments
only. Write separate reports contract.md, author.md and alternatives.md.
