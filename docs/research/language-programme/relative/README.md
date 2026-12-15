# Recovering operations under equations

A user defines a new binder by specifying its action on a seed and a
body. Suppose the target has a binary operation ·, a point e and a unary
tag. Require the handler to return a common value of

* body(tag(((s · s) · s) · e))
* body(tag(s · (s · s))).

The [author](../../../../experiments/expressions/relative/laws.forms)
specifies associativity and right identity and proves the agreement.
Right projection with point false and seed true makes the two expressions
differ, even with left identity. A three-element control keeps a two-sided
unit and breaks associativity. Both use identity tag and body. Either
formula makes sense alone on arbitrary targets. The **joint** requirement
needs the equations.

In the [#1043 experiment](../capability/README.md) the compiler asks how
the handler acts on syntax. This time raw syntax cannot promise even
`x · e = x`. There are two different ways to proceed.

* To characterize what can be implemented, run the request on terms
  modulo agreement in all models of the equations. This always gives
  the semantic class of a solution when the request preserves maps.
* To obtain executable code, provide a representation that quotes
  values back to terms, or supply code with a proof. This example does
  both. Even when the representation can compute code, it need not make
  that code canonical.

## What preservation buys

[FirstOrderRelative](../../../../SquareKit/FirstOrderRelative.lean) uses
the existing compiler types and [equational models](../../../../SquareKit/FirstOrderEvidence.lean).
Primitive families have type `Ty → Ty → Type`, the equation index and all
carriers live in `Type`, and models and requests live in `Type 1`.
A request at types a and b supplies a function from inputs of type a to
outputs of type b at **each lawful model**. Uniformity says it commutes
with every map preserving the primitives, lifted over product and unit.
There is no requirement to run on a model violating the equations.

For every context, quotient base-valued terms by equal evaluation in all
small lawful models and environments. Quantifying over models in a
proposition keeps the quotient small. The following steps matter for
typed operations.

1. Lift functions through tuples of classes by currying. `descend`
   requires that changing representatives does not change the output.
   Products are finite. Surjectivity of the component maps suffices
   to compare the lifted functions on all inputs.
2. Evaluation descends through agreement. These evaluations jointly
   distinguish classes, also at products. They show primitive operations
   respect agreement. Apply `descend` to form the quotient operations.
3. Every descended evaluation preserves those operations. Thus the
   two terms in any axiom, at any environment in the quotient, agree
   under all evaluations. Joint separation proves `free_lawful`.
   `run_generators` and `run_unique` verify the free model property.
4. Evaluate the request on this model in the single input context.
   `recoverClass_sound` transports that result to every model. `representable`
   gives the equivalence between uniformity and existence in Prop of an
   implementing term. `class_eq` identifies exactly the implementing
   terms. No proof of completeness for an equational calculus is needed.

The proof for one request uses `propext` and `Quot.sound`. To build one
interpretation from arbitrarily many pointwise existences, `family_iff`
uses classical choice. With a supplied representative for each primitive,
`implement` constructs the interpretation directly. Composition preserves
the agreement by `compose_implements` when the next translation pulls
lawful models back to lawful ones. The old substitution and composition
operations are unchanged. To transport a **selected proof tree**, the
[existing proof interface](../../../../SquareKit/FirstOrderEquations.lean)
still asks for derivations of axiom images.

## Why a general selector is costly

[RepresentativeSelection](../../../../Examples/RepresentativeSelection.lean)
uses two constants. Given an arbitrary proposition p, index the equation
identifying them by proofs of p. Each constant gives a uniform request.
Every uniform request of this shape has some implementing code.

Suppose one function chose correct syntax given just p, the request and
its preservation proof. Compare the two selected terms by evaluating them
in raw Bool, with distinct constants. If p holds, the requests are equal
as functions on lawful models and the selected terms must agree.
Conversely, Bool modulo equality or p is always a lawful model. Agreement
in raw Bool implies agreement in this quotient by preservation, hence p.
The Boolean comparison would decide p. `decides` proves this implication
without choice.

This concerns extensional, uniform selection across **all** such indexed
theories. It leaves open a compiler taking concrete source syntax, an
algorithm for a specific theory, or a semantics with a noncomputable
choice operation. It gives no decision procedure by itself.

## A working compiler path

The [executable construction](../../../../experiments/expressions/relative/Normalize.lean)
uses a carrier with an optional first atom and a list of subsequent atoms.
An atom can hold arbitrary raw recipe syntax. An absent first atom stands
for the point. Multiply by appending the second sequence to the first,
omitting the second head if absent. Keep the first head even when absent.
For instance, e · x keeps a leading point because only right identity was
promised. Quotation folds to the left. A body or tag call wraps the quoted
argument in one new atom.

Reading the quotation in an arbitrary admitted model preserves all these
operations. The handler's preservation law along this reading proves
the extracted term correct. The explicit [handwritten alternative](../../../../experiments/expressions/relative/Install.lean)
uses a right-associated triple. The automatic route produces a
left-associated one. Both omit the trailing point. They differ as terms
and [agree in the semantic quotient](../../../../experiments/expressions/relative/Compare.lean).
Arbitrary atoms can hide further joins. No unique normal form is claimed.

Lower a chosen recipe through the existing unrestricted handler interface.
Its syntax supplies the preservation law even on raw code. The agreement
with the requested operation is used only at the lawful installation.
This keeps the [compiler and stack theorem](../../../../experiments/expressions/capability/Lower.lean)
available for arbitrary bodies and saved tails. On the authored nested
`capture`, the second argument contributes three copies and a blue marker,
then the first contributes three copies and a blue marker. With red 0 and
blue 1, inputs [0], [] yield 10001 and the swap yields 00011.

The author supplies the equations and agreement proof in ordinary forms.
The library still supplies Lean proofs of preservation, the executable
representation, comparison with the typed equation model and compilation.
The adapter supplies the nullary value explicitly. The current `noCases`
eliminates into `Type 1`, which failed for the small carrier in this trial.
The two routes share the authored `localAction` and a single handler preservation proof in `Arity.lean`.
The example changes neither the core nor the law-free route.

[Author recovery](../rules.md) moves the agreement argument into the
author library and compares two levels of empty elimination.

## Finiteness changes the result

[FinitePower](../../../../Examples/FinitePower.lean) considers the same
point and binary operation with **both** unit laws. At each finite monoid
with an enumeration, raise the argument to the factorial of the carrier
size. This is the unique idempotent among its positive powers. Every
[monoid homomorphism](../../../../SquareKit/FiniteMonoidPower.lean) preserves that property.
The enumeration supplies a size
for computation without requiring the map to preserve an enumeration.

No single typed term works on all those models. Evaluate the proposed
term at 1 under addition with point 0 on natural numbers. Say it yields n.
The map clipping at n + 1 preserves the point and multiplication into
finite capped addition. By preservation of the term, evaluating in that
finite model yields n. The idempotent power there gives n + 1.
The infinite test evaluates only the proposed term. No extension of the
finite request to infinite carriers is assumed. This also illustrates why
[finite separation of terms](../finite.md) alone cannot recover a term
from an arbitrary natural family of operations. The finite-power proof
uses mathlib's classical finite machinery. The implementation itself
uses the supplied cardinality.

## Assessment

All three [design challenge](brief.md) perspectives completed independently.

* The [models assessment](models.md) proposed the quotient and the
  selector test. Both now have checked proofs. Use the quotient to state
  what can be implemented, with a separate operation for selecting code.
* The [author assessment](author.md) found that a representation admitting
  quotation suffices. We retained its one-sided example and proved that
  its output and the explicit formula have the same class. Building a
  canonical normalizer is optional for this use.
* The [limits assessment](limits.md) motivated the finite-power test.
  We proved the obstruction for point and join in Lean. Its stronger
  proposal for recognizing positive cases by bounded words with nested
  unary operations remains a paper argument.

Prioritize a finite test that returns a term with independently checked
evidence when the bound suffices. A single overflow would leave the
question open. Separately, move the reusable agreement and preservation
steps to the author library and test another signature. Compare resulting
code cost under #1046. The present result justifies no general rule about
which representative is cheaper.

## Replay

Run `bash experiments/expressions/relative/replay.sh` in the project
shell from the repository root. It builds the integrated examples, emits
the concatenated author project, checks the ordinary independent replay
and uses the previous source checker on the installed declarations.
The positive check matched 162 entries. Replacing the requested long
expression by the short one in the comparison input fails at `request`
even though the author proves equality under the laws. This control
exercises structural correspondence. It does not refute the equality.
The replay checks both nested outputs. The theorems retain arbitrary
words and stack tails. The source checker still trusts capture and
the association with the loaded modules.
