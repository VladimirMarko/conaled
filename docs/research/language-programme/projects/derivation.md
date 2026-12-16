# When can a model equation be replayed?

For the existing typed compiler, a theory has a complete proof calculus
for open equations **exactly when** it can prove two kinds of equations.

* An arbitrary variable of unit type equals the unit term.
* An arbitrary variable of product type equals the pair of its projections,
  for each pair of types.

Use [`Cartesian.criterion`](../../../../SquareKit/FirstOrderCompleteness.lean)
to test that condition mathematically. If it is unavailable, [`plus`](../../../../SquareKit/FirstOrderCartesian.lean)
adjoins these laws at distinct indices. Original labels inject on the left.
Each extra law has just one variable. Substitution produces arbitrary
instances, including under additional assumptions. This keeps the nine
rules of [the calculus](../../../../SquareKit/FirstOrderEquations.lean)
and their proof trees unchanged. Existing proofs remain valid in their
original theory.

## What the claim means

Fix small primitives indexed by source and target types and a small
indexed family of typed equations A. Validity quantifies over all small
carriers, implementations satisfying A and environments in the given
context. The carrier may be empty. Values at unit and products have their
usual meanings. For every equation e, `complete` identifies validity
with `Nonempty (Proof (plus A) e)`. No bounds on term size, finite model
hypothesis or decision procedure enter the theorem.

Here is why the two additions are needed. With no primitives, allow two
values of unit, interpreting its constructor by false. Interpret products
as ordinary pairs with a unique tag. All product expansions hold, yet
the unit variable can take true. In the second test unit is a singleton.
Attach a Boolean tag to every product and have pairing set it to false.
Projecting both components of a pair tagged true and rebuilding loses
the tag. A variable at base × base suffices, even with singleton base.
The [auxiliary semantics](../../../../Examples/EquationSelection.lean)
satisfies substitution, let and every rule of the original proof system.
These are counterexamples to derivability. The intended compiler models
still validate both equations. Necessity is relative to each family as
a whole. Other axioms can already imply a structural law.

## From substitution to completeness

Take base-valued terms in a fixed context Γ modulo existence of a
completed proof. For a product, expose the components recursively,
and for unit forget the term. Rebuilding a term from this view has a
selected proof by structural expansion and congruence. In particular,
equality of all the quotient leaves gives existence of a proof of the
original equation. Finite product induction collects the needed proofs
inside a proposition.

The [relative model](../relative/README.md) already provides a way to
descend an operation through a tuple of quotient maps. Apply it to the
operation that assembles its input, applies the primitive and exposes
the result. Congruence ensures independence of representatives.
Every value in every sort of this model is represented. Induction on
the variable list therefore represents any given environment by a
substitution into Γ. No default element is needed for an empty carrier.

`compute` says evaluation in such an environment gives the class of
the substituted term. In the let case first use the existing beta rule,
then compose the lifted substitution with a single argument. Cancellation
of weakening leaves exactly an extended environment. This proves the
axioms in **all** environments by instantiation. Evaluating an arbitrary
validity at the identity substitution finishes the argument.

`setoid_eq` identifies the relation with semantic agreement, and
`compareClasses` fixes representatives and preserves each primitive.
To return to an unextended theory, `replay` needs mere existence of
replacement proofs for the labels actually used. It combines premises
one rule at a time. This proves sufficiency in the criterion without
choosing an infinite family of trees.

## Which proof?

For an interpretation, `restricts_iff` identifies validity of the
translated axioms in the target models with pointwise existence of
completed target proofs. Given selected proofs for the original indices,
`images` supplies the structural leaves and `Equation.lift` transports
whole trees.

[Selection](../../../../Examples/EquationSelection.lean) tests identity
translation with two target indices for the same equation between two
base variables. Transport followed by recovery can record either singleton
trace. Proof irrelevance prevents a function of semantic evidence alone
from recovering both choices.

Even selecting *some* tree uniformly for this one equation, allowing
all small index types I for identical copies, gives choice from every
nonempty small type. Any returned proof must mention an original leaf.
Otherwise replay over structural laws alone would force two arbitrary
Booleans to coincide. Read the first such index from the trace. Conversely
a supplied choice function selects trees from completeness. Lean checks
both reductions without assuming classical choice. This does not rule out
search for particular presentations or imply that choice implements
executable search.

Lean’s `#print axioms` reports `propext` and `Quot.sound` for `complete`,
`criterion`, `compare_preserves`, `restricts_iff`, `Loose.chooseSmall` and
`Loose.viaChoice` in the `FirstOrderCompiler.Equation.Cartesian` namespace.
The last function takes the selection principle as an explicit argument.

## Two small certificates

The following comparisons use only original leaves. Run
`bash experiments/expressions/derivation/replay.sh` for both generated
projects. These remain separate since their comparison modules export
overlapping names. Lean checks the trees against the actual recipe
endpoints, then evaluates their label traces.

| Comparison | Selected proof tree | Printed evidence |
| --- | --- | --- |
| [Extracted triple and manual triple](../../../../experiments/expressions/derivation/Triple.lean) | Associativity, substitution of the seed for all three inputs, replacement under body and blue. Three rules. | `[true]` selects associativity. |
| [Long and recovered turn](../../../../experiments/expressions/derivation/Turn.lean) | Involution, replacement under body and join beside a tag of the outer seed. Two rules. | `1` counts the single Unit label. |

The first proof relates two triples that already omit the trailing point.
The earlier demand still needs right identity. The second transports
a single equation through a context, whereas [extension and decoding](../restore/README.md)
produce an implementation for a family of requests. A certificate
alone would require someone else to provide both endpoints.

[`exchange`](../../../../experiments/expressions/derivation/LiftRecipe.lean)
uses the selected evidence to replace an installed recipe in the compiled
stack program, for every author term and saved tail, given the laws at
each body. The checked instances use word concatenation with tagging
and with reversal respectively. `certified_capture` recovers the ordered
nested result. The counts measure rule nodes, excluding term arguments,
substitution traversal, kernel conversion and the common library. They
establish no bound on compilation time or executed stack instructions.

Prefer explicit certificates for small local edits. Keep representation
and quotation for discovering endpoints, and the general theorem for
reasoning about existence and the assumptions of a proof calculus.
