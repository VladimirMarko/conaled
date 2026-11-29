# Equational extensions of a fixed Lawvere theory

[EquationalExtensions.lean](../../SquareKit/Lawvere/EquationalExtensions.lean)
constructs the complete lattice `Operations.Extension O` for a fixed finitary
clone `O`. The existing `Operations.theory` construction identifies its contexts
with finite powers of one generator. For a nonskeletal Lawvere theory `T`, use
`T.operations`; `T.skeletonEquivalence` supplies the existing categorical
comparison. No presentation of `O` or decision procedure for equality is needed.

An extension consists of an equivalence relation on each finite-arity operation
sort, closed under simultaneous substitution in both the operation and its
arguments. These primitive closure laws imply the quotient construction and
completeness; neither conclusion is a record field. This extends the existing
presentation semantics: `Presentation.operations` can be used directly as `O`,
so equations already proved in a presentation remain equal before adding any
new equations.

## Closed equations and quotient theories

`Equations O` is a raw family of binary relations. `Extension.closure` intersects
all closed extensions containing that family. `closure_le` proves its leastness,
and `sSup_eq_closure` describes arbitrary joins as closure of the union. Meets
are intersections. The bottom is equality, not an empty raw equation family;
the top identifies all operations of each arity.

`quotient` forms an actual quotient of every operation sort. Substitution is
proved independent of representatives, including simultaneous substitution of
zero arguments. `projection` is a clone map whose kernel is exactly the chosen
extension. Its `theoryProjection` preserves finite products and the generator
through the existing `Operations.Map.theoryHom` construction. `lift`,
`projection_lift` and `lift_unique` give the strict universal property for maps
of clones. `categoricalLift`, `categoricalFactorization` and
`categoricalUnique` express descent to a nonskeletal target through the existing
finite-power normalization; uniqueness there is a natural isomorphism, with the
factorization condition stated on normalized operation maps.

## Models, morphisms and completeness

[EquationalModels.lean](../../SquareKit/Lawvere/EquationalModels.lean) defines
satisfaction by evaluation of every related pair on every tuple. `descend`
constructs an algebra of the quotient from a satisfying original algebra.
`algebraEquivalence` includes all homomorphisms, and `modelEquivalence` uses
actual `Model.restrict` along the quotient projection. Its target is the full
subcategory of original Set models satisfying the equations on their recovered
generator algebra. Thus it imposes no new condition on natural transformations.
Full faithfulness is proved by lifting tuples of quotient operations to
representatives; essential surjectivity uses the existing model recovery
isomorphism. The constructions reuse #614/#615 presentation and restriction
interfaces and #623 quotient algebras.

The finite free algebra on `n` generators has carrier `O.Op n` and evaluation
by substitution. `freeLift` and `freeLift_unique` prove its universal property.
Every extension induces a congruence on this algebra, and `freeQuotient` uses
the existing algebra quotient construction. It satisfies the extension.
Evaluating at its generic tuple distinguishes exactly the pairs outside the
extension (`freeQuotient_separates`). `complete` and `complete_models` therefore
prove completeness using constructed models, without assuming semantic
completeness or the desired correspondence.

`modelClassOrderIso` is an order isomorphism from closed extensions to the
order dual of equational subclasses of the original Set models. Classes are
sets of models, rather than lists of presentations or chosen quotient objects.
`equationalClass_iff_raw` proves that these are precisely the classes definable
by arbitrary raw equation families. `le_iff_models` reflects as well as preserves
the reversal of inclusion; this uses completeness. `models_sSup` says that the
models of a join are the intersection of the participating model classes.

## Universe and empty-carrier conventions

For `O : Operations.{u}`, quotient operations and finite free carriers are in
`Type u`. Restriction, descent, satisfaction and the model-category equivalence
work with carriers in any `Type w`. The order correspondence is explicitly
about models in `Type u`; their collection and its subsets live in the
corresponding larger universe. This convention includes the separating finite
free quotients. No claim is made that restricting to a smaller carrier universe
retains completeness. The code does not impose finite carriers or a size bound
within `Type u`.

Empty carriers are permitted. A theory without constants can have an empty
model; the unary example checks that it satisfies every extension. A nullary
operation supplies an element and therefore prevents an empty model. Zero-arity
equations are evaluated at the unique empty tuple, not omitted. The two-constant
example checks a nonvacuous zero-arity separation through the free quotient;
the group example checks the constant in its zero-generator quotient.

## Checked clients and scope

[Examples/EquationalExtensions.lean](../../Examples/EquationalExtensions.lean)
adds commutativity to the existing group-word clone. A native group satisfies
this extension exactly when its multiplication commutes. Every native
commutative group yields a model of the quotient theory; the three-point
permutation group is rejected. `Groups.models_strict` proves strict inclusion
of model classes, and the category equivalence retains their morphisms.

The unary clone consists of an iteration count and a selected variable. The
extensions `f² = id` and `f³ = id` jointly imply `f = id`. The two-cycle and
three-cycle show that neither extension alone proves this identity. Consequently
the closed join contains an equation absent from the raw union.
`Unary.models_strict` also proves that their join has strictly fewer models than
the period-two extension. These proofs consume the general closure,
satisfaction, completeness and model-class interfaces.

This lattice holds the original operations and their arities fixed and varies
which equations are imposed. It is not the category of all Lawvere theories or
all interpretations. Coproducts combine theories and their operations; tensors
add interaction equations between two operation systems. Those constructions
remain in the existing sums and tensors modules. The fixed-theory extension
lattice does not require lattice-as-object or general adjunction developments
from #619 or #617.
