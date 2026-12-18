# Classifying one entailment

A [model](../../SquareKit/Internal/EntailmentModel.lean) consists of two
subterminals P and Q and a map P → Q. A model map is a commuting square
of actual maps over the terminal object. This makes the model category
thin, while still allowing a map with no inverse.

For a base B with finite limits and a strict initial object, take the
category of composable pairs in B. Project to B by the geometric morphism
whose inverse image forms the constant chain. Read a chain from left to
right. The generic P has values 0, 0, 1 and the generic Q has values 0, 1, 1,
up to the canonical initial and terminal comparisons. This explains why
the middle point satisfies Q alone.

[`Entailment.classifier`](../../SquareKit/Internal/EntailmentClassifier.lean)
is an equivalence over every fixed geometric base leg from sheaves of
types on a represented site. The site may have object universe u and arrow
universe v. Sections are in max u v, as in the
[one-proposition theorem](../../SquareKit/SierpinskiClassifier.lean).
A lift includes its specified isomorphism over the base. Its morphisms
are inverse-image transformations compatible with that isomorphism.

## Proof

1. [Classify two independent propositions](../../SquareKit/Internal/SquareClassifier.lean)
   by a square. First classify Q over the base, then P over the resulting
   lift. The varying-base cone construction lifts an inclusion of P along
   the transformation already obtained from an inclusion of Q. Applying
   the one-proposition uniqueness theorem twice proves uniqueness over the
   fixed base.
2. [Read the top and right edges](../../SquareKit/Internal/ChainGeometry.lean).
   This functor has adjoints filling the omitted corner by the first and
   last vertex. The first filling is also left exact by componentwise
   limits. Reading after filling is the identity. This gives a retraction
   with geometric morphisms in both directions.
3. Extend a chain lift to a square lift. A compatible pair of inclusions
   now yields a square transformation. Restrict it back using the first
   filling. Naturality at the counit verifies the original base comparison.
   The retraction also detects equality of transformations.
4. To realize an entailment, restrict the square built in step 1. The
   counit fixes the diagonal Q. For P use the existing
   [boundary product](../../SquareKit/Internal/ArrowPresentation.lean)
   of the outer generic proposition and the diagonal Q. The entailment
   gives a second projection from P. The resulting map into the product
   supplies the inverse to the counit on P, by subterminality.

The corner choice and this last product argument use the order P ≤ Q.
They give no classification theorem for arbitrary geometric theories.

## Comparisons

[`genericComparison`](../../SquareKit/Internal/EntailmentChange.lean)
identifies evaluation with inverse image of the generic pair.
`premiseComparison` and `conclusionComparison` recover each one-proposition
evaluation. Both the diagonal and adjoining true recover the original
one-proposition lift. Source substitution acts on both monos. The identity
and composition equations include the rebase maps for the unit and the
associator.

[Checked points](../../Examples/EntailmentClassifier.lean) distinguish
the three truth assignments, rule out the fourth and retain an irreversible
transformation. For the sheaf test, a complement of the proposition
supported on U and W would have to hold on V. Restricting along W → V
would violate disjointness on W. Classification recovers that same
proposition with Q true.
