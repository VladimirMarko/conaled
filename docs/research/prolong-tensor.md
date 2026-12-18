# When does a balanced product survive two prolongations?

[Study #1448](https://github.com/VladimirMarko/conaled/issues/1448).
For groupoids in ordinary sheaves on the smooth open site, the
answer is positive for the total spaces of the principal bundles
and bibundles considered here. The decisive property of this site
is that a cover still gives local lifts after adjoining two independent
dual parameters. A pullback comparison by itself would only identify
the pairs before taking the quotient.

## Test the quotient against arbitrary sheaves

Write T here for **two** applications of dualSheaf and D U for the
resulting stage. In [ProlongTensor](../../Applications/Orbifolds/ProlongTensor.lean)
take a principal H-bundle P on X and a principal K-bundle Q on the
objects of H with commuting left H-action. A bibundle in the first
slot is a special case.

* At U use the objects, arrows and actions at D U. Restrict along
  the twice prolonged stage map. The groupoid and action equations
  are those at D U. The maps `rightAct` and `leftAct` act on total
  spaces, with `right_pair` and `left_pair` computing their values.
  For biprincipal inputs `both` gives local surjectivity of both
  prolonged anchors by the [smooth cover calculation](../../Applications/Orbifolds/AtlasProbe.lean).
* `matched` and `matched_restrict` identify the prolonged source
  with pairs satisfying the middle anchor equation. `Balanced`
  allows the middle arrow to act on either side. Importantly,
  the receiving sheaf Y may be arbitrary. `IsTensor` requires
  unique descent of every such map to Y.
* `descends` compares two pairs with the same image. Equality
  fixes the outer anchors. Principality supplies the unique middle
  connector, and the kernel calculation says it carries the other
  entry to its mate. Balance then forces equal values in Y.
  Local surjectivity of the prolonged quotient makes it an
  effective epimorphism, so this kernel calculation gives
  existence as well as uniqueness in `preserved`.

Consequently `comparison` is an isomorphism from **any** realization
of this balanced tensor to T of the original tensor. The direction
on pairs is fixed by `comparison_pair`. The inverse uses descent.
`anchors` computes both endpoints. The connector map into the identity
bibundle supplies another quotient for a bibundle and its opposite
by `opposite_tensor`.

## Changes of parameter and presentation

`parameter` restricts the pair equation. `natural` extends the square
for maps acting correctly on pairs to the whole quotient by uniqueness.
`map_restrict` checks the base change square for maps of principal
inputs. Reading a map from Y to T of a total space gives a map out
of the product of two infinitesimal lines with Y. `evaluate_comparison`
takes a pair to its original balanced class on that product.
`evaluate_arrow` works for any section of the resulting total space,
including one without a chosen pair.

Here is the corresponding bundle comparison. Fix a map x from Y
to T X. Evaluating x gives a map r from D × D × Y to X, with D
here denoting the infinitesimal line. By currying and the pullback
square for the total space, `evaluateSections` identifies sections
of T P over x with sections of the principal bundle r*P.
`evaluateSections_anchor` checks the other anchor.
`evaluateSections_map` identifies postcomposition with the map of
pulled-back bundles. The equivariant isomorphism `evaluatedTensor`
compares (r*P) ⊗ Q with r*(P ⊗ Q). Its naturality for both inputs
gives `evaluatedTensor_map`. Starting with a section on the first
side, tensoring the pulled-back maps and crossing the isomorphism
gives the same section as evaluating the prolonged tensor map.
The isomorphism supplies such a starting section for every section
on the second side. The reverse atlas example uses this isomorphism
in `reverseEvaluation`.

Both unitors and the associator come from the existing principal tensor via
the functor `totals`. The computations `unit_pair`, `leftUnit_pair` and `associate_point`
check them on representatives. For a biprincipal B, `cancel` reassociates,
evaluates B against its opposite and applies the unitor. This recovers
the prolonged total space of every original principal input.

The [client](../../Examples/ProlongTensor.lean) starts with the trivial
action of the cyclic group of order four on the clutching base.
The identity chart and the chart of a nontrivial torsor give different
presentations. The forward map recovers an atlas refinement.
For a refinement and fixed endpoints, `labels` identifies its
regular fibre with the locally constant labels carrying the source
to the target. `bridgeFiber` compares the fibre of the
[refinement formed after prolongation](../../Applications/Orbifolds/AtlasBibundle.lean)
with that of the original refinement at the double stage.
`bridgeFiber_label` computes the comparison by pulling the label
along both dual inclusions. Rigidity of locally constant labels
supplies the inverse. `forwardFiber` checks the endpoints for this
example. This is a fibre comparison, without an additional
pseudonatural equivalence of stacks.

The opposite cannot come from a reverse map over the base, even after
prolongation. Such a map would restrict at zero to a section of the
torsor. The quarter turn and identity still give distinct loops
at the same point. In `survives` their labels define elements
of the identity bibundle over equal endpoints, and the comparison
into the prolonged tensor distinguishes those elements.

There is a stronger obstruction than the absence of a reverse chart
map. For the opposite followed by its inverse, the diagonal family
of identities has local pair representatives by `local_pairs`.
A global pair would project to a section of the opposite bibundle.
Its other anchor would split the torsor cover because the action
on the base is trivial. `no_pair` rules this out.

## Decision for #743

Use this comparison for ordinary smooth sheaves with these principal
inputs. Its two ingredients are a site-specific cover theorem and a
groupoid connector. The calculation transports the actions sectionwise
and compares their balanced total spaces. [Thick descent](thick-descent.md)
now classifies bundles for the twice prolonged groupoid by bundles
on the thick parameter. Higher stacks and existence of smooth geometric
presentations of proper étale groupoids remain separate questions.
