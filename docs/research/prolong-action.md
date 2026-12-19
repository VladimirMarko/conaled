# A representative for the transported action

[Thick descent](thick-descent.md) gives a way to act on a bundle for
the twice prolonged groupoid. Move to the thick parameter, tensor there
and take the inverse comparison. What represents this operation on the
original parameter?

The answer on the smooth open site is the bibundle obtained by evaluating
the total sheaf and **both** actions at the two dual stages. The action
can be computed without finding global representatives of balanced pairs.

## Why the construction works

Write T for twice prolonging and H for product with two infinitesimal
lines. Write E for the equivalence from bundles for TG over X to bundles
for G over HX. Its definition uses extension from regular bundles, so
looking through the definition of E does not compute its action on an
arbitrary family.

1. [Section actions](../../Applications/Orbifolds/ProlongAction.lean).
   Objects at U for TG are objects at the double stage for G.
   The arrow identification involves representable parameters.
   `lower_map` and `lower_restrict` prove functoriality of the
   identification. This supplies identity, multiplication and restriction
   for the new right and left actions. Division transports by the arrow
   bijection. Local surjectivity uses preservation of covers proved in
   [the balanced product calculation](../../Applications/Orbifolds/ProlongTensor.lean).
   For a biprincipal input this works on both sides.
2. For P over X and a bibundle B, take the prolonged quotient map on
   pairs. `balanced` gives descent, `on_pair` computes the resulting map,
   and `compareTensor` proves equivariance by passing to a cover where P
   has a point. This gives an isomorphism from TP tensor TB to T of
   P tensor B since maps between principal bundles are invertible.
   `tensor_natural` varies both inputs at once.
3. [Recognition](../../Applications/Orbifolds/ProlongRegular.lean).
   Pull the prolonged bundle back along the universal parameter
   X → T(HX) corresponding to the identity on HX. The resulting functor
   R commutes with restriction by naturality of that parameter.
   `regular_change` compares the actual arrows of regular bundles and
   `regular_functor` recovers the whole unit functor. The strict
   naturality comparisons are induced by equalities. That hypothesis
   lets `rigidIso` assemble the component equalities into a modification.
   Full faithfulness of restriction along the local generators then
   identifies R with the chosen inverse of E, via `unique`.
4. [Comparison](../../Applications/Orbifolds/ProlongComparison.lean).
   Tensor base change along the universal parameter and step 2 give
   R(V) tensor TB ≅ R(V tensor B). The commuting-square calculation
   `compatible` allows arbitrary compatible maps to the prolonged bases.
   `realized_base` specializes it to the universal parameters. This
   separates the base-change argument from the choice of stack inverse.

At a fixed parameter `represents` is natural in principal inputs and
`represents_map` proves compatibility with bibundle maps. At stack level,
`squareIso` packages the commuting square as an invertible modification
using equality-induced base changes on two sides. Whiskering it gives
`representedStack`. The theorem `at_parameter` checks that this
modification evaluates to the very same comparison map on each bundle.
Both constructions use the original inverse modification `recoverThin`.
The equivalence constructor can adjust its unit to enforce triangle
identities, so using its adjusted unit at only one of these steps would
require a further comparison.

## What the constraints compare

[ProlongCoherence](../../Applications/Orbifolds/ProlongCoherence.lean)
works at the level of actions. `one` uses the ordinary tensor unitor.
`cancelVia` uses a specified left principality proof to cancel against
the prolongation of the opposite. `cancelOpposite` checks the reverse
order using the compositor and the prolonged opposite evaluation. The map `move` evaluates a single
tensor step. `move_compositor` checks that evaluating the binary
comparison yields the two evaluations followed by the ordinary
associator. For a triple, `action_pentagon` compares the two iterated binary
comparisons including the image of the bibundle associator. Faithful
evaluation at the thick parameter reduces their equality by naturality
and `move_compositor` to the principal pentagon.
This checks the transported constraints. It does not construct a
separate monoidal structure on the category of total spaces.

## A test without global pairs

The [clutching example](../../Examples/ProlongAction.lean) uses the
reverse atlas bibundle and the opposite supplied by left principality.
A global representative for the diagonal would split the clutching
torsor. `representatives` rules it out even on the prolonged input.
Nevertheless the display of the balanced comparison carries the
quarter-turn and identity to distinct sections of the transported
bundle (`visible`). Such a distinction can be lost on orbit sets.

These claims concern sheaves of sets, their internal groupoids and
stacks of principal bundles. Smooth manifold realization and
higher groupoid descent need their own comparisons.
