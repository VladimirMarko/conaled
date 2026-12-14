# Author assessment

Keep the checked constructors and make stability a question an author can
ask after assembling a substitution. Even an unstable map transports proofs,
and individual requests can survive. In `Examples/NativeBitMergeCases.lean`,
`rival` changes answer under `collapsePayload`, `other` changes only after
the next merge, and `exactBeta` retains its proof. Keep the #996 name route
and compare forms and answers there using `as_rename`, `Query.map_form` and
`Query.exact_check`. A caller with just a positive proof and typed arguments
already has `Query.specialize`.

## What should the author write?

Supply the telescope in order, one checked image per replaced slot, and the
request including its requested type. Offer identity, extension by one image,
lifting over a fresh binder, and composition. Generate the slot roles and
finite enumeration while extending the telescope. Keep this construction
history for the fragment. An arbitrary `Frame` provides fitting assignments
but gives the caller no such enumeration or classification.

`collapsePayload` currently asks the caller for a nested variable address,
a conversion proof and an environment equation. For a payload image compare
its key with the substituted binder key using `Query.matchWord`. Report the
slot and both words on failure, separately from rejection of a valid request.
On agreement use `Key.join`, `congrB`, `convertTerm` and `convertLaw` to
give the item the required raw key while keeping its raw payload and origin.
Generate components via `TypedSubstitution.extendSource` and `lift`
(`SquareKit/DependentTypedSubstitution.lean`). This adds a conversion case
to the generated fragment. It should remain available after composition.
The library owes closure and the normalization proofs once per constructor.

## Two tests on one client

Start with `x : N, a : B(x)`. In `y : N, b : B(s y)` put
`k = fst (s y, b)` and send `x ↦ k, a ↦ t y`.

* Ask for `snd (x,a) = a` at `B(fst (x,a))`. The exact target contains
  `(k,t y)` twice. Simply rebuilding from `Item.chosen y` gives `(s y,t y)`
  because `Item.pair` uses the item's own key (`Examples/NativeBitItems.lean`).
  Both checks pass. Compare the actual form with `Form.subst` and certify it.
  As a malformed substitution control, replace `t y` by `t (d y)`.
* Next send `y ↦ d w, b ↦ t (d w)`. This identifies `b` and `t y` at
  `B(s y)`. Yet the composite preserves every generated source answer.
  Appending the fixed inner word `s(d w)` is injective on unary words,
  and the sole independent payload at `x` had no declaration rival there.
  Test the composite images directly. Conjoining the two stability flags
  would discard this use. Also check that `a : B(s x)` stays rejected
  and compare sequential and composite forms via `Form.subst_comp`.

These predictions are paper arguments from the inspected definitions at
`185462c7`. I ran no Lean or author trial. I saw the shared brief and prior
coordination messages, with no other assessments or prior work on this
design. The proposal concerns generated requests only. General conversion
and extension admission remain separate questions for #288.
