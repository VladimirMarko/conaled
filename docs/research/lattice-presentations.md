# Order, equation and Lawvere presentations of lattices

The [lattice bridge](../../SquareKit/Lawvere/LatticePresentation.lean) connects
Mathlib's `Lat`, models of six meet/join equations, algebras of their presented
operations, and finite-product-preserving models of their Lawvere theory.
The [checked clients](../../Examples/LatticePresentations.lean) use powersets,
the five-element diamond M₃, and a monotone map that fails meet preservation.

## Exact structures and recovery

`presentation` has two binary symbols and six equations: commutativity and
associativity of each operation, and the two absorption equations. Each equation
is written in a three-variable context; unused variables impose no additional
condition. Idempotence follows from these laws. There are no constants,
distributivity equations, bottom or top operations. Empty carriers are permitted.
This is the theory of lattices, not bounded or distributive lattices.

`equationModel A` interprets the symbols using an existing `Lattice A`.
Conversely, `Algebra.lattice` invokes Mathlib's `Lattice.mk'`, which derives the
partial order from the equations. Its order is exactly `join a b = b`.
`Algebra.le_iff_join` exposes that definition, and `orderRoundTrip` identifies the
recovered order with the original one. No second implementation of lattice laws
or new order hierarchy is introduced.

`equationEquivalence` is an actual categorical equivalence between Mathlib `Lat`
and the primitive equation models. Both directions keep the carrier and act on
the same underlying functions. `orderRoundTrip` and `equationRoundTrip` are its
natural object isomorphisms; this is not a claim of definitional equality between
all bundled structures. The second round trip preserves both primitive
operations exactly. `homEquiv` gives the direct equivalence between native
`LatticeHom` and equation-model homomorphisms, with identity and composition laws.
Both meet and join preservation are required.

`algebraEquivalence` and `modelEquivalence` compose this new bridge with the
existing presentation/algebra and algebra/model equivalences from
[Universal](../../SquareKit/Lawvere/Universal.lean) and
[Recovery](../../SquareKit/Lawvere/Recovery.lean). Consequently they cover all
operation homomorphisms and all model natural transformations, not just chosen
maps. Categorical models recover their carrier at the one-variable context;
their higher contexts are compared through the existing finite-power
isomorphisms. These round trips are natural isomorphisms, not literal equality of
arbitrary functor object types.

`action A` is the carrier-indexed interface. Its `action_join` and `action_meet`
laws recover the native operations. In the reverse direction, an existing
action supplies its bundled algebra; `presentation.equationModel` recovers the
primitive equation model, and `Algebra.lattice` recovers its order. The existing
equation/algebra equivalence proves recovery of every composite operation from
the primitive symbols. All carrier interfaces permit an arbitrary universe;
the finite symbol and equation types lie in `Type`.

## Checked applications and limits

`Algebra.join_le_iff` transfers the lattice join universal property to an equation
model with no supplied order. `powerset_union_le` uses that public theorem to
recover the usual union/subset criterion. Powerset inverse-image maps are native
lattice homomorphisms; their equational translations preserve composition in
the contravariant order dictated by inverse image.

The diamond has three distinct atoms, with join of distinct atoms equal to top
and meet equal to bottom. Its native lattice is checked from the six equations.
The clients recover its operations and incomparability, construct its categorical
model, and use the categorical equivalence's unit isomorphism to recover the
ordered lattice. A checked failure of distributivity rules out interpreting the
bridge as one only for distributive lattices.

`nonemptyMap : Set Bool →o Prop` is monotone. The disjoint singleton sets are
each nonempty while their meet is empty, so no lattice homomorphism has this
underlying function. Monotonicity alone cannot supply an equational or Lawvere
model morphism. The empty-carrier client checks the absence of hidden
inhabitance or nullary-operation assumptions.

## Caller obligations and a next representation theorem

Direct Mathlib clients keep their `Lattice A`, `LatticeHom A B` and native order
theorems. They need no terms or categorical structure. Entering the equation
presentation requires `equationModel A`; entering the carrier-indexed interface
requires `action A`. Primitive applications have explicit binary tuples
`Fin 2 → A`. An equation-only caller supplies the two operations and the six
equations, and gains the order construction and its theorems. A categorical
caller can use `modelEquivalence`; generic model recovery carries finite-power
comparisons, which direct lattice calculations do not need. These are proved
interchangeable interfaces, not evidence that categorical notation reduces the
work of every lattice calculation. Existing direct clients remain unchanged.

A bounded next result is the representation theorem for nonempty finite
distributive lattices: send an element to the downset of non-bottom
join-irreducibles below it, and recover an
element by the finite join of that downset. Prove an order/lattice isomorphism,
including the empty set of join-irreducibles for the one-element lattice. This
requires nonemptiness, finiteness and distributivity, none of which is assumed
by the present bridge. Bounds are derived for the nonempty finite lattice;
the empty lattice cannot be isomorphic to a downset lattice, which always
contains the empty downset. M₃ separates the distributivity requirement.
The representation theorem and any functorial duality
are not implemented by this bridge and remain future scope under #290.
