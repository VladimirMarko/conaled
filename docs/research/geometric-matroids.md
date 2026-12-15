# Geometric lattices and simple matroids

[The geometric-matroid API](../../Applications/Matroid/Geometric.lean) proves
both reconstruction directions using the closure constructor from
[#620](https://github.com/VladimirMarko/conaled/issues/620).

## From a lattice to a matroid

Supply a type `L` with `CompleteLattice L`, `Finite L`, `IsAtomistic L` and
`IsUpperModularLattice L`. These state the geometric axioms explicitly. The
complete lattice interface provides joins of sets; upper modularity is
Mathlib's upper semimodularity law: if `a ⊓ b` is covered by `a`, then `b` is
covered by `a ⊔ b`.

`Geometric.matroid L` has all atoms of `L` as its ground. The closure of a set
of atoms consists of the atoms below their join. Upper semimodularity proves
closure exchange: adjoining an atom not already below a join produces a cover.
Atomisticity proves that an element is recovered as the join of the atoms
below it. These are proved consequences of the supplied lattice axioms, not
assumed reconstruction fields.

`Geometric.flatsIso L` is an explicit order isomorphism from `L` to the flats
of the constructed matroid. It sends an element to its atoms-below subset;
its inverse takes the join. The matroid is simple: empty closure is empty,
and singleton closures are singletons. The one-element lattice, whose atom
set is empty, is included.

## From a matroid to its flats and back

`IsSimple M` states empty and singleton closure conditions on the actual ground.
The existing `Flat M` retains labelled subsets. This module proves that its
lattice is upper semimodular, that it is finite when `M` is finite, and that it
is atomistic for every matroid. Both order laws use the cover obtained by
adjoining a ground element outside a flat.

`Flat.groundEquivAtoms M` sends each element of `M.E` to its singleton flat,
viewed as an atom. The proof of bijectivity uses simplicity. `Flat.reconstruct`
identifies the geometric reconstruction with the ground restriction of `M`,
relabelled by this particular equivalence. This checks the mathematical
structure; a carrier bijection alone would not suffice.

`Flat.restore M` reverses that relabelling and embeds the ground subtype into
the original ambient type. `Flat.restore_eq M` proves equality with `M`.
Consequently ground membership, independence, circuits, closure and rank are
preserved on every ambient subset, including subsets containing outside
elements. The ambient complement is retained as outside the ground.

The round trips have different result types: the lattice round trip is an
order isomorphism, while the matroid round trip is equality after the specified
relabelling and embedding.

## Realizability without a finiteness bound

[ExchangeClosure](../../Applications/Matroid/Closure.lean) keeps the ground
and the exchange axioms. Its independent sets are the ground subsets in
which no element belongs to the closure of the others. For every ground
subset X and every independent I contained in X, require an independent
extension J of I that is maximal among independent subsets of X.
`ExchangeClosure.maximalExtension_iff` proves that this is necessary and
sufficient for a matroid with the specified ground and closure on **all**
ambient sets. Exchange supplies augmentation. A maximal independent subset
of the ground portion of a set spans it, which recovers the original closure.

[The infinite comparison](../../Applications/Matroid/InfiniteGeometry.lean)
applies this criterion to the atoms of a complete atomistic
upper-semimodular lattice. The following conditions are equivalent.

- Atom closure has maximal extension.
- The lattice is the flat order of a simple matroid.
- The lattice is the flat order of a matroid.

For sufficiency, `Geometric.ofMaximal` constructs the simple matroid on the
atoms. `Geometric.maximalIncidenceIso` realizes the lattice by the sets of
atoms below each element. Every specified identification with the flats of a
simple matroid lifts uniquely to the actual ground. For necessity,
`Geometric.exists_representatives` chooses one nonloop per atom in any
realization. The span of the chosen representatives is exactly the join of
the corresponding atoms. Pullback along the choice therefore recovers atom
closure independently of parallel multiplicities.

[The obstruction](../../Examples/InfiniteGeometry.lean) fixes every finite
subset of the natural numbers and closes every infinite subset to the whole
ground. Exchange holds because inserting a point into a finite set leaves
it finite, while every infinite set already spans. The independent sets are
precisely the finite sets, so none is maximal on the whole ground. The
closed sets form a complete atomistic lattice. Binary joins and meets are
union and intersection, so it is even distributive. If any matroid realized
this order, pulling back along representatives of the singleton atoms would
realize the impossible closure on the natural numbers. By contrast the
infinite circuit below satisfies maximal extension and fails finite character.

## Compact atoms and finitary matroids

[The finitary comparison](../../Applications/Matroid/FinitaryGeometry.lean)
keeps completeness, atomisticity and upper semimodularity. Under these
hypotheses, `Geometric.compact_atoms_iff_flats` shows that the order is the
flat lattice of a simple finitary matroid exactly when each atom is compact.
Mathlib's `IsCompactElement` has the finite subjoin criterion. If the element
lies below a join, it already lies below the join of a finite subfamily.
For an atom it suffices to check joins of atoms. Expand each member of the
family as a join of atoms below it, then collect finitely many members
covering the witnessing atoms.

[ExchangeClosure](../../Applications/Matroid/Closure.lean) separates exchange
from finite character. A dependence has a finite witness when the membership
of one element in the closure of the others does. This supplies compactness of
independence for `IndepMatroid.ofFinitary`. The resulting closure agrees on
every ambient subset. The finite presentation supplies the witness by
intersecting with the ground.

`Geometric.ofFiniteCharacter` uses this constructor on the atoms.
`incidenceIso` sends each element to the atoms below it and takes their join
in the reverse direction. On finite lattices the constructed matroid equals
`Geometric.matroid` by definition. For a simple finitary matroid,
`Flat.reconstruct_of_finiteCharacter` recovers its ground restriction via
the singleton-flat bijection. With another identification of its flats,
`Geometric.unique_incidence_lift` recovers the unique corresponding ground
isomorphism.

`Flat.finitary_iff_compact_atoms` detects finitarity for **every** matroid.
If the matroid is finitary, membership in the closure of a union of flats
uses finitely many labels and hence finitely many flats. Thus each singleton
span is compact. Conversely, write a span as a join of singleton spans.
For a nonloop in the span, compactness of its atom gives a finite witness.
A loop has the empty witness.

[The examples](../../Examples/FinitaryGeometry.lean) compute identity closure
on the atoms of the power set of the natural numbers and reconstruct the
nondistributive three-point line. For the obstruction, dualize the rank-one
matroid on the natural numbers with every singleton a basis. Every proper
subset is independent in the dual and the entire ground is a circuit.
Finite sets are closed, so this matroid is simple. Its flat order cannot
come from any finitary matroid, even allowing loops or parallel copies.

## Distributive flat lattices

[The distributivity comparison](../../Applications/Matroid/Distributive.lean)
proves three equivalent conditions for any matroid, including infinite ones.

- Binary meets distribute over binary joins of flats.
- Every circuit has at most two elements.
- Closure preserves binary unions of ambient sets.

Suppose a circuit contains distinct x, y and z. Remove x and y to form one
span, then x and z to form a second. Each misses x by independence after
deleting one circuit member. Their join contains x because together the
generators cover the circuit except for x. Meeting with the atom of x
therefore contradicts distributivity. This argument includes infinite
circuits.

Conversely, if circuits have size at most two, each nonloop in the closure of
a set belongs to a parallel class already present in that set. A circuit
witness for a new nonloop must contain exactly one other element.
`Flat.powersetIso` sends a flat to its incident atoms and sends a set of
atoms back to their join. The span of X corresponds precisely to
`Flat.classes M X`, which drops outside labels and loops and identifies
parallel copies. Such a matroid is finitary. If simple, it equals the free
matroid on its ground.

In a complete atomistic distributive lattice, `Geometric.flats_iff_inf_sSup`
characterizes realizability by the frame law. Meets must distribute over
arbitrary joins. A realization gives the power-set description above. In the
other direction the frame law makes each atom compact, so the finitary
construction applies. [Checked examples](../../Examples/DistributiveFlats.lean)
include the power set of the natural numbers and the lattice of finite
subsets with top. Both satisfy binary distributivity. Only the former
satisfies the frame law.

## Simplifying a finite matroid

[Flat.simplify](../../Applications/Matroid/Simplification.lean) uses the atom
matroid of the original flat lattice directly. The pinned Mathlib supplies
`Matroid.IsNonloop` and closure exchange. For a nonloop x, the closure of {x}
covers the bottom flat of loops. Every atom occurs this way. Two nonloops give
the same atom exactly when one belongs to the closure of the other
(`parallelClass_eq_iff`). This realizes the quotient without choosing representatives.
For simple matroids this map agrees with `groundEquivAtoms` by `parallelClass_simple`.

For any ambient subset X, `Flat.classes` discards outside elements and loops,
then takes the image under this quotient. The join of those atoms is the span
of X. Consequently `simplifyFlats` sends each flat to its classes and its inverse
takes the union of the corresponding nonloop fibres with **all** loops.
`simplify_closure` commutes with taking classes and `simplify_rank` preserves
extended rank. Pullback along the quotient restores the nonloop restriction
(`comap_parallelClass`), so the quotient map carries information beyond the
simplified object. A parallel pair can be dependent even though its image is
an independent singleton.

`simplify_idempotent` uses the singleton-flat equivalence on the simplified
ground. For an ambient relabelling, `relabel_classes` identifies the new classes
and `simplify_relabel` transports the entire matroid by that same atom map.
More generally `Geometric.matroid_atomEquiv` transports along any geometric
lattice order isomorphism. The original labels and fibre sizes cannot be
inferred from that abstract order alone.

## Equivalence on isomorphisms

[GroundIso](../../Applications/Matroid/GroundIso.lean) compares matroids on
possibly different ambient types. Its data are a bijection between the two
actual grounds and preservation and reflection of independence for every
subset of the source ground. The ambient types may even live in different
universes. The proof of `map_onGround` reduces transport to the existing
`mapEquiv` API on ground restrictions. In particular, `closure` and `circuit`
operate on ground subsets, and `rank` computes the corresponding ambient
extended ranks. These results need neither simplicity nor finiteness.

For example, to transport incidence, use `f.mem_flats F x`. It identifies
membership of the new label in the transported flat with membership of x
in F. For a chain of isomorphisms, `flats_trans` identifies the resulting
order isomorphism with the composite, so the incidence lemma can be applied
once to the chain. The [examples](../../Examples/GeometricEquivalence.lean)
compose two swaps on the nondistributive U₂,₃ geometry. They also compare
one-point matroids whose ambient types have different sizes, and distinguish
U₂,₃ from the free matroid on the same three labels by independence of the
whole ground.

[geometricEquivalence](../../Applications/Matroid/GeometricEquivalence.lean)
fixes a universe u for both ambient types and lattice carriers. Objects live
in Type (u+1) and arrows in Type u. The matroid objects require finite ground
and simplicity. The geometric objects require a finite atomistic upper
semimodular complete lattice. All arrows are invertible. The construction
makes no claim about arbitrary strong or weak maps.

The forward functor transports labelled flats. The inverse restricts order
isomorphisms to atoms, with independence proved by `matroid_atomEquiv`.
The unit uses `groundEquivAtoms` with the atom matroid's full ground, and the
counit uses the inverse of `Geometric.flatsIso`. Point transport proves
naturality of the unit. Preservation and reflection of order prove naturality
of the counit. The triangle holds because transporting a flat by the unit
gives exactly its set of incident atoms (`Flat.reconstruction_flats`).
For an equality back on the original ambient type, use `Flat.restore_eq`
and `Flat.restore_observations` as before.

## When a lattice isomorphism lifts

[Flat lifts](../../Applications/Matroid/FlatLifts.lean) classify the ground
bijections inducing a **specified** order isomorphism f. For each label x,
`supportFlat` is the least flat containing x. Its value is bottom for loops
and an atom otherwise. The fibre over an atom excludes all loops, even though
the flat itself contains every loop. See `bottomFibre` and `atomFibre`.

An equivalence of grounds carrying singleton spans along f preserves incidence
with every flat. Consequently it transports the span of every set, and hence
closure and independence. Conversely each lift must transport singleton spans.
`liftEquiv` assembles and restricts the fibre bijections in both directions.
`liftsByMultiplicity` removes the empty fibres over all other flats. For finite
grounds, `lift_iff_card` reduces existence to equal loop counts and matching
nonloop multiplicities at corresponding atoms. The criterion supplies no
preferred matching of labels.

`kernelEquiv` identifies the automorphisms invisible on flats with independent
permutations of the loops and of each parallel class. `kernelEquiv_trans`
checks composition coordinate by coordinate. The classification by bijections
works also for infinite grounds. In particular `simpleLift` and `unique_lift`
recover every isomorphism between simple matroids from its map on flats.
For an abstract lattice on one side, the maximal-extension criterion above
supplies the required realization.

[Checked examples](../../Examples/MatroidFlatLifts.lean) duplicate one of two
free labels. The flat order is unchanged by `comapFlats`, but swapping the two
atoms would send two labels to one. Interchanging the duplicated labels fixes
every flat. The examples also recover a swap on U₂,₃ and reduce the all-loop
case to comparing the two ground sizes, including zero.

## Checked uses and limits

[The examples](../../Examples/GeometricMatroids.lean) use the Boolean lattice
of subsets of a two-element set, including a calculation showing that one atom
does not generate the other. They also cover the empty atom set. For the
uniform matroid `U₂,₃`, singleton flats generate a geometric lattice with a
checked failure of distributivity. Its reconstruction recovers `U₂,₃` and
agrees with the rank-presentation route. A free matroid on a proper subset of
an ambient finite type checks outside-ground behavior.

The loop and parallel-class controls from #620 remain in the examples. Their
abstract flat lattices forget multiplicities; the simple-matroid hypothesis
is what permits recovery by atoms. The constructions do not extend that
recovery claim to arbitrary matroids.

The pinned Mathlib supplies closure exchange, closure operators, Galois
insertions, atomistic lattices and the upper-semimodularity class. This module
connects those interfaces and reuses their order and matroid theorems. It does
not introduce a competing lattice hierarchy.
