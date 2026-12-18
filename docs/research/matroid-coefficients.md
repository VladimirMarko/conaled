# Finite null coefficients and labelled Krasner recovery

This is an implementation checkpoint for [#737](https://github.com/VladimirMarko/conaled/issues/737), following the [framework comparison](f1-framework-comparison.md). It supplies coefficient laws, Grassmann–Plücker coordinates, derived native support, the full weak and strong Krasner equivalences with labelled finite matroids, the arbitrary-rank weak and strong field/subspace equivalences, and separating examples. It also supplies natural ordinary-ring recovery from the actual universal null-equation quotient. The positive ordered-blueprint comparison and its independently constructed ring-route equivalence are also proved. The initial tract and band universal properties, additive-completion comparison and ordinary-null-ideal/fusion separation are now proved. Primitive modular elimination now recovers the support and both projective correspondences. Transport and sign/tropical successors remain in #737.

[Minimum changes and bounded Grassmann–Plücker relations](matroid-minima-and-relation-bounds.md)
compares the optimization results with lower matroids and relative bicycle
matroids, and relates the hierarchy of Plücker tests to restricted
circuit–cocircuit orthogonality.

## Implemented contracts

[Coefficients](../../Applications/Matroid/Coefficients.lean) stores one predicate on multisets. Zero insertion does not affect nullity; multiplicity remains observable. `NullFamily` expresses the same relation on a finite indexed family and has a reindexing theorem. `Band` adds null-sum addition, scalar closure and unique additive partners. Its negative operation and laws are derived. `Idyll` is the band capability on a commutative group with zero, so it retains the same predicate. `Tract` requires unit scaling and the unique partner of one, without additive closure. Epsilon, its nonzero property and square, singleton rejection and the existence of a second nonzero term in a null family are proved.

Coefficient `Hom` preserves zero, one, multiplication and finite null sums. Identity, composition and associativity are checked. Maps between the field-like carriers reflect zero; tract maps preserve epsilon. The ring instance uses evaluation to zero, and field coefficients use that same null predicate. [Krasner](../../Applications/Matroid/Krasner.lean) declares a sum null exactly when its number of nonzero terms differs from one. The canonical support map from every tract is a proved coefficient map. `PairNull` supplies a second null relation on the two-element carrier: only zero or two nonzero terms are null. It satisfies the tract laws and provably fails the band laws.

[Grassmann–Plücker coordinates](../../Applications/Matroid/GrassmannPlucker.lean) use ordered tuples on a fixed ground type. Repeated-label vanishing is separate from the swap law, so it is not lost in characteristic two. Strong relations use all signed deletion/insertion sums; weak relations additionally require basis exchange and restrict the GP tests to the three-term index condition. Rank zero has no positive-rank relations. The rank bound follows from a nonzero injective tuple.

Coefficient change preserves strong and weak GP laws and has identity/composition laws. Ground-equivalence relabelling preserves coordinates and strong relations; raw relabelling has identity/composition and coefficient-map compatibility. Rank transport exposes its tuple evaluation law. Global-unit scaling preserves both GP predicates. Independent label rescaling is a separate operation with identity/composition and weak and strong GP preservation. The strong projective object is a quotient by one global unit, with coefficient-change laws and a rank-zero subsingleton theorem. Weak projective objects now have coefficient maps, identity/composition, native support and rank transport. Strong and weak quotient relabelling preserve native support; strong relabelling also has identity/composition and coefficient-map compatibility. Further ambient transport remains open.

`PluckerCoordinates.Strong.exchange` derives basis exchange at tract strength in every rank. The resulting `BasisPresentation` constructs the native matroid and exposes its exact bases and independence. This descends through global scalar equivalence; coefficient change preserves the resulting native object. `LabelledStrongMatroid` packages a finite actual ground subset of an arbitrary ambient type and its rank outside the quotient. Its native map embeds that ground, with exact ground equality and a `FiniteMatroid` result. It does not turn ambient elements outside the ground into loops.

The native `KrasnerRecovery.mem_exchange_inter_iff` identifies a fundamental circuit/cocircuit intersection exactly with the distinguished element and simultaneous basis-exchange indices. `simultaneous_exchange` derives the existence of another index from the native circuit/cocircuit non-singleton theorem. `coordinates` now constructs Krasner tuples from any native finite matroid: a tuple has value one exactly when its range is a basis. Basis cardinality proves repeated-label vanishing. `strong_of_native_bases` proves all GP relations. For injective outer tuples it uses simultaneous exchange; for repeated outer tuples it proves that deleting either duplicate leaves the same range. Neither case assumes a recovery equivalence.

`KrasnerRecovery.labelledEquiv` is the proved equivalence between `LabelledStrongMatroid Krasner α` and the existing `FiniteMatroid α`. The construction uses the actual native ground subtype, including empty grounds, loops and parallel elements. Both inverse laws are proved. Injectivity recovers the ground, the rank index and the projective coordinates from native support. Native equality yields the public ground/base/independence/circuit/rank/closure preservation laws. Existing basis, independence and closure presentations round-trip through the equivalence. The primitive `CircuitEliminationPresentation` and `SubmodularRankPresentation` APIs have explicit checked round trips, as do the older `CircuitPresentation` and `RankPresentation` adapters. `weak_iff_strong` now proves weak/strong coincidence over Krasner on finite grounds. The unchanged representatives induce `weakStrongEquiv`, and the actual-ground wrappers induce `weakLabelledEquiv : LabelledWeakMatroid Krasner α ≃ FiniteMatroid α`. Its native-support compatibility and both inverse laws are checked.

Both weak and strong labelled coefficient change have identity, composition, exact ground/rank and native-support laws. `support_eq_recovery` identifies coefficient erasure with the inverse of the native equivalence on the same labels. Krasner is fixed in `Type`, avoiding an irrelevant universe parameter in closed recovery examples.

[Field coordinates](../../Applications/Matroid/FieldRepresentation.lean) now construct maximal-minor coordinates in every rank over any field and prove all their strong GP relations by Laplace expansion. The retained rank-two theorem is a specialization of this result. Rank-one and rank-zero strong constructors also work at tract strength.

A nonzero maximal minor proves that the row space has dimension r. Conversely, a basis of any rank-r subspace supplies a nonzero maximal minor: full row rank spans the column space, from which a column basis is selected. `basis_minor_change` proves that changing the subspace basis multiplies every minor by the same nonzero basis determinant. Thus `ofSubspace` constructs a strong projective object from the concrete finite-ground `RankSubspace` target, independently of the chosen basis.

The converse is now proved. `chart` uses the signed deletion-coordinate ratios at a nonzero basis tuple. The strong GP relation gives `chart_expansion`, linear expansion in the first tuple position. `eq_of_chart_expansions` shows that this expansion and the basis value determine every tuple: it permutes a label outside the basis to the first position, expands, and inducts on the number of such labels. Repeated-label tuples are handled by the explicit vanishing law. `chartCoordinates_eq` and `minor_chart` therefore recover **every** minor, not only single replacements. The normalized chart has an identity basis block. Its row space is independent of the chart and unchanged by a global unit.

`toSubspace` descends through the projective quotient. `toSubspace_ofSubspace` and `ofSubspace_toSubspace` prove both inverse laws; `subspaceEquiv` packages the equivalence between strong field objects and rank-r subspaces. The theorem covers all finite label types, all ranks and every field characteristic. Rank zero maps to the zero subspace and uses the proved rank-zero projective uniqueness. `RankSubspace.rank_le_card` retains the bound r ≤ |E|; ranks above the number of labels have no objects.

`Hom.ofRingHom` supplies coefficient maps from ring homomorphisms, with identity/composition laws. `scalarExtend` takes the target-field span of the pointwise subspace image and proves that its dimension stays r. `toSubspace_map` proves compatibility for RingHom-induced coefficient maps. `Hom.toRingHom` now derives additivity of every null-preserving map between ordinary commutative-ring instances from the null triple a,b,−(a+b), after deriving preservation of negatives from null pairs. `Hom.ringHomEquiv` proves both conversion round trips and identity/composition/naturality. `toSubspace_map_hom` therefore supplies field scalar-extension naturality for every coefficient Hom between the ordinary field instances.

## Determination from a single basis

For two weak field coordinate systems of the same rank, choose an ordered
tuple b where both coordinates are nonzero. If they agree at b and on
every tuple obtained by replacing one entry of b, they agree everywhere.
Dividing each replacement by the corresponding basis value gives the
[projective criterion](../../Applications/Matroid/WeakFieldUniqueness.lean).
This works in any characteristic and on arbitrary ground types.

[Local agreement](../../Applications/Matroid/WeakFieldBasis.lean) means
agreement on all tuples having at most one label outside the basis.
A repeated label forces zero. On injective tuples, permutation changes
both sides by the same sign, so the ordered replacements suffice.

For a tuple x with two labels outside the basis, take a missing basis
label e and list the other basis labels in w. The relation indexed by
(e :: x, w) has exactly three labels in the required set difference.
Its leading term contains the unknown coordinate at x multiplied by a
signed nonzero basis coordinate. Each remaining term either vanishes
by repetition or compares two known single replacements. Thus the
[three-term law](../../Applications/Matroid/WeakFieldExchange.lean)
extends agreement to two replacements and hence to the neighborhood
of any adjacent basis.

Basis exchange now moves this neighborhood toward any nonzero tuple.
Each step removes one basis label outside the target. Propagating once
on each support avoids assuming the supports coincide.
[Examples](../../Examples/MatroidWeakField.lean) include a binary
configuration on the natural numbers with parallel labels, the empty
basis in rank zero and a rank-one pair where omitting just one
replacement loses projective uniqueness.

### Weak field reconstruction

For a weak system p, choose any b with p(b) nonzero. The
[replacement chart](../../Applications/Matroid/WeakFieldChart.lean)
has row e and column i given by p(b[i := e])/p(b). Its basis block is
the identity. Every off-diagonal entry there uses a repeated label.
The determinant of the identity with one row replaced is the entry of
that row in the replaced position, by Cramer's rule. Thus the maximal
minors, scaled by p(b), agree with p at b and on all single replacements.
Uniqueness gives equality on every tuple.

Maximal minors already satisfy the strong relations and global scaling
preserves them. This proves weak and strong equivalence over every field,
for every rank and arbitrary label types. The construction includes the
empty determinant in rank zero. In positive rank the signed deletion
chart agrees entrywise with the replacement chart by evaluating its
minors on the same replacements. The row space is independent of b.

The [projective equivalence](../../Applications/Matroid/WeakFieldRecovery.lean)
inverts the existing forgetful map. It preserves native support on finite
grounds and commutes with field coefficient maps and independent label
rescaling. Its composite with the finite-ground subspace equivalence
recovers the span of the rows indexed by the basis positions, as functions
on labels. Scalar extension agrees with coefficient change.
[Examples](../../Examples/MatroidWeakFieldRecovery.lean) include a
rank-three binary matrix with a dependent triple, parallel classes on
an infinite ground, the empty ground, full rank and excess rank.

### Three-term relations and the graph on bases

Over a field, the three-term relations alone recover a strong system
on each [component of the basis graph](../../Applications/Matroid/ThreeTermComponents.lean).
Vertices are sets supporting nonzero coordinates. An edge replaces one
label and retains all others. These components partition the supported
bases. Matroid components defined by common circuits partition the
ground elements.

Choose a nonzero tuple and scale its replacement minors by its value.
The identity block and single replacements match without any relations.
Propagating this agreement along [paths](../../Applications/Matroid/BasisReachability.lean)
in the original support recovers every coordinate in the component.
For the reverse inclusion, the minors themselves satisfy exchange.
Every basis they support can therefore be reached from the starting
basis through other bases of the minors. Agreement along this path puts
all its vertices in the original support. The scaled minors vanish
outside the chosen component and are independent of the starting tuple
within it. Thus strong coordinates are exactly three-term coordinates
whose basis graph is connected, in any rank and on any ground type.

Agreement already extends to two replacements, so bases in different
components must differ by at least three. This proves sufficiency in
ranks zero through two. In rank three, give value one to orderings of
[either of two disjoint triples](../../Examples/MatroidThreeTerm.lean)
over the binary field and zero elsewhere. A nonzero product in a relation
would use the same triple twice or use both triples. The former gives
at most one label in the set difference and the latter gives four.
Neither occurs in a three-term relation. Each triple reconstructs only
itself and exchange fails.

### Exchange and component restriction over tracts

The support argument extends to any tract. For bases B and D with
exactly two labels in D outside B, choose a label in B outside D.
Prepend it to an ordering of D and delete it from an ordering of B.
The resulting set difference has size three. The leading signed term
is nonzero, so nullity forces another nonzero term. The same
[single-relation argument](../../Applications/Matroid/GrassmannPlucker.lean)
used for strong exchange therefore supplies exchange at distance two.

[Local exchange](../../Applications/Matroid/LocalBasisExchange.lean)
suffices along any finite replacement path. Reroute the path to remove
a prescribed label absent from the target. If the first addition is
absent from the target too, use induction on the tail to remove that
addition immediately. The two steps collapse to one or cancel. If the
first addition belongs to the target, use induction on the tail to
remove the prescribed label next, unless it was already removed.
Restoring the first removed label shortens this pair to one step.
Otherwise the endpoints differ by two replacements, and local exchange
moves the prescribed removal to the front. The new first addition belongs
to the target and the remaining path is shorter.

Consequently [weak coordinates](../../Applications/Matroid/ThreeTermExchange.lean)
are precisely three-term coordinates with connected basis graph. This
gives weak coordinates through rank two. For any rank, keeping the values
on [one component](../../Applications/Matroid/WeakComponents.lean) and
setting the rest to zero gives a weak system. Distinct components are
separated by at least three replacements. Thus any supported deletion
in the chosen component gives agreement throughout its three-term
relation by the comparison used for gluing below. With no such deletion
every restricted summand vanishes. [Krasner triples](../../Examples/MatroidLocalExchange.lean)
illustrate the restriction. The field replacement minors compute this
same restriction. The implication from weak to strong used above is
specific to the field argument and requires separate proof for other tracts.

### Gluing separated systems

Conversely, take a nonempty family of alternating coordinate systems
of the same rank on the same labels over a tract. Require every basis
from one member to have at least three labels outside every basis from
another. [Gluing](../../Applications/Matroid/SeparatedCoordinates.lean)
takes the unique nonzero value on the union of the supports and zero
elsewhere. Neither the family nor the ground needs to be finite.
Through rank two the family necessarily has a single member.

Each [three-term relation](../../Applications/Matroid/SeparatedRelations.lean)
agrees term by term with one member's relation. Choose a supported
deletion of the longer tuple. Every other deletion differs from it by
at most one replacement. When the head of the shorter augmented tuple
occurs in its tail, repetition kills that term. Otherwise the head
accounts for one of the three labels in the set difference, leaving
at most two labels of the chosen deletion outside the augmented tuple.
Separation therefore forces agreement with the chosen member on both
factors whenever needed. If no deletion is supported, every term is zero.

Over fields this gives an
[exact classification](../../Applications/Matroid/ThreeTermDecomposition.lean).
Gluing the distinct strong systems recovered by the replacement charts
returns the original three-term coordinates. Starting from separated
strong systems, the same charts recover precisely those systems.
Each member's bases form one component of the glued basis graph.

The relative scales matter. Independently multiplying each member by
a unit gives the same global projective class exactly when all the
units agree. For [two disjoint rational triples](../../Examples/MatroidSeparated.lean),
changing the sign on just one triple preserves the support and all
three-term equations but changes the projective class.

### Classification over tracts and change of coefficients

The [decomposition equivalence](../../Applications/Matroid/WeakDecomposition.lean)
pairs each three-term system over a tract with the nonempty set of its
distinct component restrictions. These systems are weak by the local
exchange argument. That argument establishes the support condition
and the three-term equations, leaving longer relations open in general.
The inverse glues any nonempty separated set of weak systems. Paths
cannot leave a member because one replacement cannot cross the gap
between supports. Exchange in that member reaches all its bases, so
restriction recovers exactly that member. Conversely every supported
tuple occurs in its own component with its original value. This gives
both inverse laws before taking any quotient by units. Over fields
the set coincides with the set computed using replacement minors.

[Changing coefficients](../../Applications/Matroid/ComponentTransport.lean)
along a tract homomorphism preserves and reflects nonzero values.
It fixes the basis graph, commutes with individual restrictions and
takes the set of components to its direct image. Gluing that image
gives the coefficient change of the original glued system. Even a
non-injective homomorphism acts injectively on the members of any one
decomposition, since equal images would share a basis. It can still
identify different decompositions. For the [two rational triples](../../Examples/MatroidComponentTransport.lean),
the map to Krasner forgets the relative sign and leaves exactly two
components in the common image.

### Which longer relations detect distinct components?

[Bounded relations](../../Applications/Matroid/BoundedRelations.lean)
through m require nullity whenever at most m distinct labels of the
long tuple are absent from the short one. The sum retains repeated
indices and signs. Rank zero imposes no equations. In rank r the
bound r + 1 includes every relation.

For m at least two, the [component criterion](../../Applications/Matroid/BoundedComponents.lean)
over any tract has two parts. Each component restriction must satisfy
the same bound, and bases in distinct components must differ by at
least m replacements. Indeed, a gap of d replacements gives an
exchange relation with index difference d + 1. Whenever d is less
than m, exchange reduces the gap and iteration yields a path.
Conversely, a supported deletion in a bounded relation determines
a component. Other deletions differ by at most one replacement.
Unless a repeated head kills the term, the head uses one of the m
available labels, leaving fewer than m outside the augmented tuple.
This gives termwise agreement with the component restriction.
Without a supported deletion the sum vanishes.

[Over fields](../../Applications/Matroid/BoundedField.lean), once the
three-term equations hold, each component satisfies every relation.
Thus the bound three holds even for degenerate tuples, and all further
bounds test only the separation of components. If distinct components
attain distance d, with no closer pair, a relation of difference d + 1
fails for each choice of outgoing label between those bases. Otherwise
exchange would bring them closer. [Two disjoint rational blocks](../../Examples/MatroidBounded.lean)
of size r realize this first failure at r + 1 for every r at least three.

### Automatic cancellation over any tract

The [low-index relations](../../Applications/Matroid/LowRankRelations.lean)
through bound two hold for every alternating system over a tract.
A repeated label in the short tuple kills every term. If two long
positions carry the same label, only deleting one of them can yield
a nonzero term. For injective tuples at bound two, exactly two long
labels are absent from the short tuple. Only those positions can
contribute, and deleting both leaves a permutation of the short tuple.

To compare the signs, [move one label to the front](../../Applications/Matroid/DeletionSigns.lean)
of each deletion, retaining the order of the common tail. For original
positions i before j, the surviving distinguished label has index j − 1
after deleting i, and index i after deleting j. The sign exponents,
including the signs of the relation, therefore differ by one. The
products after moving the labels agree because the labels coincide
or because permuting the common tail contributes the same factor
on both sides. A [single opposite pair padded with zeros](../../Applications/Matroid/DegenerateRelations.lean)
is null without any assumption of additive closure.

One may thus check only injective tuples with at least three exceptional
labels. Over every tract the exact three-term test is equivalent to the
bound three. All rank-zero and rank-one systems are strong, and in rank
two the three-term test alone is equivalent to strong. The threshold
is sharp. In the [initial tract](../../Examples/MatroidDegenerate.lean),
assigning value one to all six increasing pairs on four labels gives
a system satisfying the bound two but violating a three-term relation
with three nonzero summands.

### The smallest weak systems that fail a strong relation

A failure after bound m on a finite ground requires
[both rank and corank at least m](../../Applications/Matroid/CorankRelations.lean).
For positive rank r, the long tuple has r + 1 positions and an
injective short tuple uses r − 1 distinct labels. The set difference
therefore has size at most the smaller of r + 1 and corank plus one.
Repeated tuples already give null relations. Thus fewer than 2m labels
suffice to turn the bound m into strong coordinates. In particular,
every weak system on at most five labels is strong.

This threshold is sharp even with a single basis component. In the
[counting tract](../../Applications/Matroid/CountingTract.lean) with
bound m, the only nonzero coefficient is one. A formal sum is null
when it has zero nonzero summands or between two and m inclusive.
The unique partner of one is one. Every unit acts trivially.

Give every injective tuple value one and all others zero. On any
[uniform support](../../Applications/Matroid/UniformCoordinates.lean),
exchange holds and the nonzero summands for injective relation tuples
correspond bijectively to the long labels absent from the short tuple.
For m at least three this gives a weak system satisfying the bound m.
On 2m labels in rank m, choose disjoint tuples of lengths m + 1 and
m − 1. Their [relation](../../Applications/Matroid/UniformObstruction.lean)
has m + 1 nonzero terms and fails. In the [six-label case](../../Examples/MatroidUniformObstruction.lean)
these are four terms. Changing coefficients to Krasner preserves all
bases and makes the system strong by allowing every sum with at least
two nonzero terms.

### Which counts occur on arbitrary supports?

For an injective long tuple, each [contributing label](../../Applications/Matroid/TermSupport.lean)
gives one nonzero product. Deleting that label from the long tuple and
adjoining it to the short tuple must both give bases. If a matroid has
exactly the coordinate bases, choose any contributing label as pivot.
The labels passing both tests form the [intersection](../../Applications/Matroid/IntersectionRelations.lean)
of the fundamental circuit at the deletion basis and the fundamental
cocircuit at the augmented basis, including the pivot itself.

Conversely, pick a shared label of a circuit and a cocircuit. Extend
the remaining circuit labels to a basis and prepend the pivot to a
listing of that basis. Dependence keeps the pivot out of the basis.
Do the same extension in the dual for the cocircuit, then remove the
pivot from a listing of the complementary primal basis. Both tuples
are injective and the nonzero terms recover the exact intersection.
The indexing difference can be larger. For binary columns alternating
between two parallel classes, take the long tuple (0,2,1) and short
tuple (3). Label 1 lies in the difference but gives a zero product
because 1 and 3 are parallel.

To make the difference exact, use the compatible extensions in
[Baker and Bowler, proof of Lemma 4.7](https://arxiv.org/pdf/1709.09707#page=26).
For circuit C and cocircuit K meeting at e, choose a basis B extending
C minus e while avoiding K outside C. This works because the avoided
set is coindependent, so its complement spans. Dually extend K minus e
to a dual basis A avoiding B outside K. Then B and A share exactly
the labels in both C and K other than e. With D the primal complement
of A in the ground, the long set B with e added differs from the short
set D with e removed by precisely C ∩ K. The basis argument works
even on infinite grounds.

Thus if nullity depends only on the nonzero count, [relations bounded
by m](../../Applications/Matroid/CountingIntersections.lean) are equivalent
to allowing every circuit–cocircuit intersection size up to m. In one
direction use compatible extensions. In the other, contributing labels
always lie in the indexing difference. Strong relations test all sizes.
Repeated labels are covered by the reduction to injective tuples.
Zero is always allowed, and rank zero has no nonempty intersections.
For weak coordinates over the counting tract on finite labels, only
the upper bound remains since a singleton intersection is impossible.
The [examples](../../Examples/MatroidIntersections.lean) recover the
four-term obstruction on six labels and exhibit an intersection
consisting of a parallel pair on a ground with a loop.

### Recovering coordinates from cocircuit vectors

For a nonzero basis tuple b and position i, replace entry i by f and
divide by the original coordinate. At the pivot b(i) the result is one.
The [chart](../../Applications/Matroid/CocircuitChart.lean) identifies
the nonzero entries with the fundamental cocircuit by single exchange.
Moving the pivot to the front gives the same ratio since both ordered
tuples acquire the same sign.

For weak coordinates compare two tails at a common pivot. Assume that
every label on the second tail gives zero when prepended to the first.
Exchange a first-tail label toward the second, keeping the pivot. In
the relation with long tuple (f, pivot, new tail) and short tuple the
old tail, at most three labels lie in the indexing difference. Every
new-tail label contributes zero, leaving a pair of opposite terms.
This proves equality of normalized values at f. Applying the equality
to all the second-tail labels propagates the vanishing hypothesis.
The gap decreases at each step, even on an infinite label set.

Allow independent unit multiples of the resulting functions. On finite
labels the [family](../../Applications/Matroid/CocircuitVectors.lean)
recovers the dual matroid through its supports. Equality of supports
within one family gives proportionality by the tail comparison, so
equality of families recovers all normalized basis replacements and
hence the projective class. Coefficient change takes the image and
closes it under **target** units. Over fields these vectors are
[exactly the support-minimal nonzero rows](../../Applications/Matroid/FieldCocircuits.lean).
The [examples](../../Examples/MatroidCocircuitVectors.lean) change both
the pivot and the hyperplane basis, and distinguish a sign reorientation
that preserves the matroid. Rank zero gives the empty family.

### Which products must cancel?

On a finite labelled ground take the [circuit vectors](../../Applications/Matroid/CircuitVectors.lean)
to be the cocircuit vectors of the signed complement. Unit saturation
removes the choice of reference order. We use the identity involution
and test whether the family of pointwise products is null.

For weak coordinates [bounded orthogonality](../../Applications/Matroid/SignatureOrthogonality.lean)
at m is equivalent to the Plücker relations indexed by differences
of size at most m. It tests pairs of vectors with at most m common
support labels. This includes the automatic cases below three.
Weak coordinates always pass at three. Strong coordinates are exactly
those passing on every pair. Rank zero has no cocircuit vectors and
corank zero has no circuit vectors.

In positive rank the same cutoff can be applied to the labels of the
nonzero terms. For an injective long tuple these labels count the
contributing positions exactly. A repeated long tuple is automatically
null, even when several positions have the same label. The
[proof comparison](matroid-minima-and-relation-bounds.md#duality-and-a-route-to-circuit-recovery)
explains how compatible bases and the sign of a deletion enter the
two directions. The [six-label example](../../Examples/MatroidSignatureOrthogonality.lean)
fails at four but passes after change to Krasner. Coefficient change
preserves each bound and can make additional products null.

### Integrating exchange ratios

For reconstruction, suppose one ordered listing has been chosen per
basis. The ratios between listings must fit together before they can
define coordinates. The [basis graph result](../../Applications/Matroid/BasisGraph.lean)
(#1323) treats this question for arbitrary group labels w. A potential p
satisfies p(A) w(A,B) = p(B). Reversing an edge must invert its label.
On a triangle the product of two successive labels must give the third
edge from start to finish. On a square without diagonals the two routes
between opposite vertices must agree. These conditions suffice. The
product along every closed walk is one, in traversal order, and changing
the initial value multiplies all basis values on the left by one common
group element. The graph uses sets as vertices with nonbases isolated.
Uniqueness concerns only bases, including for a disconnected matroid.

The [graph argument](../../Applications/Graphs/WalkPotential.lean)
assigns a value by following one chosen descent from each vertex, starting
with one at local minima. Induct on the largest endpoint level. Two lower
neighbours are equal, adjacent or joined through a vertex below the peak.
The local laws then make every descent agree with the chosen one.
A chord splits a square into triangles. A horizontal edge is handled last
by going through a common lower neighbour.

For a finite-rank matroid fix a basis R and count its elements absent
from the current basis A. On a horizontal edge both exchanged elements
are outside R or both inside. In the first case replace the removed
element by one from R. In the second insert the incoming element while
removing one outside R. Both operations give a common lower neighbour.
For distinct descents A−x+y and A−z+w with four distinct labels, exchange
z from the first basis toward the second. The incoming element is x or w,
giving either A−z+y or the double replacement. Both are below A. Sharing
the removed or inserted element gives a triangle immediately.

[Baker and Bowler, Theorem 4.11](https://arxiv.org/pdf/1709.09707#page=27)
refer the consistency step to [Anderson and Delucchi, Proposition 3.6](https://arxiv.org/pdf/1005.3560#page=16).
Their argument uses [Maurer's elementary path moves](https://arxiv.org/pdf/1005.3560#page=31).
Here descent proves the group product criterion directly. A path reduction
sequence would be stronger evidence. The [binary examples](../../Examples/MatroidBasisGraph.lean)
detect an inconsistent sign around a triangle and around a square from
two parallel pairs.

### Recovering listed basis values

Start with [two signatures](../../Applications/Matroid/SignatureRatios.lean)
over a tract, one full unit orbit on each circuit and cocircuit support.
For an exchange from A to A − x + y the fundamental circuit C of y and
fundamental cocircuit D of x meet exactly in x and y. Orthogonality
through two labels with the identity involution therefore gives

`D(y) / D(x) = ε C(x) / C(y)`.

Either side may use any representative. This ratio measures replacement
in a fixed slot. Multiply by the [sign of the position permutation](../../Applications/Matroid/ExchangeSigns.lean)
to measure the change between the chosen listings. Reordering either
endpoint acts by its permutation sign.

The [local laws](../../Applications/Matroid/SignaturePotential.lean) explain
why the distinction matters. On a triangle with a common tail, a single
cocircuit gives telescoping quotients. On one with a common union, use a
single circuit. The extra factor ε cancels the sign of the transposition
of the two affected slots. On a chordless square the two outgoing
replacements use disjoint labels. Either crossed replacement, if legal,
supplies a fifth basis adjacent to all four corners. Compare both paths
through that basis using triangles. If both fail, each insertion has
the same fundamental circuit on the opposite edge, and the slot changes
commute. The graph criterion now gives unit values unique up to one
common multiplier on bases. Nonbases remain unconstrained.

The [examples](../../Examples/MatroidSignatureRatios.lean) distinguish both
triangle signs over the rationals, reverse one listing, and compare the
two paths on a square of parallel pairs.

### Reconstructing coordinates and both signatures

The [alternating extension](../../Applications/Matroid/ListedCoordinates.lean)
sets nonbases and repeated tuples to zero. For each ordering of a basis
multiply its listed value by the sign of the reindexing permutation.
On a legal single-slot replacement the listing correction appears twice
and cancels. This leaves the normalized cocircuit entry.

The [recovery proof](../../Applications/Matroid/SignatureRecovery.lean)
uses only two-label orthogonality until both families have been recovered.
The matroid has full ground on the label type. Agreement on bases alone
identifies the support of each replacement chart with the fundamental
cocircuit. The pivot entry is one, legal replacements have the ratios
just computed, and every other entry vanishes. Every cocircuit occurs
as a fundamental one. Unit saturation and proportionality therefore give
equality of the two families of cocircuit vectors. The same argument on
the dual recovers the circuits because signed complementation multiplies
the normalized exchange ratio by ε. The resulting coordinates are unique
up to one unit even at this cutoff.

Now [bounded orthogonality](../../Applications/Matroid/SignatureOrthogonality.lean)
implies the corresponding bounded relations without assuming weak
coordinates. At three labels the original basis exchange law supplies
the other half of the weak condition. Testing all pairs gives the strong
condition. This proves the two [projective equivalences](../../Applications/Matroid/SignatureTransport.lean)
for pairs of signatures with identity involution, following the
reconstruction problem of [Baker and Bowler, Theorem 4.11](https://arxiv.org/pdf/1709.09707#page=27).
Changing coefficients saturates both images by all units of the target.
Relabeling simply transports the entries. The [examples](../../Examples/MatroidSignatureRecovery.lean)
check opposite signs on parallel elements, a failed exchange into a loop,
rank zero, full rank and the empty ground. The next two sections derive
the second signature from modular pair elimination alone.

### When the circuits determine a partner

Fix the ordinary support matroid on full finite labels and a circuit
signature over a tract. For a basis B and outside label y normalize
the fundamental circuit Cᵧ to one at y. The [row](../../Applications/Matroid/FundamentalRows.lean)
at x in B is one at x, zero on the rest of B and ε Cᵧ(x) at each y
outside B. Its support is the fundamental cocircuit. Any partner
orthogonal through two labels must give this very row when normalized
at x. Indeed, on each legal exchange the product with Cᵧ has precisely
two contributing terms. Thus if the rows pass the two-label test they
already agree up to scale on each support. Their unit multiples give
the unique partner.

For [bounded expansion](../../Applications/Matroid/CircuitExpansion.lean)
test a circuit u only when fewer than m support labels lie outside B.
At each position x require nullity of u(x) together with the terms
ε u(y) Cᵧ(x) for y outside B. The outside positions give opposite pairs
automatically. On B this is the row product. This convention matches
the unrestricted formula in [Baker and Bowler, Theorem 3.12 and Remark 3.13](https://arxiv.org/pdf/1709.09707#page=16).

At every cutoff m ≥ 3 the expansion test is equivalent to testing
all intersections of size at most m with the rows. One direction
counts the pivot and the outside labels. Conversely, the fundamental
circuits at one basis have at most two labels outside any adjacent
basis. This compares presentations of the same cocircuit across one
exchange. Change the pivot first if necessary, then exchange the other
basis labels toward the target, keeping the same cocircuit. Now use a
basis adapted to the circuit and cocircuit. Its outside labels in the
circuit are exactly their intersection with the pivot removed. This
argument for ratio independence uses the expansion condition directly.
[Baker and Bowler, Theorem 4.15](https://arxiv.org/pdf/1709.09707#page=29)
start instead with modular elimination.

The [projective equivalences](../../Applications/Matroid/CircuitCorrespondence.lean)
therefore require only the circuit signature on the given matroid.
The weak test allows at most two outside labels. The strong test has
no bound. At m = 2 the expansion condition is automatic, since the
circuit is already fundamental. A [rational example](../../Examples/MatroidCircuitExpansion.lean)
on three parallel labels separates this condition from the two-label
row test. Equal entries on each pair would require three nonzero
cocircuit entries to be pairwise opposite. For every m ≥ 3 the uniform
obstructions transfer to strict gaps between successive expansion tests.

### From primitive circuits to projective coordinates

Start with nonzero vectors closed under unit scaling. Whenever one
support lies in another the vectors must be proportional. Form the
[poset of unions of supports](../../Applications/Matroid/CircuitUnionHeight.lean)
ordered by inclusion, starting at the empty union. Measure height by
the longest chain of strict inclusions. This poset makes sense before
constructing the matroid. After construction, each strict inclusion
increases nullity since a new label lies in a circuit of the larger
union and can be removed without decreasing its rank. Conversely,
adjoining fundamental circuits one at a time for labels outside a
basis realizes the nullity as a chain length.

Modularity here concerns unions of supports. Passing to the lattice
of flats loses the distinction. In the uniform rank-two matroid on
five labels, every triple is a circuit whose closure is the whole
ground. Pair {1,2,3} with {1,2,4} and the union has nullity two,
so the pair is modular. Pair it with {1,4,5} and the union has
nullity three, so this pair fails the test.

[Modular elimination](../../Applications/Matroid/ModularElimination.lean)
uses a primary circuit and k auxiliary circuits. Their union has
height k + 1. Index each auxiliary by a distinct label it shares with
the primary and with no other auxiliary. Their entries there must be
opposite. A label z of the primary lies outside all auxiliaries.
The output vanishes on the k shared labels. In every coordinate the
primary, auxiliaries and opposite output form a null family. The test
uses all such choices, as in [Baker and Bowler, §3](https://arxiv.org/pdf/1709.09707#page=15).
For pairs, scale the second circuit to cancel any common entry.
The output gives ordinary elimination. For a pair above height two,
a longer chain supplies two distinct supports with strictly smaller
union. Either one already avoids the shared label or
[induction on union size](../../Applications/Matroid/ModularCircuitSupport.lean)
eliminates it.

For [the bounded comparison](../../Applications/Matroid/ModularExpansion.lean)
remove z and the k shared labels. Each auxiliary recovers its own
label in the closure, then the primary recovers z. The remaining set
spans the union and its size equals the rank. Extend it to a basis.
The auxiliaries are now fundamental and expansion supplies the output
at z with the primary's coefficient there. Conversely, choose any
outside label z of a circuit at a basis. Take the other outside labels
as pivots and use scaled fundamental circuits as auxiliaries. The
remaining set lies in the basis, so the same spanning argument proves
modularity. Elimination forces the fundamental output at z. Both
equations use the same terms, including multiplicities.

Thus families of size less than m correspond exactly to expansions
with fewer than m outside labels. With no auxiliary the primary
itself suffices. At three only pairs need testing. The
[weak and strong equivalences](../../Applications/Matroid/ModularCorrespondence.lean)
now take only the vectors as data, recovering the unique full-ground
support matroid. They retain the finite labelling and identity
involution conventions above. The [examples](../../Examples/MatroidModularElimination.lean)
check signed cancellation, zero and full rank including the empty
ground, and strict gaps at every cutoff from two onward.

### Transport of primitive circuit vectors

The [primitive correspondence](../../Applications/Matroid/ModularTransport.lean)
works without a chosen enumeration. Each input supplies the rank bound
needed to order the ground into two blocks. The resulting equivalence
agrees with every such ordering. Relabelling precomposes the vectors
by the inverse bijection. A coefficient map sends the vectors entrywise
and then takes every unit multiple over the target. These operations
respect identity and composition and commute with label rescaling,
transporting the label units as well.

Multiplying each minor by the product of its label units changes a
[replacement ratio](../../Applications/Matroid/SignatureRescaling.lean)
by the factor t(e)/t(bᵢ). The denominator is common to the whole row
and is absorbed by unit saturation. Thus cocircuits acquire the factors
t(e). Signed complementation replaces them by their inverses for
circuits, up to a common unit which again disappears. The two factors
cancel in each product and preserve supports. Rescaling and relabelling
therefore preserve and reflect every modular elimination cutoff.
Coefficient change preserves all cutoffs. In the [six-label example](../../Examples/MatroidCircuitTransport.lean)
the map from the counting tract to Krasner restores four-term
elimination on the same support matroid. The map is injective on
values. Krasner allows the additional null sum with four nonzero terms.

Already for a saturated minimal family the [fixed-point test](../../Applications/Matroid/CircuitStabilizer.lean)
requires constancy of t on the support of each vector. A diagonal change
leaves the support unchanged, so minimality makes the result proportional
to the original. Conversely a constant factor on each support can be
absorbed separately. For primitive modular circuits this criterion
agrees with constancy on exchange components. The stabilizer subgroup
is unchanged under projective reconstruction.

### Binary representation and parity

For a finite matroid, give a tuple of native rank value one exactly
when its range is a basis, and zero otherwise. This [basis indicator](../../Applications/Matroid/Krasner.lean)
is alternating whenever the swap factor is one. The construction
makes no assumption that changing back from Krasner coefficients
preserves the relations.

Over the [binary field](../../Applications/Matroid/Binary.lean) a
multiset sum is the nonzero count reduced modulo two. Hence the
indicator is strong precisely when every circuit meets every cocircuit
in an even number of labels. This also gives necessity for any binary
system with those bases.

On fixed finite labels with full ground, parity therefore characterizes
both strong and weak binary realizability, using the field equivalence.
With a finite enumeration the subspace correspondence gives a row
space of native rank. It is unique because each nonzero coordinate is
forced to be one. A choice of basis for that space can still change
the representing matrix. The [checks](../../Examples/MatroidBinary.lean)
include rank zero and a parallel pair with a loop. In rank two on
four labels, taking every pair as a basis gives a three-label
intersection, excluding a binary row space.

### Testing one basis

Take the [binary span of circuit indicators](../../Applications/Matroid/CircuitSpan.lean)
on finite labels, even before a binary representation is known.
For any basis, each fundamental circuit has its own single label
outside the basis. Reading those coordinates proves independence,
so the dimension is at least the corank. Here corank counts labels
in the ground outside the basis. Ambient labels outside the ground
always have coordinate zero.

[Equality characterizes even intersections](../../Applications/Matroid/BinaryDimension.lean).
At equality the fundamental circuits span for every basis. Make the
cocircuit being tested fundamental by a suitable choice of basis.
Each fundamental circuit of that basis meets it in zero or two labels,
since only the two defining labels are possible and a singleton
intersection is impossible. The dot product over the binary field
therefore vanishes on the whole span.

Conversely, fix just one basis and test all circuits against its
fundamental cocircuits. If all tests pass, restriction to the
complementary ground labels is injective on the circuit span.
Indeed, for a vector supported on the basis, pairing with each
fundamental cocircuit reads the corresponding basis coordinate.
This gives the reverse dimension bound. A failure therefore yields
an odd intersection for every choice of basis, as in the
[four-label example](../../Examples/MatroidCircuitSpan.lean).
Restricting both families to fundamental sets for the same basis
would make the test pass in every matroid.

### From one contained circuit to a disjoint partition

Suppose that the symmetric difference of every two distinct circuits
contains a circuit. The [exchange formula](../../Applications/Matroid/BinaryExchange.lean)
explains why this suffices for binary representability on finite ground.
Exchange a basis label for an outside label e. For a second outside
label f, write A and F for the old fundamental circuits of e and f,
and T for the new one of f. If T misses e then T equals F. Otherwise
the difference of T and F lies in the old basis with e adjoined.
The only possible circuit there is A. Similarly the difference of T
and A contains F. These two inclusions put the difference of A and F
inside T, so it must equal T by minimality and the containment test.

Thus every new fundamental indicator lies in the old binary span.
Equal dimensions and connectivity of the basis graph give the same
span for all bases. Every circuit is fundamental somewhere, so the
span contains every circuit indicator. For any cocircuit, choose a
basis making it fundamental. Summing over that finite cocircuit gives
zero on the fundamental family and hence on the whole span.

Conversely, assume even intersections. A nonzero vector in the circuit
span has dependent support. Otherwise extend the support to a basis
and use a fundamental cocircuit to read a single nonzero coefficient,
contradicting parity. Therefore minimal nonzero supports are circuits,
and [disjoint decomposition](../../Applications/Matroid/BinaryCycles.lean)
partitions every support in the span, including every symmetric
difference. These arguments require only finite ground. In the
[examples](../../Examples/MatroidBinaryCycles.lean) the difference of a
parallel pair and a loop needs both circuits. On the uniform four-point
line two triples differ by an independent pair.

### Bicycles and basis parity

For a binary matroid on finite labels with full ground, the cycle space
is the binary circuit span. The cocycle space is the corresponding span
for the dual. By field duality these are dot-product annihilators of each
other. Their intersection is the [bicycle space](../../Applications/Matroid/Bicycle.lean).
Since the dimensions add to the number of labels, a trivial intersection
is equivalent to every vector having a unique expression as a cycle
plus a cocycle. Full ground matters because neither span can contribute
at an unused label.

To detect this intersection, write A for a full row rank matrix of the
representation. The rows span the cocycle space, and the kernel is the
cycle space. Applying A to the rows gives the columns of the bilinear
[Gram matrix](../../Applications/Matroid/Gram.lean) A Aᵀ. Its determinant
is nonzero precisely when those images remain independent.

[Cauchy–Binet](../../Applications/Matroid/CauchyBinet.lean) expands this
determinant as the sum of squared maximal minors, one per basis.
Choosing the same order in both factors makes permutation signs cancel.
Over the two-element field every basis contributes one. Thus a unique
splitting exists exactly when the number of bases is odd. The
[examples](../../Examples/MatroidBicycle.lean) include a parallel pair
whose cycle space equals its own annihilator and a triangle with a loop
where every vector splits uniquely.

### Measuring the whole bicycle space

Let d be the dimension of the bicycle space of a binary matroid on
finite labels with full ground. Then d is the [minimum number of labels](../../Applications/Matroid/BicycleDimension.lean)
to forbid to leave an odd number of bases. The same minimum works for
requiring labels, by complementing bases in the dual. At size d, either
count is odd exactly when restriction to those labels gives a bijection
from bicycles to all binary assignments there.

Indeed, omit the labels S from the dot product on the row space.
The [resulting Gram determinant](../../Applications/Matroid/MaskedGram.lean)
counts modulo two the original bases avoiding S. Every bicycle vanishing
on S remains in the radical of this modified form. Nondegeneracy thus
forces restriction of bicycles to S to be injective.

Conversely, choose [coordinates](../../Applications/Matroid/CoordinateRestriction.lean)
making restriction of the original radical bijective. Any vector in the
modified radical pairs to zero with every original radical vector both
before and after the omission. Subtraction gives zero pairing on S alone.
Surjectivity lets us test each omitted coordinate separately, so all
those coordinates vanish. The vector therefore belongs to the original
radical and injectivity makes it zero. This argument works over any field.

With [two disjoint parallel pairs](../../Examples/MatroidBicycleDimension.lean),
d is two. Taking one label per pair works, whereas taking both from the
same pair fails. A deletion lowering rank leaves no original basis even
though the resulting matroid has bases of smaller size.

### Exchanging feasible constraints

Call a forbidden set feasible if an odd number of bases avoid it.
On finite full binary ground these sets form a [delta-matroid](../../Applications/Matroid/BinaryDelta.lean).
Given feasible S and T and a label e where they differ, toggle e in S.
Either this already gives a feasible set, or toggling a second differing
label f as well restores feasibility. The same holds for required sets
by duality. The two families have the same minimum-cardinality members.
They are the bases of the bicycle space’s [coordinate matroid](../../Applications/Matroid/CoordinateRestriction.lean),
so ordinary basis exchange also applies among those members.

The [pairing argument](../../Applications/Matroid/MaskedExchange.lean)
works over any field. If the first toggle fails, its radical contains
a nonzero vector p. Any vector in this radical vanishing at e was already
in the original radical for S and hence is zero. Thus p spans the new
radical. Since T is feasible, p must be nonzero at some remaining
difference f. Pairing p with a radical vector after toggling f shows
that the product of their f-coordinates vanishes. The latter vector
therefore vanishes at f, so it still lies in the line spanned by p and
must be zero.

Both outcomes are [necessary](../../Examples/MatroidBinaryDelta.lean).
A loop can be toggled alone. For a parallel pair, the two singletons
are feasible but the empty set is infeasible. Removing the sole
forbidden label forces the other label to be added.

### Distance from an arbitrary constraint

Fix a field subspace W on finite labels. For a set S let R(S) be the
[radical in W](../../Applications/Matroid/CoordinateRestriction.lean)
of the dot product summed outside S. Retaining the original W matters.
A vector supported inside S contributes to the radical even if it
disappears on projection.

The [minimum number of toggles](../../Applications/Matroid/MaskedDistance.lean)
needed to reach a nondegenerate pairing is dim R(S). The closest targets
T are exactly those for which restriction of R(S) to S ∆ T is bijective.
Indeed, a vector in R(S) vanishing on the changed labels belongs to R(T),
giving the lower bound for any feasible target. For the converse, subtract
the pairings of an old and a new radical vector. The terms on S ∖ T
and T ∖ S have opposite signs. Bijective restriction isolates any one
of these terms, forcing each changed coordinate of the new vector to
vanish. The vector then belongs to R(S) and injectivity finishes the proof.

If a radical vector is nonzero at f, toggling f cuts the radical down
to the hyperplane vanishing at f. Every feasible target differs from S
somewhere on the support of each nonzero radical vector. Thus we can
decrease the distance by one while moving toward any feasible target.

For a binary matroid on finite labels with full ground, compute
distances to [odd basis counts](../../Applications/Matroid/BinaryDistance.lean)
by taking W to be the dual circuit span for forbidden labels and the circuit
span for required labels. At the empty set we recover the bicycle space.
[Forbidding a whole parallel pair](../../Examples/MatroidBinaryDistance.lean)
in the two-pair example loses one rank and leaves an even pair. Both
directions contribute to the radical. Removing one prohibition and
adding one in the other pair is a shortest repair.

### Separating lost rank from surviving bicycles

For a binary matroid M on finite labels with full ground, the
[distance from a forbidden set S](../../Applications/Matroid/MinorDistance.lean)
to an odd avoiding count is the rank lost by deleting S plus the bicycle
dimension of the deletion. For required labels the distance is the nullity
of S plus the bicycle dimension of the contraction. Both formulas count
changes to constraints on the original bases.

To see the splitting, [zero the coordinates in S](../../Applications/Matroid/MaskedProjection.lean)
and keep the ambient label type. Over any field this projection takes
the masked radical onto the ordinary radical of the image. Pairing two
projected vectors gives the same result as projecting just the second.
The kernel on the radical consists of all original space vectors supported
inside S. Its dimension is the rank lost in projection.

For the binary row space, projection gives the cocycle space of the deletion.
Indeed, [contracting S projects cycles](../../Applications/Matroid/BinaryMinors.lean)
and restricting to S keeps precisely the cycles supported there. Every
circuit after contraction lifts to a circuit by adding some contracted
labels. This puts the contracted cycle space inside the image, while
the restricted cycle space lies in the kernel. Their corank lower bounds
already sum to the dimension of the original cycle space, so both inclusions
are equalities. Applied to the dual, this identifies the projected rows.
A projected row belongs to the surviving radical precisely when it is
also a cycle of the deletion, hence a bicycle. Duality gives the result
for required labels.

[Two parallel labels](../../Examples/MatroidMinorDistance.lean) give a
pure rank loss when both are forbidden and a pure bicycle contribution
when neither is forbidden. With two parallel pairs and one pair forbidden,
both contributions are one.

### Keeping the most constraints among shortest repairs

For a binary matroid on finite labels with full ground, every repair of
a forbidden set S to an odd avoiding count must withdraw at least as many
labels as the rank lost by deletion. A [shortest repair](../../Applications/Matroid/BinaryWithdrawal.lean)
can attain this bound. Choose the withdrawals as a coordinate basis of
the dual matroid’s cycle space restricted to cycles supported in S.
Independently choose the additions as a basis of the bicycle matroid
of the deletion. These choices give exactly the shortest repairs with
the fewest withdrawals. For required labels the minimum is the nullity
of S. Use the original cycles supported in S and the bicycle matroid
of the contraction. The bicycle matroids retain the ambient label type,
with zeros on removed labels, so those labels cannot be chosen again.

Over any field, let K and B be the kernel and image of erasure on the
masked radical for S. For every feasible target T the changed coordinates
determine each radical vector. Only withdrawals can detect vectors in K.
At equality the withdrawals give a coordinate basis of K. Now suppose
a projected radical vector vanishes on the additions. Lift it and subtract
a vector in K matching the lift on the withdrawals. The difference vanishes
on every changed coordinate, so the lift was already in K. At minimum
total distance the additions therefore give a coordinate basis of B.

Conversely the [two coordinate tests](../../Applications/Matroid/CoordinateSplit.lean)
together detect all radical vectors, first in the image and then in the
kernel. Rank-nullity gives the correct total size. Removing the first
basis and adding the second [recovers the unique target](../../Applications/Matroid/MaskedWithdrawal.lean)
with these differences.

[Three parallel labels](../../Examples/MatroidWithdrawal.lean) show why
the second minimum matters. Forbidding one leaves two bases. Withdrawing
the prohibition leaves three, while forbidding a second label leaves one.
Both changes are shortest, but only the second preserves the prohibition.

### Signed costs and greedy basis changes

Assign each label an integer cost of inclusion. Begin at the set N of
negative-cost labels. The [cost of any target T](../../Applications/Matroid/MaskCost.lean)
equals the cost of N plus the sum of absolute costs on N ∆ T. At this
starting set we can use the coordinate matroid of the radical to solve
the entire optimization problem.

Indeed, for a field subspace on finite labels, every feasible change
[spans that matroid](../../Applications/Matroid/GreedyMask.lean)
because it determines all radical vectors. Every basis change itself
gives a feasible target. We may therefore shrink any feasible change
to a basis without increasing its cost. A feasible target minimizes
cost exactly when its change contains a minimum absolute-cost basis
and all remaining changes have zero cost. With no zero costs the
change itself must be a minimum basis.

The [greedy scan](../../Applications/Matroid/GreedyBasis.lean) accepts
a label when it preserves independence. Supply a covering list in
nondecreasing absolute cost, breaking ties by the order of occurrence.
Given a competing basis containing the accepted labels, exchange the
next accepted label into it if necessary. The displaced label still lay
in the unprocessed list and therefore costs at least as much. This
exchange argument works for any finite matroid and a sorted list of
integer weights. The scan takes an independence oracle. Its field
specialization uses classical decidability.

The [executable column scan](../../Applications/Matroid/ColumnReduction.lean)
takes a list of labels and a field with decidable equality. Its invariant
is a linear reduction whose kernel is the span of the accepted columns.
For a nonzero reduced column $b$, choose its first nonzero coordinate $i$
and replace each future residual $x$ by $x-(x_i/b_i)b$. This kills
exactly the line through $b$, enlarging the kernel by the new column.
Each step stores the residual in a vector to avoid recomputing entries
through earlier pivots. The output has no duplicate labels and spans
the input. The independence test checks whether every input label was
retained, so repeating a label is harmless.

The [weighted solver](../../Applications/Matroid/ExecutableGreedy.lean)
processes a prescribed prefix and then a stable merge sort of the candidates.
For a spanning configuration the result minimizes total cost among bases
containing the independent prefix, provided the list covers all possible
extensions. With a dependent prefix the scan keeps an independent sublist.
The constrained optimality guarantee requires independence. The
[binary examples](../../Examples/MatroidExecutableGreedy.lean) include
negative weights, ties, zero columns and zero rows. The executable path
takes no classical oracle. The [mask solver](../../Applications/Matroid/ExecutableMask.lean)
uses this same executable scan.

For a spanning configuration v, form the Gram matrix G outside the
negative labels. A row is the evaluation of a linear form L on v.
Its masked pairing with each generating row is exactly the value of
L on the corresponding Gram column. Thus a nonzero radical vector
vanishes on D precisely when the Gram columns together with v on D
fail to span. The [coordinate matroid of the radical](../../Applications/Matroid/GramContraction.lean)
therefore agrees with the contraction of the Gram block in the augmented
configuration, pulled back to the original label type.

[Scanning that block first](../../Applications/Matroid/ContractScan.lean)
retains a basis of its span even if the block is singular. A subsequent
independence test is then precisely a test in the contraction. Process
the original labels in stable order of absolute cost, and toggle the
retained original labels in the initial negative mask. The resulting
set agrees with the abstract greedy mask even at ties. Repeated labels
count only once in the Gram sum. For binary columns, the output
minimizes signed cost among masks leaving an odd number of original
bases. The [examples](../../Examples/MatroidExecutableMask.lean)
include a negative loop and a singular Gram block requiring a change
at zero cost.

### Odd spanning-tree counts

Give each undirected edge its own ID. Represent vertex zero by the zero
vector and each other vertex by its own coordinate vector. A [reduced
incidence column](../../Applications/Matroid/ReducedIncidence.lean) is the
difference of the two endpoint vectors over the binary field. Along a
path the differences telescope. If no path joins two vertices, the
indicator of the first component, shifted to vanish at zero, gives a
linear form vanishing on every available edge and separating the
vertices. Thus a set of edges spans exactly when it connects the graph.
On a connected graph the bases are precisely the inclusion-minimal
connected edge sets. Each such set contributes one tree.

The [Kruskal comparison](../../Examples/MatroidOddTrees.lean)
preserves reachability for injective vertex names. The spanning-edges
test erases an edge by its weighted triple. To compare it with deletion
by ID, use a duplicate-free listing with injective triples. The
[optimizer](../../Applications/Matroid/OddTrees.lean) itself handles
identical triples with distinct IDs. Given a covering list it returns
`none` exactly on disconnected graphs. Otherwise the output is a mask
of minimum signed cost among sets avoided by an odd number of spanning
trees. With two parallel edges, the empty mask leaves two trees and
forbidding either edge leaves one. The [checks](../../Examples/MatroidOddTrees.lean)
count singleton choices directly and run a doubled path on 17 vertices.

[Prescribing edges](../../Applications/Matroid/ContainingMask.lean)
uses the same connectivity check. On a path with a loop, a negative
loop and a negative bridge separate the two tasks. Every tree avoids
the loop and contains the bridge. An odd containing count forbids
requiring the loop, and the optimum requires the negative bridge.

### Contracting a block instead of computing a dual

Let A have r independent rows and n labelled columns over a field.
Let P zero the coordinates in S, the set of negative-cost labels.
To optimize odd containing counts over the binary field, use the
dependency space of A in place of its row space. The
[symmetric block](../../Applications/Matroid/DependencyBlock.lean)
works over any field. Adjoin the labelled unit columns on the right.

```text
[ 0  A | 0 ]
[ Aᵀ P | I ]
```

A row combination with coefficients (y,x) vanishes on the left block
exactly when Ax = 0 and Aᵀy = −Px. The first equation says x is a
dependency. The second has a solution precisely when Px is orthogonal
to all dependencies, by double orthogonality. This makes x a member of
the masked radical. Full row rank gives uniqueness of y. The remaining
columns read x, so a combination vanishing everywhere is zero.

For [either block construction](../../Applications/Matroid/GramContraction.lean),
a set D of labels spans after contraction precisely when no nonzero
row vanishes on the block and on D. This is injectivity of restriction
to D on the projected row space. Consequently the contraction represents
its coordinate matroid. The executable scan for containing masks thus
selects the same labels as a Gram scan given any spanning dual matrix
with that row space, including at ties. The storage enumeration and the
covering list that orders ties are separate arguments.

The block scan has r+n rows and r+2n columns before any repeated visits.
A dual Gram scan has n−r rows and 2n−r columns. For systematic columns
[I D] the [direct dual](../../Examples/MatroidContainingMask.lean)
[−Dᵀ I] needs no elimination. The example checks its row space and
compares both executions with signed costs on 16 labels.

| Rank | Block median (ms) | Direct dual median (ms) |
| ---: | ---: | ---: |
| 4 | 14.37 | 17.87 |
| 8 | 21.63 | 9.08 |
| 12 | 29.73 | 2.79 |

These are Lean 4.35 interpreter measurements on dalco. After building
the example, run the following file with `lake env lean --run`.
Read the input afresh on each iteration. Reusing a pure call on a
fixed argument allowed reuse of its result and timed only clock reads.
The sixth sorted sample of eleven gives the median in nanoseconds.
These data include forming the Gram entries. They exclude finding and
normalizing an initial basis for unsystematic input. The next experiment includes that cost.

```lean
import Examples.MatroidContainingMask
open Examples.MatroidContainingMask
def main : IO Unit := do
  for (r,s) in [(4,12),(8,8),(12,4)] do
    for b in [true,false] do
      let answer := run r s b
      let input ← IO.mkRef (r,s,b)
      let mut timings := #[]
      for _ in [:11] do
        let (a,c,t) ← input.get
        let start ← IO.monoNanosNow
        let actual := run a c t
        let finish ← IO.monoNanosNow
        unless answer == actual do throw <| IO.userError "unstable result"
        timings := timings.push (finish - start)
      IO.println (r,s,b,answer,timings.qsort (· < ·))
```

### Stored coordinates and a computed dual

The [augmented scan](../../Applications/Matroid/StoredCoordinates.lean)
stores a residual and a vector of coefficients supported on the
retained labels. Their linear combination is exactly the input minus
the residual. Suppose b is the column at the new pivot label e and
a is the input being reduced. Subtract a multiple of the residual of
b from the residual of a. Add the same multiple of the unit vector
at e minus the stored coefficients of b to the coefficients of a.
Forgetting the coefficients gives the original pivot scan step for
step. Thus the residual vanishes exactly on the input span. There
the coefficients are unique by independence of the retained labels.

For each remaining label e, form the unit vector at e minus the
coefficients recovered for column e. These are the rows of the
[computed dual](../../Applications/Matroid/ComputedDual.lean), stored
as vectors. The explicit enumeration indexes storage. The covering
list determines the pivot order, and removing duplicates from the
free labels keeps their last occurrences. The rows restrict to the
identity on the free labels. On the pivots they read the negative
transpose of the recovered coefficients. Each row is a dependency.
A dependency vanishing on the free labels is supported on independent
columns, hence zero. Injectivity of restriction bounds the dimension
by the number of free labels, proving that the rows span the kernel.

This argument also covers redundant rows in the input. Dualizing twice
recovers the original row space by double orthogonality. Presentations
can have different orders and even different row counts. For a linear
code given by a generator matrix, the computed dual is a parity check
matrix. The [binary example](../../Examples/MatroidComputedDual.lean)
recovers the single equation that the sum of three bits vanishes.

For odd containing counts on spanning columns, prepare the table and
its runtime row count together. This avoids replaying elimination to
obtain the dimension for subsequent scans. Each cost vector may have
its own covering list, with exact agreement on the selected set even
for ties. For the same 16-label inputs as above, first add the preceding
row to each row after the first, simultaneously. This invertible lower
bidiagonal transformation preserves dependencies and makes the pivot
block nonsystematic. The checked executions compare the prepared and
block answers at seven cyclic shifts of the costs.

| Rank | Preparation alone (ms) | One block (ms) | One with preparation (ms) | Seven block (ms) | Seven with one preparation (ms) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 5.81 | 15.89 | 21.23 | 112.69 | 121.86 |
| 8 | 9.95 | 23.97 | 17.90 | 169.40 | 66.30 |
| 12 | 12.09 | 32.83 | 14.64 | 231.14 | 29.61 |

At rank 12, most of the cost of one prepared solve is the initial
elimination. Reusing it pays off here. At rank 4 the direct block
wins even over seven solves. These measurements describe these inputs
and interpreter only. Use the same interpreter protocol as above after
building the computed dual example. The zero count measures preparation
by reading the size of the returned array.

```lean
import Examples.MatroidComputedDual
open Examples.MatroidComputedDual Applications.Matroid.ColumnReduction
def sample (r s n : ℕ) (block : Bool) : List (List ℕ) :=
  if n = 0 then
    let xs := (List.finRange r).map Sum.inl ++ (List.finRange s).map Sum.inr
    [[(prepareDual finSumFinEquiv (input r s) xs).1]]
  else runMany r s n block
def main : IO Unit := do
  for (r,s) in [(4,12),(8,8),(12,4)] do
    for (n,b) in [(0,false),(1,true),(1,false),(7,true),(7,false)] do
      let answer := sample r s n b
      let args ← IO.mkRef (r,s,n,b)
      let mut times := #[]
      for _ in [:11] do
        let (a,c,m,t) ← args.get
        let start ← IO.monoNanosNow
        let actual := sample a c m t
        let finish ← IO.monoNanosNow
        unless answer == actual do throw <| IO.userError "unstable result"
        times := times.push (finish - start)
      IO.println (r,n,b,(times.qsort (· < ·))[5]!)
```

### Codewords with known erasure positions

Let H be a parity check matrix, E the erased labels and y the received
word with zeros at E. The [decoder](../../Applications/Matroid/Erasure.lean)
reduces −Hy against the columns indexed by E. Any completion differs
from y only at E, so its correction must express −Hy in these columns.
A nonzero residual rules this out. Otherwise the stored coefficients
give a correction, and adding the fundamental dependency of a rejected
label gives a second completion if one exists. Changing the supplied
values at erased positions leaves even the chosen witnesses unchanged.

On the partial list E the computed dual rows span the dependencies
supported in E. This is the shortened code, with zeros retained on
the complementary labels. Translating it by one completion gives all
completions. The identity block on the distinct free labels gives the
dimension d, hence q^d choices over a field with q elements. In the
[three-bit parity example](../../Examples/MatroidErasure.lean), erasing
one bit twice leaves one completion. Erasing all three bits leaves
four, of which the decoder returns two as evidence of ambiguity.

The remaining coordinates determine every codeword precisely when
the erased columns are independent. To [maximize the weight of a safe
set](../../Applications/Matroid/ErasureChoice.lean), replace negative
weights by zero, negate, run minimum basis selection and discard labels
of original weight at most zero. Every independent competitor extends
to a basis whose clipped weight is at least the original competitor's
weight. Filtering the selected basis preserves its clipped weight.
This proof uses a full-row-rank check matrix. Starting with a generator,
the computed dual supplies one even when the generator has redundant rows.

### Code minors on the surviving labels

For a linear code C over a field, retain a subset S of the finite
label set. [Puncturing](../../Applications/Matroid/CodeProjection.lean)
takes the image of C under coordinate restriction. Shortening takes
only words supported on S, then drops the known zeros. Its inverse
on that image extends words by zero, so the shortened code on S
is linearly equivalent to the decoder's ambient shortened code.
Two successive projections of the same kind agree with projection
to the surviving subset via the canonical equivalence of label types.

Restriction is [adjoint to extension by zero](../../Applications/Matroid/CodeDuality.lean)
for the bilinear dot product. Thus the annihilator of the puncture
is the shortening of the annihilator, and conversely. If M is the
coordinate matroid of C and T is the complement of S, the
[dimensions](../../Applications/Matroid/CodeRank.lean) are

* dim puncture(C,S) = rank M(S),
* dim shortened(C,S) = dim C − rank M(T).

For a parity check matrix H the [ambiguity dimension](../../Applications/Matroid/CodeErasure.lean)
on S is |S| minus the dimension of the span of the columns of H
labelled by S. This holds with redundant rows and repeated erasure
labels. A consistent observation over a field of q elements has
q^d completions for ambiguity dimension d. Reading the stored
partial dual only on S generates the actual shortened code there.

The [coordinate matroids](../../Applications/Matroid/CodeMinors.lean)
are the restriction to S and the contraction of T, respectively,
both on the subtype S. As shortening is contained in puncturing,
these two subspaces agree exactly when deleting T and contracting T
give the same matroid. For one removed label this covers loops and
coloops. The [field comparison](../../Applications/Matroid/FieldMinors.lean)
for #1294 proves equality of actual subspaces in all four cases,
for weak and strong coordinates. Restricting a maximal minor keeps
its determinant. Signed duality and adjointness then identify insertion
with shortening.

In the [rational tests](../../Examples/MatroidCodeMinors.lean)
deleting the last label from the line generated by (1,−1,0) leaves
opposite symbols. On this pair, shortening to one label gives zero
while puncturing to it retains a nonzero word. The repeated erasure
list (0,1,0) with two identical check rows has ambiguity dimension one.

### Minimal states across a code cut

Fix a linear code C over a field and partition the labels into S and T.
Read S first. Write P(S) for the projection of C to S and D(S) for
the shortened code there. The [state space](../../Applications/Matroid/CodeState.lean)
is P(S) / D(S). Two feasible partial words sharing even one continuation
differ by a word whose extension by zero lies in C. Conversely adding
such a word preserves every completion. Thus the quotient identifies
exactly the feasible prefixes with equal sets of continuations.
An infeasible prefix has empty continuation set. The total observation
returns `none` for it and `some` of a quotient class otherwise.

[Complementary states](../../Applications/Matroid/CodeConnectivity.lean)
are linearly equivalent by pairing the two states of the same word.
For any linear check H with kernel C, the [partial syndrome](../../Applications/Matroid/CodeSyndrome.lean)
applies H to the extension by zero of a feasible prefix. Its kernel
on P(S) is D(S), so its reachable image represents the quotient.
The complementary contribution is its negative. Redundant check
rows need no special treatment.

On finite labels the state dimension is

```
dim P(S) − dim D(S) = dim P(S) + dim P(T) − dim C
                     = r(S) + r(T) − r(E).
```

Here r is rank in the coordinate matroid. Duality exchanges shortening
and puncturing with orthogonal complements, preserving the dimension
difference. We use [Kashyap’s connectivity convention](https://arxiv.org/pdf/0705.1384#page=4)
with no additive constant.

For an ordering of all labels, a [trellis](../../Applications/Matroid/CodeTrellis.lean)
accepts words labelling complete paths. At each cut choose a path for
one word per quotient class. If two paths share a vertex there, joining
the first prefix to the second suffix gives an accepted word. This
forces equality of their states, even in a nondeterministic trellis.
Conversely, take the quotient spaces themselves as vertices and keep
the edges witnessed by codewords. A path prefix can be completed by
any codeword through its last vertex, by induction using the same
joining criterion. Thus local edges introduce no extra words. The
endpoint stages each have one vertex and the next vertex is unique
given a vertex and a symbol whenever that transition exists.

This gives the [optimal peak vertex count](../../Applications/Matroid/CodeTrellisWidth.lean)
q^w over a field of q elements, where w is the maximum connectivity
of a prefix in the specified order. It counts feasible vertices and
uses missing transitions for rejection. Compare [Forney, §10.2.2](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/bb895c1dee9ce0b39d6846e0aa984981_MIT6_451S05_FullLecNotes.pdf#page=136)
on simultaneous minimality. Optimizing the order and running a
decoder are separate questions.

[The binary repetition example](../../Examples/MatroidCodeTrellis.lean)
uses two identical parity checks. Its two middle states are necessary.
At the end both valid words occupy one state and a nonconstant word
is rejected. Other examples test the empty path, a loop, a coloop
and a cut separating parallel labels.

### Minimum-cost binary decoding

For a parity check with columns v, a partial syndrome at a cut S must
lie in the [intersection of the column spans](../../Applications/Matroid/SyndromeSpan.lean)
on S and its complement. Conversely, take a word supported on each
side yielding the same syndrome and subtract them. This produces a
codeword realizing that state. Between feasible states z and z′,
[the edge labelled b at coordinate e](../../Applications/Matroid/SyndromeTransition.lean)
exists exactly when z′ = z + b v(e). The reverse implication glues the
earlier prefix, the single symbol and the later suffix. These facts
hold over arbitrary fields.

[Independent coordinates](../../Applications/Matroid/SyndromeBasis.lean)
come from applying the partial check to a computed basis of the code,
then retaining independent projected rows. Stored elimination recovers
the unique expansion supported on those rows. Their number is exactly
the cut dimension d. The [binary decoder](../../Applications/Matroid/SyndromeDecoder.lean)
uses full syndrome vectors as keys so each update needs only addition
of a scaled check column. It stores only reachable and completable keys.

Use `prepare` once for the check matrix, label order and enumeration.
Pass the resulting layers to `run` for each symbol cost function and
use `result` with the same enumeration. The combined `decode` accepts
an order as a list. Its theorem assumes that each label occurs exactly
once. The enumeration fixes the positions in the returned vector and
can differ from the scan order.

Each step tries 0 then 1 for each predecessor, filters by membership
in the span of the remaining columns and keeps the least signed cost
per key. For a tie the first candidate in this list wins. The right
fold assigns key positions by scanning from the end and replaces a
winner in place. This is a deterministic table convention without a
claim of lexicographic minimality. A winning node shares a list of
previous choices with its predecessor. Backtracking reads the final
chain once to fill the output vector.

[The invariant](../../Applications/Matroid/SyndromePaths.lean) has two
directions. Each retained history extends to a codeword. For every
codeword a retained history at its syndrome costs at most as much so
far. At the last cut only the zero syndrome survives. Since the zero
word always exists, [the final table has exactly one entry](../../Applications/Matroid/SyndromeOptimal.lean)
and backtracking returns a globally optimal word. Assigning unit cost
to each disagreement gives [minimum Hamming distance](../../Applications/Matroid/SyndromeHamming.lean).
This is a finite layered version of weighted path optimization with
minimum and addition. Each transition advances one label, so there
is no need for the closure over epsilon cycles in
[#875](https://github.com/VladimirMarko/conaled/issues/875) under #681.

#### Work per ordering and per observation

For n symbols and r checks, preparation runs one stored reduction on
each proper suffix. At most m = min(n,r) pivots are kept per suffix.
One reduction of a column or test vector performs at most m pivot
updates, each tabulating r residual and n coefficient entries. Thus
preparation scans n(n−1)/2 suffix columns, with O((m+1)(r+n+1))
entry operations per column, including the pivot search. This counts
field operations and indexed reads and writes with constant-time
access to input entries and label indices. It excludes the optional
computation of an independent basis at each cut.

[The checked counts](../../Applications/Matroid/SyndromeWork.lean) give
exactly 2^d live nodes and N = 2·2^d candidates to test at a nonterminal
cut. The retained lists use at most N(N−1)/2 vector equality tests
during insertion. Each equality inspects at most r entries. Thus one
observation costs O(N(m+1)(n+r+1) + N²(r+1)) operations at that step
under the same model with unit cost for score addition, comparison and
symbol cost lookup. The pass also follows n predecessor links at the
end. These estimates describe the algorithms, without a machine-time
bound on allocation, arbitrary-precision arithmetic or vector updates.

[The executable tests](../../Examples/MatroidSyndromeDecoder.lean)
exercise duplicate and zero checks, a tied nearest word, all single
errors on a repetition triple, no checks and no symbols. One parity
check on 64 labels bounds d by one in every order. A signed cost
instance therefore needs at most four candidate tests per step even
though the unconstrained assignment space has 2^64 elements.

#### Choosing a label order

[Subset search](../../Applications/Matroid/SubsetOrder.lean) stores the best
value and a witnessing list for each remaining set S. Delete a first label
x and prepend it to the best list for S ∖ {x}. All successors have smaller
numeric masks. For the ordinary search the update depends only on S and is monotone in the tail
value, so it suffices to update the cheapest tail once. The first minimum tail
in the supplied label enumeration wins ties. [Row correctness](../../Applications/Matroid/SubsetOptimal.lean)
and the [table invariant](../../Applications/Matroid/SubsetWork.lean)
compare against every permutation. [Reconstruction](../../Applications/Matroid/TrellisOrder.lean)
gives a list or a bijection from positions to labels. The supplied
enumeration fixes the bit positions even when the new scan order differs.

The [cut dimension](../../Applications/Matroid/TrellisDimension.lean) is
the sum of the ranks on S and its complement minus the full rank. This
is the dimension just **before** reading x. Complement symmetry allows
the recurrence to use remaining labels, even though a decoder stores
prefix states. Both objectives start at zero on the empty set. For
nonempty S and best tail value t the [updates](../../Applications/Matroid/TrellisCost.lean) are

* maximum of d(S) and t for peak dimension,
* 2·2^d(S) + t for total binary candidate tests.

The final cut has dimension zero and contributes no tests.
[Peak optimality](../../Applications/Matroid/TrellisPeak.lean) includes
every competing order and every finite trellis presenting the code
over a finite field. [Total work](../../Applications/Matroid/TrellisCandidates.lean)
counts the candidates entering the suffix feasibility filter in this
binary decoder. It excludes preparation and winner comparisons. Changing
the symbol costs can change winners but leaves the candidate count
unchanged. After the order is chosen, decoding minimizes signed word cost.

One run has 2^n rows, at most n·2^n predecessor reads and one chosen list
node per nonempty mask with shared tails. There is one full rank computation
and two rank computations per nonempty mask. Each pair scans n columns
in total. With r rows, at most min(n,r) pivots each tabulate r entries
per scanned column. Constructing a complement by list membership takes
O(n²) label comparisons per mask. Thus a bound for one search is
O(2^n·(1+n²+n(r+1)(1+min(n,r)))) operations given constant costs for
field operations, index and label operations, mask operations, array
access and amortized append, and arithmetic on the prices. This counts
logical operations and excludes the bit costs of large integers.
The exponential table is intended for small codes.

[Compatibility](../../Applications/Matroid/TrellisChoice.lean) requires
care. A smaller peak in a tail can be hidden by a later maximum.
Keeping a single lexicographically best pair at each subset could lose
a cheaper tail. First minimize the peak, then charge a penalty at every
cut exceeding that optimum. One more than the total tests of the first
witness suffices. The second optimum is then the least work at minimum
peak. A strict gap above the unrestricted work minimum is equivalent
to the absence of a common optimum.

[Small executable examples](../../Examples/MatroidTrellisOrder.lean)
include two orders of peak one with 12 and 10 tests and compare the
actual output of dual presentations. [The 17-column experiment](../../experiments/trellis-order/Conflict.lean)
uses binary columns 1, 2, 4, 7, 3, 5 written in bits with multiplicities
5, 5, 2, 2, 2, 1. Replay from the development shell after building
`Examples.MatroidBlockOrder` with the full search or the block search

```bash
lake env lean --run experiments/trellis-order/Conflict.lean
lake env lean --run experiments/trellis-order/Conflict.lean blocks
```

The experiment checks the recovered permutations and reruns the decoder.
It tests for peak two, 102 tests at minimum peak and 98 unrestricted at
peak three. These numerical checks use the executable solver. The general
optimality and incompatibility theorems are kernel checked.

[Kashyap](https://arxiv.org/pdf/0705.1384#page=2) identifies the width
objective with matroid pathwidth and establishes hardness over each fixed
finite field. We use connectivity without adding one. [Kiely and
coauthors](https://doi.org/10.1109/18.556665) compare several trellis
complexities and study uniform optimality by dominance of profiles.
Here the binary test total is twice the total number of states of the
minimal trellis excluding its single terminal state. The two scalar
objectives address a narrower question than profile dominance.

### Grouping parallel and series blocks

A repeated column can contribute a state even when the simplified
matroid has width zero. For example, two copies of a nonzero column
give ranks one on both sides of their internal cut and total rank one.
A single copy has no internal cut. We need to retain these charges
when reducing the order search.

Partition the labels by a map into classes. Suppose that whenever a
class meets both sides of a cut, moving any members of that class
between sides cannot increase its value. [`CutBlocks.group`](../../Applications/Matroid/CutBlocks.lean)
turns any duplicate-free full order into a permutation of whole classes,
with any prescribed internal order. The same output works simultaneously
for the sums of **all** nondecreasing natural-valued functions of the cut
value. We count the cut immediately before each label, with the suffix on
the right. Including the final empty suffix adds a constant to every sum.
In particular, counting cuts above a threshold controls the maximum.

Here is the [merge step](../../Applications/Matroid/CutMerge.lean).
Take two runs of one class with a middle word between them. Compare the
cuts just after the left run and just before the right run. Both split
the class. If the first is cheaper, bring the right run beside the left.
Pair the cuts before corresponding labels. All moved copies previously
paid the second value and now pay the first. The cuts in the middle word
can only improve since they originally split the class. For the opposite
move pair cuts **after** each label instead. The [endpoint identity](../../Applications/Matroid/CutSums.lean)
converts this comparison back to the original convention. Neither move
breaks any intervening run. Each merge reduces the number of blocks by
one. Adjacent swaps within a block preserve every charge since the only
changed cut splits the class in both orders.

For [`TrellisOrder.group_le`](../../Applications/Matroid/TrellisBlocks.lean)
the ground is the entire finite coordinate type of a linear code over a
field. Each fibre may separately satisfy mutual singleton closure in the
coordinate matroid or its dual. This includes subsets of parallel classes,
series classes, blocks of loops, blocks of coloops and singletons. The
map enforces disjointness. Empty fibres never appear. At a split, each
side already spans the entire class, so the two new ranks cannot rise.
Duality preserves state dimension at each cut, allowing the choice of
side of the duality to vary by class. A [six-coordinate example](../../Examples/MatroidCutBlocks.lean)
combines a repetition code and a single parity check over any field.

[Kashyap’s reordering argument in §3](https://arxiv.org/pdf/0705.1384#page=9)
uses closure in a graph construction with doubled edges to control width.
The grouping result here also controls the decoder test sum and all
penalized prices. It establishes the reduction to block orders. A search
over these orders still has to account for every internal cut.

#### Charging a chosen block

[`optimizeBlocks`](../../Applications/Matroid/BlockOrder.lean) takes
enumerations of labels and classes, a list of labels per class, a matrix
of checks and an objective. For the optimality theorem the lists must
enumerate exactly the nonempty fibres without repetition, and the tag map
must satisfy the mixed closure condition above on the dependency code.
[`mixed_of_columns`](../../Applications/Matroid/BlockChoice.lean) supplies
it for equal columns by passing to the row space. The executable accepts
the lists directly. Callers establish these hypotheses separately.

For a subset of classes S, consider each possible first class b. Read the
best tail for S ∖ {b}. If b has k labels, charge that tail for k − 1 copies
of the cut just after the first label of b. At each of these cuts b has
labels on both sides, hence the split condition in both directions makes
their dimensions equal. [`many` and `block_score`](../../Applications/Matroid/BlockCharge.lean)
justify using one maximum or multiplying the additive charge, with the
penalty included for every violation. Singletons skip this query.
Minimize the adjusted tail costs. Finally charge the boundary of S once.

[`Charges`](../../Applications/Matroid/SubsetOptimal.lean) requires the
common and individual steps to preserve tail inequalities and depend on
the remaining labels only through their multiset, with the selected head
fixed for the individual step. The original search uses the identity as
the individual step. [`solve_charged`](../../Applications/Matroid/SubsetWork.lean)
reuses the same array invariant. The table holds a class order at each
mask. Expand the winning list to recover a label permutation.
[`blocks_eq`](../../Applications/Matroid/BlockOrder.lean) gives equality
of optimal values with the full search, allowing different orders on ties.
For minimum work at minimum peak, the full search uses the tests
of its peak witness plus one. The block search uses n·2·2^w + 1,
since each of the n cuts has dimension at most w in that witness. [`blocksAtPeak_eq`](../../Applications/Matroid/BlockChoice.lean)
compares their actual constrained minima even when those penalties differ.

For m classes on n labels one optimization uses 2^m entries, at most
m·2^m predecessor reads, a full rank computation and a pair of rank
computations for each nonempty mask. Each choice of a nonsingleton
block adds one further pair. Each pair partitions the n original labels,
including multiplicities, between two elimination inputs. List expansion
and complement construction can take O(n²) label operations per pair.
These counts assume supplied fibre lists and exclude the cost of
constructing them, large integer bit costs and decoder execution.
The block search at minimum peak runs twice. Choosing its penalty needs
no additional rank queries. The driver also evaluates the expanded orders
independently to check the results.

The [six-class instance](../../Examples/MatroidBlockOrder.lean) checks
the partition and both comparisons with the 17-label search. The driver
checks 98 tests at width three and 102 at minimum width two by execution.
The block run uses 64 entries per search in place of 131,072.

#### Choosing under a state budget

[Choose an order](../../Applications/Matroid/TrellisCap.lean) with
`chooseAt p (optimize p v) w`. The result is either `none` or an entry
containing the order and its candidate count. For a valid partition
meeting the mixed closure condition, substitute `optimizeBlocks p q parts v`.
The searches agree after mapping the result to its count. They may
choose different orders. For a positive budget B of states per cut use
w = B.log2, since `Nat.le_log2` gives d ≤ w exactly when 2^d ≤ B.
Reject zero before conversion. Even the empty word has one state.
The budget covers the trellis state count only. It excludes planner
memory, the sizes of state records and candidate buffers.

One search with `widthCap n w` suffices. At most n·2·2^w tests occur
on any feasible permutation. A single violation costs more than this
entire bound, so the minimum price exceeds the bound exactly when no
order fits. On success penalties vanish. The order minimizes the
actual test count for every fee function. `decodeAt` also minimizes
signed word cost and returns a word in the dependency space. These
guarantees need `ExactSearch`, supplied by `exact_full` or `exact_blocks`.

The [checked example](../../Examples/MatroidCappedOrder.lean) derives
the `BestAt` specification used below. It exercises empty input, zero
rank and both planners on three labels. On the seventeen labels the
target has bits 0 and 1 set. Their columns coincide so the target is
feasible. Charging −1 per match and +1 per mismatch makes it the unique
optimum at −17. Width one is infeasible. Width two gives 102 tests,
width three gives 98, and both return that target.

Each cap uses 2^k planner entries and at most k·2^k predecessor reads
by [build_size and reads_le](../../Applications/Matroid/SubsetWork.lean),
where k is 6 for blocks or 17 for individual labels. Each transition
can involve rank computations as described above. The penalty itself
uses arithmetic on integers of size proportional to w plus the bit
length of n. Candidate counts exclude all planning and do not predict
wall time. The standard build replays the six-block version. To repeat
the full search after building the example run

```bash
lake env lean --stdin <<'LEAN'
import Examples.MatroidCappedOrder
open Examples.MatroidCappedOrder Examples.MatroidBlockOrder Applications.Matroid.TrellisOrder
#eval replay (optimize p columns)
LEAN
```

#### An unbounded additive gap

When labels in a class have identical columns, rank queries can also
discard repeated copies. [`repeated_dimension`](../../Applications/Matroid/RepeatedColumns.lean)
uses the images of the two sides under the class map. Each side supplies
its own set of representatives. At the boundary between blocks these
sets are complementary. Inside a block they overlap in the current class.
[`repeated_price`](../../Applications/Matroid/RepeatedPrice.lean) evaluates
an entire block order from these ranks and the multiplicities. It needs
only representatives, a full list of classes and the sizes. Its proof
uses exact nonempty fibres on a finite label type and an order without
repeated classes. The ranks can include loops and redundant rows.

Take the same six columns 1, 2, 4, 7, 3, 5 as in the executable test,
with multiplicities m, m, 2, 2, 2, 1 for any m ≥ 2. Write t = m − 2.
There are 2t + 11 labels. Every block order has constant width as t varies.
Its work has the form a + t·s, because each new internal cut contributes
the charge at the existing split. The [finite certificate](../../Examples/MatroidGapLines.lean)
checks all 720 permutations by kernel reduction with the column solver.
Every width is at least two. The certificate gives four bounds on each
line.

* a ≥ 66
* a + 2s ≥ 90
* s ≥ 8
* s ≥ 12 when the width is at most two

The first two bounds control t from zero through two. From two onward,
the second and third give a lower bound of 74 + 8t. At width two the
first and fourth give 66 + 12t for every t. Two orders attain the lines.

| Order of column blocks | Width | Candidate tests |
| --- | ---: | ---: |
| 3, 7, 4, 5, 2, 1 | 2 | 66 + 12t |
| 2, 5, 7, 3, 4, 1 | 3 | 74 + 8t |

[Expansion and grouping](../../Examples/MatroidGapFamily.lean) transfer
these statements to all labelled orders. Thus the unrestricted minimum
is the smaller of the two lines. The [exact gap](../../Examples/MatroidTrellisGap.lean)
at minimum width is max(0, 4m − 16). In particular m = 5 gives 102 and 98
by proof. The larger width buys arbitrarily many fewer candidate tests
as the family grows. The ratio of these two minima tends to 3/2.
The theorem counts the binary decoder’s candidates independently of
symbol costs. It makes no comparison of elapsed times.

### One more dimension and an unbounded ratio

For every natural number k there is a binary dependency code of minimum
width r with a single order of width r + 1 that uses fewer than 1/k as
many candidate tests as **every** minimum-width order when k is positive.
[`unbounded_ratio`](../../Applications/Matroid/TrellisRatio.lean) states
the strict inequality by multiplication, for arbitrary storage layouts
and signed symbol fees. [A concrete instance](../../Examples/MatroidTrellisRatio.lean)
takes r = 18 and k = 13. This is a proof by bounds. No enumeration of
those permutations is needed.

Take r = 2s with s positive. In a binary space of dimension r + 1 let A
be the span of the first r coordinate axes and B the kernel of total
parity. Changing the last basis vector by adding the first gives the
equivalent description by parity of the first r coordinates.
The [column family](../../Applications/Matroid/TrellisPlanes.lean) has
two copies of every vector of each plane, including zero, and M extra
copies of each of the first r axes. Intersection vectors occur four
times. The repeated labels are essential to the argument.

* At a cut with spans U and W the dimension d satisfies
  d + r + 1 = dim U + dim W. Placing the extra copies and A before B
  gives width at most r, since one side always lies in a plane.
* [Forced separation](../../Applications/Matroid/TrellisSeparation.lean)
  works over any field given exact support on two spanning hyperplanes
  and a backup label for every column. In an order of width at most r,
  consider the first step where the prefix spans the whole space.
  Its new column was outside the previous span, so a copy remains in
  the suffix. The suffix span is unchanged and now has dimension at
  most r. This span and the preceding prefix span are both proper and
  cover A and B. A subspace covered by two subspaces lies in one of
  them. Maximality forces the two spans to equal A and B in some order.
  The cut after the step therefore has dimension r.
* Read from the A end. [Reversal](../../Applications/Matroid/TrellisPosition.lean)
  preserves total work by complementing cuts and exchanging equal
  endpoint contributions. Just before the prefix first spans A, some
  axis is missing. All M extra labels for it are still ahead. At least
  M − 1 of them occur strictly after the crossing label. Before each
  such label the prefix spans A and the suffix contains a spanning
  set for B and that axis outside B. Each cut has dimension r. The
  [lower bound](../../Applications/Matroid/TrellisHeavy.lean) is
  2(M − 1)·2^r and applies to any equally repeated spanning family
  in A outside B.

For comparison, place the extra copies for s axes first and those for
the other s last. Put the 4·2^r original labels between them. At an
extra label the nearer end has rank at most s. In the middle the
ambient dimension bounds d by r + 1. Total tests are at most
2rM·2^s + 2^(2r+4). Set M = 2^(2r+3). The lower bound is at least
M·2^r and the upper bound is at most M·(4s + 2)·2^s. Taking
2^s > (k + 1)(4s + 2) gives the strict comparison. It also forces the
wider order to have width exactly r + 1, since it beats every order
of width r.

[Kiely and coauthors](https://doi.org/10.1109/18.556665) give conditions
for simultaneous optimality of several trellis measures via bounds from
the dimension/length profile. Here we exhibit a family where minimizing
the maximum state dimension can be arbitrarily costly for the total
state count with the terminal state omitted. Our decoder tries both bits
before filtering, so this total is multiplied by two. Counts of feasible
edges, allocations and elapsed decoding times are separate questions.

### A quantitative gap with distinct columns

Do parallel or series pairs explain the gap? The
[quantitative theorem](../../Applications/Matroid/TrellisCloudRatio.lean)
gives a simple and cosimple binary example for every integer a ≥ 12.
Write N for the length and T(w) for the **minimum** number of candidate
tests among orders of width at most w. For w = 10a + 1 the code satisfies

* w is the minimum width and T(w) > 2^a T(w+1),
* N ≤ 2^(7a), so the factor also exceeds the seventh root of N,
* the minimum nonzero dependency weight is three and every nonzero
  dual word has weight at least 2^(6a+1).

[`Gap` and `BestAt`](../../Applications/Matroid/TrellisCloudRatio.lean)
include existence of both optimizers. Every optimizer at the higher cap
uses the additional dimension. The proof applies to any layout and
signed fees. The [examples](../../Examples/MatroidSimpleTrellis.lean)
include width 121 and a factor greater than 4096. These are estimates
for the optimal counts. We do not compute the exponentially long words.

#### Geometry of the support

Start with the previous A and B in dimension r + 1, where s = 2a and
r = 2s. Add a shared space T of dimension t = 3s + 1. The enlarged
planes have dimension r + t. For each of the first r axes and one
additional direction in B outside A, take the space spanned by that
direction and T. Use all nonzero vectors in these r + 1 spaces and in
the two **original** planes. Each distinct vector has one label.
[Projection and section](../../Applications/Matroid/TrellisCloud.lean)
keep the original planes separate from their enlargements.

A cover by two proper subspaces must contain each entire local space
on one side. Both sides must contain T, since otherwise the other side
would contain every lifted axis space and span the ambient space.
The core planes then force the two enlarged planes on different sides.
[`LocalCover.rigid`](../../Applications/Matroid/TrellisCloudRank.lean)
only uses this covering property of each local space. The connection
with [intersecting codes](https://arxiv.org/abs/2406.04034) suggests
testing sparser local sets that still resist a cover by two hyperplanes.

At the first spanning step take a linear form vanishing on the old
prefix and nonzero on the new column x. In a local space of dimension
at least three through x, its kernel contains distinct nonzero u and v.
The three remaining points x + u, x + v and x + u + v sum to x.
[`Thick.backup`](../../Applications/Matroid/TrellisBackup.lean) thus
supplies [suffix preservation](../../Applications/Matroid/TrellisSeparation.lean)
without copies. Three nonzero collinear projective points give the
matching primal weight of three. A nonzero dual word meets some lifted
axis space in half its vectors. The [weight criterion](../../Applications/Matroid/TrellisSimple.lean)
applied to the code and its dual proves simplicity on both sides.

#### Counting the expensive cuts

Before spanning the enlarged A, the prefix misses part of some lifted
first-axis space. Neither that prefix nor the enlarged B contains this
space. Translating the common kernel of two separating forms gives at
least a quarter of the space outside both. That gives at least
2^(t−1) [distinct labels](../../Applications/Matroid/TrellisCloudCount.lean)
there. [`RigidCover.spread_bound`](../../Applications/Matroid/TrellisHeavy.lean)
charges at least 2^(t−1) − 1 of them at full plane dimension.

For the other order put s lifted first axes and the additional direction
at the front, the remaining s lifted axes at the back. The end ranks
are at most s + 1 + t. Even with overlaps, [`two_ends_work`](../../Applications/Matroid/TrellisCloudOrder.lean)
bounds the total by N·2·2^(s+1+t) plus 2^(r+1)·2·2^(r+t+1) for the
original planes. Taking t − r = s + 1 makes this middle contribution
small compared with the lower bound. The estimates give every factor k
with k·32(s+1) < 2^s, including 2^a. The fixed primal distance is the
limitation of this construction.

### Growing both distances

The [sparse construction](../../Applications/Matroid/TrellisSparseBounds.lean)
answers [#1438](https://github.com/VladimirMarko/conaled/issues/1438).
Put s = 2^a for a ≥ 12. For every d ≥ 2 with 8ad ≤ s there is a binary
dependency code on at most s⁷ labels with

* minimum width 4s and T(4s) > s T(4s+1),
* primal distance greater than d and dual distance at least d.

Thus both distances can grow on the scale of width divided by its
logarithm while the guaranteed ratio grows linearly in width. The
[checked client](../../Examples/MatroidSparseTrellis.lean) gives any
requested distance and factor, and excludes a zero code on either side
by positive width and duality. At width 16384 it gives d = 42 and a
factor above 4096. As above, T is the attained minimum number of decoder
candidates before filtering. Both optimizers at the two caps exist.
All optimizers at the higher cap use it. This comparison concerns
neither feasible edge counts nor execution times.

#### Greedy construction

Use r = 2s and a shared T-space of dimension r. The two original
planes and the r+1 lifted axis spaces each have dimension at least r.
Keep a single growing set S of **all** columns. [Forbid](../../Applications/Matroid/TrellisAvoid.lean)
every sum of up to d earlier columns, including zero. Allowing repeated
terms and padding with zero gives at most (|S|+1)^d forbidden points.
Any nonempty zero sum of at most d distinct columns would have been
prevented when inserting its last member. This checks dependencies
spanning multiple blocks as well as those within one block.

For a local space W of dimension b, consider all pairs of ambient
linear forms whose restrictions to W are nonzero. Each pair misses
both kernels simultaneously on at least 2^(b−2) points by the common
kernel argument above. The size bound leaves at most 2^(b−3) points
forbidden. [Double counting](../../Applications/Matroid/TrellisHit.lean)
the remaining incidences gives an allowed column hitting at least
one eighth of the outstanding pairs. Start with at most 2^(2(4s+1))
pairs. Every eight choices more than halve the count unless already
finished. A batch thus costs at most L = 8(2(4s+1)+1) columns. The
proof is finite and can use any fixed enumeration to break ties.
The Lean definitions are noncomputable. Enumerating all pairs would
be expensive even for the smallest parameters here.

[Repeat](../../Applications/Matroid/TrellisBlocksSparse.lean) d times
on each core plane, then s⁴ times on each lifted axis space. Each batch
contributes a fresh witness outside any two subspaces missing part of W.
One witness suffices for forced separation. Two allow us to lose the
newly spanning label x. If the other labels outside the preceding
prefix span failed to span x, take that prefix span and the span of
those other labels as the two subspaces. Both miss x in its local W,
but at most x lies outside both. Taking the same kernel twice gives
at least d nonzero entries of any nonzero dual word.

The [assembly](../../Applications/Matroid/TrellisSparse.lean) uses at most
N = 2dL + (2s+1)s⁴L columns, with N+1 ≤ s⁷ and 8(N+1)^d ≤ 2^(2s).
At the minimum width the missed axis gives at least s⁴−1 expensive
tests of whole layers, each contributing 2·2^(4s) candidates. Splitting
the axes between the ends leaves at most 2dL middle columns. The wider
order costs at most N·2·2^(3s+1) + 2dL·2·2^(4s+1). Multiplying by s
still leaves this below the lower bound.

#### Comparison with intersecting codes

[Borello, Schmid and Scotti, Theorem 2.6](https://arxiv.org/pdf/2406.04034#page=6)
identify the two-hyperplane condition with intersection of supports of
nonzero words of a nondegenerate generator code. Here the local generator
code is the row code. Using every point in a local space, as in the
previous construction, immediately supplies the intersection property
but also introduces dependent triples. The greedy construction keeps
that property while excluding short sums globally.

The issue's random alternative also works on paper. For local dimension
r, take B blocks of 16r independent uniform labels each, in the proposed
ambient dimension 2r with shared dimension r−1. For N = 16rB, a union
bound gives failure probability at most

    B · 4^r · (3/4)^(16r) + 2^(−r) · ∑_{1 ≤ j < d} binom(N,j).

The first term counts pairs of local forms. For the second, expose
all but one column in a proposed dependency. At most one of its 2^r
possible values completes the sum. Two core blocks per plane suffice
because every nonzero local form's support spans that space, or a
second form would annihilate it. Thus the dual distance is at least r
and deleting one label leaves a whole block. With s³ blocks per axis,
N grows as r⁵ and d = floor(r/(6 log₂ r)) works for sufficiently large r.
The axis lower bound then grows as s³ times the layer cost, while the
middle has only O(r) columns and the end contribution is exponentially
discounted. The deterministic argument above avoids probability and
checks explicit finite parameters in Lean.

### Binary masks and duality

For [odd counts on finite full binary ground](../../Applications/Matroid/BinaryOptimization.lean),
use the dual circuit span for forbidden labels and the circuit span
for required labels. [Two parallel labels](../../Examples/MatroidOptimization.lean)
with costs −3 and −1 start both forbidden. Greedy removes the latter.
With three parallel labels of zero cost, changing two prohibitions
from the empty set is optimal even though the radical has dimension
zero. A single prohibition leaves an even count, so feasibility
still matters when extra changes are free.

### Recognizing symmetric exchange from minimum changes

For any feasible family on finite labels, [twist by S](../../Applications/Matroid/DeltaTwist.lean)
to obtain the changes D for which S ∆ D is feasible. The family is a
delta-matroid exactly when the following holds for every starting set.
The smallest changes are the bases of a matroid on all labels, and every
feasible change contains one of them.

Twisting preserves symmetric exchange. From a minimum member B of a
twist toward any member T, exchange a label in B ∖ T. Minimality rules
out a single removal and a double removal. The swap produces another
minimum member with fewer labels outside T. This proves both basis
exchange and the containment assertion.

Conversely, suppose every basis change is feasible and every feasible
change contains a basis at every start. Given feasible S and T, toggle
a differing label e in S. If that fails, restoring e is feasible while
doing nothing is infeasible. Thus the matroid at this new start has
a singleton basis. The change to T contains a basis, also a singleton,
giving the required second toggle. This implication even works on
infinite labels.

The [signed optimization argument](../../Applications/Matroid/DeltaOptimization.lean)
therefore applies to every finite delta-matroid. For nondegenerate
pairings the unique matroid at each start is the coordinate matroid
of the masked radical. Checking only one start would miss [a three-label
obstruction](../../Examples/MatroidDeltaTwist.lean). When only the empty
and full sets are feasible, the empty start has a matroid with all labels
loops, but one or two toggles cannot move from empty to another feasible set.

### Circuit vectors and the column kernel

Take spanning columns over a field on a finite enumeration of labels.
A [dependency](../../Applications/Matroid/DependencySupport.lean)
assigns a coefficient to each label so that the weighted columns sum
to zero. A set is dependent exactly when it contains the support of
a nonzero dependency. Extending a relation by zeros and restricting
back to its support connect the kernel condition with linear
independence on a set. Circuits are the minimal nonempty supports.

In any field subspace of functions, two vectors with the same minimal
nonempty support differ by a unit. Match one nonzero coordinate by
scaling and subtract. A nonzero difference would have strictly
smaller support. The [examples](../../Examples/MatroidDependencySupport.lean)
force the ratio for two parallel rational columns and show how adding
a loop coefficient gives a larger support that fails minimality.

Over the binary field the vector on each circuit is its indicator.
The [circuit span](../../Applications/Matroid/BinaryKernel.lean) therefore
lies in the column kernel, and both have dimension equal to the corank.
Thus the span is exactly the space of vectors pairing to zero with
every row-space vector.

### Decomposing dependencies inside their supports

In any field subspace of functions, start with a finitely supported
vector and [choose any nonzero coordinate](../../Applications/Matroid/MinimalVectors.lean).
Among vectors supported inside the original support and matching that
coordinate, choose one with minimal support. This support is minimal
even without the matching requirement. A nonzero vector on a strictly
smaller support could either be rescaled to match the coordinate or,
if zero there, be used to cancel another coordinate while preserving
the chosen one.

Subtracting the chosen vector strictly shrinks support. Iteration
gives a sum of at most as many minimal vectors as there were nonzero
coordinates. For [field dependencies](../../Applications/Matroid/DependencyDecomposition.lean)
each summand is supported on a circuit. Over the binary field subtraction
clears every label of the summand, so these circuits are disjoint.
For three equal nonzero rational columns the [dependency with coefficients
1, 1, −2](../../Examples/MatroidDecomposition.lean) has no such partition.
Every circuit is a pair, and the support has three labels.

### Overlap without cancellation

Over a linearly ordered field, call a vector y [conformal](../../Applications/Matroid/ConformalVectors.lean)
to x when every nonzero coordinate of y has the same sign as in x.
Equivalently, the ratio yᵢ / xᵢ is positive there. This compares the
signs given by the coefficient map to the sign tract.

For a nonzero x of finite support, choose a nonzero conformal vector
y in the same subspace with minimal support. Suppose a nonzero vector
z in the subspace has support strictly contained in that of y.
Scale z to agree with y at one nonzero coordinate of z. The largest
ratio zᵢ / yᵢ on the support of y is then positive. Subtract z scaled
by the reciprocal of this maximum from y. This clears a coordinate
without reversing any sign. A label outside the support of z survives,
contradicting minimality.

The same scaling step now [removes a minimal summand](../../Applications/Matroid/ConformalDecomposition.lean)
from x. Both the summand and the remainder conform to x, so iteration
gives a sum without cancellation. Only a finite maximum is needed.
For [three equal rational columns](../../Examples/MatroidConformal.lean),
(1, 1, −2) splits as (1, 0, −1) + (0, 1, −1). Both summands are
minimal and agree at the shared label. The circuit vector (1, −1, 0)
lies inside the same support but fails the sign test.

### Strong signed circuit elimination

A conformal decomposition must have a summand through each nonzero
label of its input. This gives [control of a second label](../../Applications/Matroid/ConformalElimination.lean)
when eliminating opposite signs. Suppose vectors x and y have
opposite nonzero signs at e. At f, suppose x is nonzero and y either
vanishes or agrees in sign. Add a positive multiple of y to x to
cancel e. The sum keeps the sign of x at f. Select a conformal minimal
summand through f. It vanishes at e and each of its nonzero signs
comes from at least one of the inputs at the same label.

For ordered-field columns on finite labels, [signed circuits](../../Applications/Matroid/SignedCircuits.lean)
are the sign patterns of minimal dependencies. Elimination can be
stated entirely in these signs. For spanning columns their supports
are exactly the native circuits. This argument depends on a field
realization. In the [three-column example](../../Examples/MatroidSignedCircuits.lean)
eliminating the last label from (+, 0, −) and (0, −, +) while
retaining the first forces (+, −, 0). Using the opposite of the first
pattern instead leaves only a singleton available, which cannot
support a circuit of these columns.

### A positive circuit or a separating row

Fix a label e in a finite enumeration and a subspace W of functions
over a linearly ordered field. Exactly one of W and its dot-product
annihilator contains a nonnegative vector positive at e. The
[coordinate alternative](../../Applications/Matroid/PositiveAlternative.lean)
also allows requiring nonnegativity in W only on a subset S. The
other side then requires a nonnegative vector supported inside
S together with e. A positive dot product rules out simultaneous
witnesses.

Induct on S. With no constraints, either a vector in W can be made
positive at e or every vector vanishes there, giving a unit vector
in the annihilator. When adding i, suppose the old witness x is
negative at i. Apply the smaller problem to the subspace of W
vanishing at i. A witness there works immediately. Otherwise the
separating vector y pairs positively with x. Add −(x · y) / xᵢ
to its coordinate at i. This positive correction makes the pairing
zero while preserving vanishing on the restricted subspace. Together
with x that subspace spans W.

A [conformal summand through e](../../Applications/Matroid/PositiveCircuits.lean)
gives a minimal witness on either side of the full alternative.
For the row space of spanning columns, this yields either a nonnegative
row-space vector positive at e or a nonnegative circuit dependency
positive there. The [examples](../../Examples/MatroidPositive.lean)
give both outcomes on a single configuration and show the effect
of dropping a constraint.

### Cocircuits from row supports

Every member of the row space evaluates a linear form on the labelled
columns. Thus a label lies outside the span of a set of columns
exactly when a [separating row](../../Applications/Matroid/RowSupport.lean)
vanishes on that set and is nonzero at the label. In one direction
the linear form vanishes on the entire span. In the other, a linear
form on the quotient separates the image of the chosen column from zero.

For spanning columns on finite labels, the complement of K fails to
span precisely when K contains the support of a nonzero row. This is
dependence in the dual matroid. The same [minimal support argument](../../Applications/Matroid/DependencySupport.lean)
as for circuits now gives cocircuits as the minimal nonempty row supports.

Over an ordered field the [positive alternative](../../Applications/Matroid/PositiveCocircuits.lean)
therefore gives either a nonnegative circuit dependency or a nonnegative
row with cocircuit support, positive at the specified label. The
[opposite columns](../../Examples/MatroidRowSupport.lean) illustrate
why signs matter. They form a cocircuit, yet every row supported on
that pair has entries summing to zero. The positive witness here
is a dependency.

### Field duality on the same labels

Take the [dot-product annihilator](../../Applications/Matroid/FieldDuality.lean)
of the rank-r subspace corresponding to a strong projective field
system. For maximal minors of spanning columns this is exactly their
dependency space. Its dimension is the number of labels minus r.
Symmetry of the pairing gives inclusion in the double annihilator.
Equality follows by dimension, using the rank bound supplied by the
original subspace. Transporting back through the subspace equivalence
gives an involution after identifying the double complementary rank
with r.

The [support comparison](../../Applications/Matroid/DualSupport.lean)
uses a basis of the row subspace to present any projective system by
maximal minors. Circuits are the minimal nonempty supports in the
annihilator. Cocircuits are the minimal nonempty supports in the
original space. Thus forgetting field coefficients after dualizing
gives the native dual on the same labels.

The [checks](../../Examples/MatroidFieldDuality.lean) include the
empty ground, zero and full rank, and a loop exchanging roles with a
coloop. Over the binary field the line spanned by (1, 1) equals its
own annihilator. Complementary dimensions need not give a direct sum.

### The sign of a complementary minor

Fix an enumeration of the labels by two position blocks of lengths $r,s$.
For any other enumeration $(b,c)$ in those blocks write $o(b,c)$ for its
permutation sign relative to the reference, interpreted in the tract.
The [signed complement](../../Applications/Matroid/SignedComplement.lean)
of alternating nonzero coordinates $p$ has value $q(c)=o(b,c)p(b)$.
Permuting $b$ multiplies both factors by the same sign, whose square is one.
A repeated label in $c$ gives zero directly, even when epsilon is one.
Changing the reference scales all entries by one common sign. The nonzero
sets are exactly complementary bases.

Swapping across the two blocks changes the orientation once, so at $p(b)\ne0$

$$
\frac{q(c[j\gets b_i])}{q(c)}
= \epsilon\,\frac{p(b[i\gets c_j])}{p(b)}.
$$

The [parallel pair over the rationals](../../Examples/MatroidSignedComplement.lean)
has ratio $-1$ where an unsigned complement would give $1$. A loop gives a
zero numerator. These calculations use only alternation and nonvanishing.

### How complementary relations match

For a relation of $q$ with injective long tuple $X$ and short tuple $Y$,
enumerate their respective complements by $V$ and $U$. The relation of
$p$ uses long tuple $U$ and short tuple $V$. Both differences consist
of exactly the same labels, since $X\setminus Y=U\setminus V$ on ranges.

At $X_i=U_j$, [read the two minors](../../Applications/Matroid/ComplementTerms.lean)
of $q$ using these ordered partitions of the ground

$$
((X_i,V),X\text{ deleting }i),\qquad
(U\text{ deleting }j,(U_j,Y)).
$$

Moving each selected label to the head of its long tuple contributes
$\epsilon^i$ and $\epsilon^j$ with zero-based positions. The first sign cancels
the position dependence in $\epsilon^{i+1}$, leaving $\epsilon^{j+1}$
as in the original relation. The two fixed block moves give one common
unit. This works when some or all products vanish.

[Pad both families by zeros](../../Applications/Matroid/ComplementRelations.lean)
and reindex on the ground. Terms outside the common difference vanish by
repetition. Pointed nullity and unit scaling suffice. Repetitions in the
input tuples are covered by the degenerate relations, and rank zero has
no positive-rank obligations. Thus every set-difference bound survives,
including the three-term and strong cases. Dual bases give exchange for
weak coordinates. [The six-label counting example](../../Examples/MatroidComplementRelations.lean)
remains weak and still fails a four-term relation after complementation.

### Duality on projective tract coordinates

Swap the two blocks of the reference when taking the second complement.
The comparison permutation is conjugated by the block interchange, so
its sign stays the same. The two signs multiply to one and
[the original coordinates return exactly](../../Applications/Matroid/ComplementTransport.lean).
Changing either reference contributes only a global unit. An overall scale
passes through unchanged. For label weights $t$ and blocks $(b,c)$,

$$
\prod_i t(b_i)=\left(\prod_{e\in E}t(e)\right)\prod_j t(c_j)^{-1}.
$$

The product over the entire ground disappears on passing to the projective
class. [Weak and strong duality](../../Applications/Matroid/TractDuality.lean)
therefore invert label weights. Both commute with coefficient change and
relabelling, give the native dual on support, and square to the identity
after rank transport. Forgetting strong relations commutes with duality.

[Doubling one label on a rational line](../../Examples/MatroidTractDuality.lean)
detects the error of keeping the original weights on the dual. Passing
to Krasner loses that distinction. Applying preservation twice with
swapped references also reflects each bound, the three-term condition,
weak exchange together with triples, and strong relations. In particular
the first failed bound is unchanged.

### Why the field constructions agree

For a nonzero basis tuple and its ordered complement, normalize both
[replacement charts](../../Applications/Matroid/ComplementAnnihilator.lean).
In that label order the matrices of coordinate rows have the forms
$[I\ A]$ and $[-A^T\ I]$ by the single-exchange law. The two contributions
to each dot product cancel. The complementary dimensions make the second
row space the entire annihilator. This chart calculation already works
for alternating nonzero field coordinates at the chosen pivot.

For weak field data the replacement theorem recovers the subspaces, so
the tract dual corresponds to the dot-product annihilator. For strong
data this gives equality with the existing projective field dual. Any
coefficient map therefore carries the annihilator to the dual of the
image. The [checked instances](../../Examples/MatroidComplementAnnihilator.lean)
include signs of maximal minors and multiplicative tropical valuations.
On two parallel rational columns the unsigned row $(1,1)$ fails to be a
dependency, while $(-1,1)$ is one.

### Transporting duality

A label equivalence transports [rows and their subspace](../../Applications/Matroid/FieldTransport.lean)
by precomposition with its inverse. Independent label units multiply
each row coordinate by the corresponding weight. Both actions transport
[projective field duality](../../Applications/Matroid/DualTransport.lean)
by preserving the pairing. Relabel both arguments alike and identify
the complementary ranks by equality of cardinalities. For diagonal
scaling the two arguments use inverse weights, so each product stays
unchanged.

Under scalar extension, an annihilating vector still annihilates all
the mapped generators and hence their entire target-field span.
The span of the mapped annihilator has the complementary dimension,
giving equality. This applies to every coefficient homomorphism between
fields via its induced ring map.

The [rational example](../../Examples/MatroidDualTransport.lean) doubles
one of two opposite columns. Doubling the same label on the dependency
side gives a pairing of three, whereas halving it preserves zero.
Both choices have the same native support, so support alone cannot
verify the projective law.

### Removing a label over a tract

On a finite set of labels, [the minor operations](../../Applications/Matroid/TractMinors.lean)
take values on the subtype of labels different from e (#1294).
Their signatures specify the resulting rank in each case.

| Operation | Hypothesis | Coordinate on tuple x | Rank |
|---|---|---|---|
| `delete` | e is not a coloop | p(x) | unchanged |
| `contract` | e is a nonloop | p(e,x) | lower by one |
| `deleteColoop` | e is a coloop | p(e,x) | lower by one |
| `contractLoop` | e is a loop | p(x) | unchanged |

Here x is read in the original ground by the subtype inclusion.
A nonloop belongs to a basis, hence the original rank is positive.
For the two rank-lowering operations write that rank as r+1.
[Native support](../../Applications/Matroid/MinorSupport.lean) is the
Mathlib deletion or contraction transported along the inclusion by
`onRemaining`. This removes the old ambient slot even for a loop.

[Restriction](../../Applications/Matroid/RestrictCoordinates.lean)
works on any set containing a basis. Inclusion preserves the difference
of the two tuple ranges and its cardinality. Basis exchange stays within
the two retained bases. For [insertion](../../Applications/Matroid/InsertCoordinates.lean),
extend the two-block order on the remaining labels by placing e first
in the left block. Comparing two extended orders gives the old
permutation with one fixed point, so its sign is unchanged. Consequently
the signed complement of the inserted coordinates equals the restriction
of the signed complement, even before taking the projective quotient.
Duality now transfers every set-difference bound, as well as weak and
strong validity, from restriction to insertion.

[Weak](../../Applications/Matroid/WeakMinors.lean) and
[strong](../../Applications/Matroid/StrongMinors.lean) projective
operations commute with coefficient changes and restrict label weights.
The extra factor at e in an inserted tuple is a common scalar.
[Projective duality](../../Applications/Matroid/MinorDuality.lean)
interchanges the operations. The parameter of `dualAt` witnesses that
the two ranks add up to the cardinality of the relevant ground.

In the [sign example](../../Examples/MatroidTractMinors.lean),
contracting the loop of (1,±1,0) leaves two parallel labels. The two
outputs have the same support but opposite relative signs. Contracting
the coloop in the dual example retains the distinction too. The last
coloop and its dual loop give the empty ground. The [code comparison](#code-minors-on-the-surviving-labels)
identifies these operations on field subspaces (#1380).

### Simultaneous positive supports

For a subspace over a linearly ordered field, [positiveSupport](../../Applications/Matroid/PositiveSupport.lean)
collects labels where some nonnegative vector is positive. Any finite subset
can be covered by one vector. Adding a witness preserves positivity at
every previously covered label. On finite ground this realizes the whole
set, and the coordinate alternative identifies its complement with the
corresponding set for the dot-product annihilator. Thus a nonnegative pair
from the two spaces can have sum strictly positive at every coordinate.
Every such pair realizes exactly these supports.

For [rows and dependencies](../../Applications/Matroid/StrictComplementarity.lean)
this gives a strictly positive row exactly when there is no nonzero
nonnegative dependency. No rank hypothesis enters this test. For spanning
columns the two supports are the unions of the positive cocircuits and
positive circuits, respectively. In the [four-column example](../../Examples/MatroidStrictComplementarity.lean)
the loop and opposite pair require separate circuits, yet one dependency
covers all three labels. Only the coloop is available to a nonnegative row.

### Prescribed zeros and signed orthogonality

A sign pattern on finite labels occurs in a subspace over a linearly
ordered field exactly when its products with the signs of every
support-minimal annihilator vector form a null family in the sign tract.
Equivalently, the products all vanish or include both signs.
For a row space the [signed circuits](../../Applications/Matroid/SignedOrthogonality.lean)
therefore determine the whole family of row signs. A full-rank
presentation also identifies the dependency supports being tested
with circuits of the native matroid.

For necessity, apply the ordering map to the zero dot product.
For sufficiency, [encode the signs](../../Applications/Matroid/SignPattern.lean)
with two copies of the coordinates. At a nonzero sign, orient the
first coordinate accordingly and require strict positivity there.
At a zero sign require both the coordinate and its negative to be
nonnegative. If simultaneous realization fails, the positive alternative
gives a nonnegative annihilator vector positive at a required label.
Pulling back gives an obstruction agreeing with the target wherever
both are nonzero. Conformal reduction keeps the required label while
making the obstruction support-minimal.

The [examples](../../Examples/MatroidSignPattern.lean) separate signs from
magnitudes. Opposite columns allow the signs of 2 and −3 together
although the values cannot occur together. For identical columns even
one prescribed zero rules out strict positivity at another copy.

### Three presentations of realizable signs

For two spanning column families of the same rank on the same finite labels,
the [projective chirotope](../../Applications/Matroid/Chirotope.lean),
the signed circuits and the set of all row signs determine one another.
The fields may differ, provided each is linearly ordered. The chirotope
records the signs of ordered maximal minors up to one global sign. All
three presentations are invariant under strictly increasing field maps.

The [comparison between circuits and rows](../../Applications/Matroid/SignedDuality.lean)
even allows dependent rows and different row counts. Row sign equality
gives equality of the sign families on the annihilators by orthogonality.
Taking minimal nonempty supports recovers signed circuits. Conversely
the signed circuits test every row sign, including its prescribed zeros.

To read a [normalized replacement](../../Applications/Matroid/SignedChart.lean),
fix a basis tuple and a position i. The row taking value one there and zero
at the other basis labels is unique. Its value at a label e is the minor
with e in position i divided by the original minor. A matching sign pattern
in another representation gives a positive value at i, so normalization
preserves its signs. The basis sets themselves are detected by whether
restriction to those labels kills any nonzero row.

Conversely a minimal nonzero row support is a cocircuit. Removing any
one of its labels leaves a set missed by some basis. That basis meets
the original support in just the removed label. The row is therefore
a scalar multiple of one normalized row. Transporting these minimal
signs both ways suffices to identify the dependency signs.

The [ratio argument](../../Applications/Matroid/ProjectiveRatios.lean)
works over any tract when the first support satisfies basis exchange.
Match one nonzero tuple by global scaling, then propagate equality along
paths of bases using the ratios at each step. Permutations change both
values together. Repeated labels give zero, and rank zero has just the
empty tuple.

[On a rational line with two parallel labels and a loop](../../Examples/MatroidChirotope.lean),
negating the whole row reverses a raw minor sign while preserving the
projective class. Negating just one nonzero column preserves the native
matroid but changes all three sign descriptions.

## Independent label rescaling and cross ratios

[Rescaling](../../Applications/Matroid/Rescaling.lean) equips the weak and
strong fixed-ground projective objects with actions of the group of functions
from labels to units. A tuple acquires the product of the units at its labels.
Every term in a GP relation acquires the same factor and the nonzero bases are
unchanged. This proves preservation of the weak predicate, including its
separate exchange requirement. The actions descend through the common scalar
quotient because rescaling respects scalar equivalence.

For finite labels the action preserves the native matroid. Relabelling pulls
the units along the inverse bijection. Coefficient change maps them forward.
The injective comparison `StrongCoefficientMatroid.toWeak` commutes with the
action and coefficient change, and preserves the native matroid. Its injectivity
uses the common scalar equivalence and does not imply that every weak object
is strong.

[CrossRatio](../../Applications/Matroid/CrossRatio.lean) uses the ordered
rank-two expression [ad][bc] / ([ac][bd]), with [ij] the coordinate at
the ordered pair (i,j). A vanishing denominator gives `none`. A vanishing
numerator with nonzero denominator gives `some 0`. Both products acquire
the same unit under label rescaling. The result is invariant on weak and
strong projective objects and commutes with tract morphisms.

The [examples](../../Examples/MatroidRescaling.lean) recover the parameter x
from the ordered columns (1,0), (0,1), (1,1), (1,x). Thus x = 2 and x = 3
remain distinct under all label rescalings although their Krasner images
agree. The labels are fixed in this comparison. No classification under
permutations is asserted. See also [column geometry](matroid-columns.md)
for the connection between column scaling and the raw coordinate operation.

## Classifying labelled four-point orbits

[FourPoint](../../Applications/Matroid/FourPoint.lean) assumes rank two on
labels 0, 1, 2, 3 with every distinct pair a basis. Over any tract, the weak
and strong projective objects each have the following complete test for
equality up to label rescaling. Compare both ratios

- x = [03][12] / ([02][13]),
- y = [01][23] / ([02][13]).

The second is the existing cross ratio evaluated in the order 0, 3, 2, 1.
Two reversed pairs contribute a common sign. To align coordinates p and q,
let rᵢⱼ = qᵢⱼ / pᵢⱼ. Set u = r₁₂ / (r₀₁ r₀₂), t₀ = 1 and tᵢ = u r₀ᵢ
for the other labels. Then rescaling p by t agrees with scaling q by u on
01, 02, 03 and 12. Equality of x determines 13 by cancellation. Equality
of y then determines 23. The diagonal stabilizer accounts for all other
solutions. Under coefficient change equality of the mapped ratios tests
whether the image orbits coincide, even when the coefficient map loses
information.

[FourPointTract](../../Applications/Matroid/FourPointTract.lean) identifies
both orbit spaces with nonzero pairs (x, y) for which the formal sum of
x, y and ε is null. Here ε is the tract negative of one. Apply the weak
relation to (0, 1, 3) and (2), then divide by [02][13]. This keeps each
summand, even when two coincide. Conversely, take [03] = x and [23] = y
and set the four other increasing minors to one. The alternating extension
satisfies the ordered quadric. Rotation scales by the unit ε, and repeated
labels reduce to a cancelling pair and a zero. Thus every such pair has a
strong representative without assuming closure under addition or fusion.
Forgetting to weak orbits is a bijection, and coefficient maps act on each
entry of the pair.

[Over the signs](../../Examples/MatroidFourPointTract.lean), (1, 1) and
(1, −1) both occur. The first ratio agrees but the second separates the
orbits. Both have the same image over Krasner.

[FourPointField](../../Applications/Matroid/FourPointField.lean) derives
x + y = 1 from the signed three-term relation. Thus x alone parameterizes
both field orbit spaces. The equivalences `weakEquiv` and `strongEquiv`
use the ordinary orbit relation restricted to uniform objects. Each inverse
uses the four columns above at a parameter different from 0 and 1.
The parameter commutes with coefficient maps between fields.

[The examples](../../Examples/MatroidFourPoint.lean) identify this family
with the rational examples by definition. Swapping labels 1 and 3 sends
2 to −1, so identifying permutations would change the classification.
In characteristic two the second ratio is 1 + x. Over the two-element
field the parameter type and both orbit spaces are empty.

### A universal four-point orbit

[UniversalTract](../../Applications/Matroid/UniversalTract.lean) uses zero
and the formal monomials ±XᵐYⁿ for integer exponents m and n. Delete zeros
from a formal sum, keeping all multiplicities. The remaining multiset is
null exactly when empty, a cancelling pair, or a unit multiple of X, Y, ε.
Scaling preserves these shapes. Only the pair can supply a partner of one.
This gives the least null relation allowing the distinguished triple.

Sending X and Y to an admissible pair determines a unique coefficient
map by evaluation of monomials. The composition law gives naturality.
[FourPointUniversal](../../Applications/Matroid/FourPointUniversal.lean)
uses the strong realization at X and Y as a universal point. Each weak or
strong rescaling orbit over a tract arises by a unique coefficient map,
compatibly with forgetting. The labels stay fixed. Uniqueness applies to
the map classifying the orbit, while the individual label weights retain
their diagonal ambiguity. The construction concerns tract points only and
makes no assertion about families or scheme descent.

[Specializations](../../Examples/MatroidUniversalTract.lean) recover
the two rational values x and 1 − x and their signs. Krasner admits one
map. The initial signed tract admits none since a null sum there has
at most two nonzero terms.

### Six universal substitutions

[FourPointSymmetry](../../Applications/Matroid/FourPointSymmetry.lean)
classifies every self-map of the representing tract. Its image triple has
three nonzero entries, so it is a scaled permutation of (X, Y, ε).
Writing t for that ordered triple, the substitution for σ sends entry i
to ε t(σ i) / t(σ 2), with indices starting at zero. Fixing ε forces
this scaling. The six ordered ratios of distinct entries of t are
different signed monomials. Hence the image of X determines σ.
Composition of self-maps agrees with permutation multiplication,
so all six are invertible.

[FourPointSubstitution](../../Applications/Matroid/FourPointSubstitution.lean)
acts on the classified orbits by precomposition. Applying σ then τ
corresponds to σ * τ. Swapping the first two slots interchanges x and y.
Swapping the first and third sends them to 1/x and ε y/x. These swaps
generate all six substitutions. Over a field their first coordinates are

- x, 1 − x and 1/x,
- 1/(1 − x), (x − 1)/x and x/(x − 1).

[Over the rationals](../../Examples/MatroidFourPointSymmetry.lean), −1 is
fixed by inversion and the image consists of −1, 2 and 1/2. Over signs,
the same substitution takes (+,+) to (+,−). These permutations of the three terms also describe ground relabelling.

### Forgetting the four labels

[FourPointMatching](../../Applications/Matroid/FourPointMatching.lean)
encodes a perfect matching by its partner involution. The order is
03|12, 01|23, 02|13. Conjugation by a ground permutation e yields a
permutation m(e) of these three matchings. The homomorphism is onto,
with kernel the identity and the three double transpositions.

[FourPointRelabel](../../Applications/Matroid/FourPointRelabel.lean)
uses the signed products [03][12], [01][23], ε[02][13]. Coordinates
pull back along e⁻¹, so the index in the old triple is m(e)⁻¹ applied to
the new index. Every adjacent transposition contributes the same unit ε
to all three products. The common factor cancels in normalization.
This also works when ε = 1.

[FourPointUnlabelled](../../Applications/Matroid/FourPointUnlabelled.lean)
identifies the resulting weak and strong quotients with the substitution
orbits of admissible pairs. Coefficient change descends through this
identification. The kernel above is the exact stabilizer of the universal
rescaling orbit. [Over the rationals](../../Examples/MatroidFourPointRelabel.lean),
swapping labels 0 and 1 also fixes the orbit at −1. The configurations at
2 and −1 become equivalent after forgetting labels, while 2 and 3 remain
distinct.

### A single field invariant

[FourPointInvariant](../../Applications/Matroid/FourPointInvariant.lean)
separates the unlabelled orbits in every characteristic by

$$
J(x) = \frac{(x^2-x+1)^3}{x^2(1-x)^2}.
$$

After clearing denominators in J(x) − J(y), the numerator factors as

$$
(y-x)(y-(1-x))(yx-1)(y(1-x)-1)(yx-(x-1))(y(x-1)-x).
$$

This polynomial identity holds over commutative rings. Over a field with
both parameters different from 0 and 1, vanishing is exactly the
six-value test. The argument allows repeated factors. Both weak and
strong quotients give the same invariant, and field maps preserve it.

[FourPointImage](../../Applications/Matroid/FourPointImage.lean) shows
that a value a occurs precisely when the sextic
$(T^2-T+1)^3-a(T^2-T)^2$ has a root in the field. Neither 0 nor 1 can be
a root. Over an algebraically closed field J gives a bijection. Over a
finite field surjectivity would give an injection of the field into itself
missing zero.

[Examples](../../Examples/MatroidFourPointInvariant.lean) give J(−1) =
J(2) = 27/4 over the rationals and image {0} over the three-element field.
Scaling by 256 retains separation when 2 is nonzero. Over the algebraic
closure of the two-element field the orbits with J = 0 and J = 1 both
exist and the scaled expression identifies them.

### Multiplicity and stabilizers

[FourPointRoots](../../Applications/Matroid/FourPointRoots.lean) proves
that the sextic over J(x) is the monic product of the six linear factors
indexed by permutations of the matching triple. One field root therefore
suffices for splitting over that field. The multiplicity at a parameter
counts exactly the substitutions fixing it. The stabilizer among the four
ground labels has four times that order.

[FourPointStrata](../../Applications/Matroid/FourPointStrata.lean) calls
a parameter harmonic when x = −1, x = 2 or 2x = 1, and equianharmonic
when x² − x + 1 = 0. The former condition is equivalent to 4J = 27
and the latter to J = 0. This formulation permits every characteristic.

| Conditions | Distinct parameters | Root multiplicity | Ground stabilizer order |
|---|---:|---:|---:|
| Neither | 6 | 1 | 4 |
| Harmonic only | 3 | 2 | 8 |
| Equianharmonic only | 2 | 3 | 12 |
| Both | 1 | 6 | 24 |

In characteristic two there are no harmonic parameters. Away from
characteristic three, equianharmonic parameters are precisely the
negatives of primitive cube roots of unity, when these exist. In
characteristic three the two exceptional conditions meet at −1.
[Examples](../../Examples/MatroidFourPointStrata.lean) check each row
over the rationals, the algebraic closure of the binary field or the
three-element field.

### Finite fields

Over a field of order q, let N count the configurations defined over
that field up to rescaling and relabelling. Equivalently N counts the
distinct values of J attained there.
[Burnside's lemma](../../Applications/Matroid/FourPointFinite.lean) gives

$$6N = q - 2 + 3h + 2e.$$

The identity fixes all q − 2 allowed parameters. Each of the three
transpositions fixes h parameters and each three-cycle fixes e.
[Reciprocation](../../Applications/Matroid/FourPointFixed.lean) fixes
only −1 when it is allowed, so h is zero in characteristic two and one
otherwise. In characteristic three e is one. Elsewhere e counts units of
order three in the cyclic group of order q − 1, giving two if q ≡ 1
modulo three and zero otherwise.

[Examples](../../Examples/MatroidFourPointFinite.lean) give N = 0, 1, 1,
2 and 3 for q = 2, 3, 4, 11 and 13 respectively. In particular the two
allowed parameters over the field of four elements form a single orbit.

#### Which finite extension realizes an invariant?

Fix a finite field k of size q and a scalar a in k. A rational value of
the separating invariant need not come from four rational labelled points.
[`fiberDegree`](../../Applications/Matroid/FourPointDegree.lean) measures
the least relative degree needed to realize a. Take any root x of the
invariant sextic in its splitting field and form k(x). This construction
uses a choice of root. The degree is independent of that choice.

* [`extension_eq` and `least_root_field`](../../Applications/Matroid/FourPointExtension.lean)
  show that all roots in a common extension generate the same field,
  since they are related by the six substitutions over the prime field.
  In particular, any intermediate field containing one root contains them
  all. This statement allows coincident roots.
* [`realizes_iff`](../../Applications/Matroid/FourPointDegree.lean) says
  that a finite extension L of k realizes a exactly when the degree of
  k(x) divides the degree of L. Embed both root fields in an algebraic
  closure to compare degrees. In the other direction embed k(x) in L.
  The relative degree belongs to {1, 2, 3}, and the earlier Burnside
  count gives precisely the number of base values of degree one.
* [`least_degree` and `stabilizer_return`](../../Applications/Matroid/FourPointFrobenius.lean)
  identify this degree with the least positive n for which
  x^(q^n) = x. Frobenius sends x to a substitution of x and commutes
  with the substitutions. With the left action by inverse substitution,
  if Frobenius sends x to σ·x, a return occurs exactly when σ^n belongs
  to the stabilizer. Its first occurrence divides the order of σ.
  At generic parameters it equals that order. Harmonic parameters have
  degree one, and equianharmonic parameters have degree at most two.

The [general return argument](../../Applications/Matroid/FrobeniusReturn.lean)
works for a commuting symmetry action with stabilizers. In a finite
extension the simultaneous Frobenius period of a set of generators equals
the degree of the field they generate over k. Apply this to the signed
ratios of any [labelled rescaling class](../../Applications/Matroid/RatioFrobenius.lean).
The resulting relative field is the least intermediate field of descent
for that class. For four uniform points [`ratioField_eq`](../../Applications/Matroid/FourPointExtension.lean)
identifies it with the field of the single ordered parameter. The return
concerns the class up to rescaling. Descent of a particular coordinate
representative or of twisted forms is a separate problem.

[Small fields](../../Examples/MatroidFourPointFrobenius.lean) exhibit all
three degrees. Over the binary field no parameter is admissible. Over
four elements both admissible parameters have invariant zero. Thus zero
has degree two over the binary field and one has degree three, with a
realization over eight elements. In characteristic three the exceptional
strata meet at −1, already giving invariant zero in the prime field.

#### How many scalars first occur in each degree?

For a field of q elements let h be the number of rational parameters
fixed by exchange and e the number fixed by a three-cycle. Write Dᵢ for
the number of **base scalars** with least realization degree i. The
[degree-one count](../../Applications/Matroid/FourPointDegree.lean)
and [full census](../../Applications/Matroid/FourPointCensus.lean) give

* 6D₁ = q − 2 + 3h + 2e,
* 2D₂ = q − h,
* 3D₃ = q + 1 − e.

The [exchange equation](../../Applications/Matroid/FourPointExchange.lean)
x^q = 1 − x has q distinct roots in its splitting field because the
polynomial has derivative one. All are admissible, and h are rational.
The others have degree two, so the splitting field has even degree
since q > h. Every scalar of degree two therefore occurs there. Its
Frobenius substitution has order two and can be conjugated to exchange.

Why divide by two even for the exceptional fibre at zero? If x and τ·x
solve the exchange equation, then τs and sτ agree on x for the exchange
s. Thus c = (sτ)⁻¹(τs) fixes x. Among the six substitutions, τ always
belongs to ⟨c⟩ or s⟨c⟩. The only possibilities are x and s·x, distinct
for a nonrational solution. Both occur. This argument avoids a freeness
hypothesis and gives D₂ independently of the degree-one formula.

We obtain D₃ by subtraction since the three degrees partition the base
field. A direct count via x^q(1 − x) = 1 would instead start with q + 1
roots and remove the e rational fixed points. It would require a second
separability argument and a count of the orderings that realize a chosen
three-cycle. That route could check D₃ independently of Burnside. The
exchange route reuses the existing degree-one proof and handles the
nonfree quadratic case directly. The [small-field counts](../../Examples/MatroidFourPointCensus.lean)
include both the characteristic-three collision and the two rational
cycle fixed points over four elements.

### Field orderings and signs

[FieldOrder](../../Applications/Matroid/FieldOrder.lean) identifies coefficient
maps from a field to signs with Mathlib ring preorderings satisfying
`IsOrdering`. The nonnegative cone consists of elements whose image differs
from −1. Applied to a, b and −(a + b), preservation of nullity forces
closure under addition. Conversely, if all terms of a zero sum lie in the
cone, the negative of any term is the sum of the remaining terms. Both
the term and its negative belong to the cone, so the term vanishes.
Applying this also to the negated sum proves sign nullity with the
all-zero case included. Composition with a field map pulls the cone back
by inverse image.

[FourPointSign](../../Applications/Matroid/FourPointSign.lean) computes
the resulting weak and strong orbit maps. The signs of x and 1 − x give
the complete list of fibers over a linearly ordered field.

| Parameter | Ordered signs | Rational witness |
|---|---|---|
| x < 0 | (−, +) | −1 |
| 0 < x < 1 | (+, +) | 1/2 |
| 1 < x | (+, −) | 2 |

[Checked examples](../../Examples/MatroidFieldOrder.lean) connect the last
two witnesses to the configurations above, recover support by composing
with the Krasner map, and rule out sign maps in characteristic two.
The general comparison with oriented matroids remains open.

### Tropical coefficients and valuations

[`TropicalValue Γ`](../../Applications/Matroid/Tropical.lean) takes a
linearly ordered commutative group with zero and uses the multiplicative
maximum convention of the [framework comparison](f1-framework-comparison.md).
The empty maximum is zero. A multiset is null when each occurrence is
bounded by the maximum of the remaining terms. Equivalently all entries
are zero or the maximum occurs at least twice. Counting multiplicity
matters even for a pair, which is null precisely when its entries agree.
These coefficients satisfy the band and tract laws.

For any commutative ring R,
[`valuationEquiv`](../../Applications/Matroid/TropicalValuation.lean)
identifies Mathlib valuations from R into Γ with coefficient maps from R
into these tropical coefficients. It keeps the actual values in the
specified target and commutes with precomposition by ring homomorphisms.
For a zero sum, any term is the negative of the sum of the remaining
terms. Applying the valuation inequality repeatedly proves tropical
nullity. In reverse, null pairs identify the images of x and −x.
The bound on the first term of the image of (−(x+y), x, y) then gives
the valuation inequality.

[Examples](../../Examples/MatroidTropical.lean) push a rational four-point
representation through a valuation and check that the native matroid stays
uniform. For parameter p and the p-adic valuation, the first cross ratio
maps to exp(−1) in the multiplicative copy of the integers with zero.
Thus increasing additive p-adic order decreases the multiplicative value.

### Which tropical four-point configurations lift?

For a field parameter x, the two ordered ratios become v(x) and
v(1−x). Over tropical coefficients the maximum among the two ratios
and one must occur at least twice. Thus the labelled uniform four-point
classes up to rescaling form a
[tripod](../../Applications/Matroid/FourPointTropical.lean).
For each 0 < a < 1 its three points have pairs (a,1), (1,a) and
(a⁻¹,a⁻¹). At a = 1 they meet at the single point (1,1).
Permuting the labels identifies exactly the pairs of the same radius a.
This gives an equivalence of the unlabelled quotient with (0,1] in
the target group. These are classifications of sets of orbits.

The [lifting test](../../Applications/Matroid/FourPointTropicalLift.lean)
is the same with and without labels. Relabelling a lifted representative
over the source field realizes every permutation of its image.
For a < 1, it suffices to lift (a,1). This requires a = v(x) for some x
in the field, which already implies v(1−x) = 1. At the center, both x
and 1−x must be units of the valuation ring. By the
[residue criterion](../../Applications/Matroid/TropicalResidue.lean),
this is possible exactly when the residue field has an element other
than zero and one.

[Checked cases](../../Examples/MatroidFourPointTropical.lean) show that
the center lifts over the trivially valued three-element field and fails
over the two-element field. Over the rationals the p-adic valuation lifts
all three points at exp(−1). The trivial valuation into that same target
misses the entire radius.

### Recovering the radius from J

For an unlabelled field class o, let a be the radius after coefficient
change by v. The [comparison theorem](../../Applications/Matroid/FourPointValuedInvariant.lean)
gives

$$\max(1,v(J(o))) = (a^{-1})^2.$$

Relabel over the field to obtain v(x) = a and v(1−x) = 1.
When a < 1, the numerator base 1 − x(1−x) has value one.
At a = 1, its value is at most one. Thus two field classes have
equal tropical images exactly when the maxima on the left agree.
Injectivity of squaring on positive values suffices for this test.

A strict drop v(J) < 1 occurs precisely at the center with
equianharmonic reduction. The reduced parameter satisfies
x² − x + 1 = 0 in the residue field. In residue characteristic
three this says x = −1. In residue characteristic two the reduced
parameter is a primitive cube root of unity.

[Checked examples](../../Examples/MatroidFourPointValuedInvariant.lean)
compare rational parameters 2 and 3 at the prime 7. Both give the
center. The numerator bases are 3 and 7, respectively, so the first
invariant has value one and the second has strictly smaller value.
At the prime 2 the parameter 2 gives an invariant of value greater
than one and lies off the center.

## Stabilizers of the label action

For a projective coefficient matroid on a finite label type, a family of units
fixes the object exactly when its product on every basis is the same unit.
Fixing raw coordinates requires that product to be one. The distinction comes
from cancellation at nonzero coordinates and the global scalar quotient.

[ExchangeComponents](../../Applications/Matroid/ExchangeComponents.lean)
identifies exchanges of distinct labels with pairs in a common circuit.
The component relation is the equivalence relation generated by those pairs.
A loop or coloop is isolated. The general relation leaves outside labels
isolated too. Here the native coefficient matroid has full ground.
A single exchange preserves the product precisely when the removed and
inserted labels carry equal weights. The theorem `invariant_of_exchange`
propagates any such invariant to all finite bases by reducing the number
of labels outside the target basis.

[RescalingStabilizer](../../Applications/Matroid/RescalingStabilizer.lean)
therefore identifies the stabilizer group with one independent unit per
component for both weak and strong objects. Relabelling transports components
and their assigned units. Coefficient change preserves the native components
and applies the induced unit homomorphism to each assigned value. This map
can have a kernel.

The [examples](../../Examples/MatroidStabilizer.lean) use the rank-one
two-point matroid to distinguish the diagonal stabilizer from raw coordinate
equality. In the four-column example the loop and coloop can be scaled freely
and only the two parallel copies must have equal weights. A sign change at
the loop follows a swap of labels and becomes trivial over Krasner. The
empty ground has trivial stabilizer, and every label family fixes the
rank-zero projective object.

## Homogeneous coordinates over bands

[The ordered presentation](../../Applications/Matroid/PluckerBand.lean)
represents the affine cone in any rank (#1316). Each repeated tuple gives
a singleton null sum, and a swap gives a null pair. This separates repeated
zeros from alternation even when the sign is one. The remaining sums use
the same positions and exponent `i.val + 1` as the tract relations.
Scaling the coordinates by b scales each such sum by b². Pullback along
any label map and coefficient change commute with evaluation.

Rank zero gives one free coordinate even on the empty ground. Above the
cardinality of a finite ground only the vertex survives. A trivial band
also gives a single point. A coefficient map preserves nonzero points
in every rank exactly when it reflects zero, as rank zero detects.
[Reduction modulo two](../../Examples/MatroidPluckerBand.lean) kills
a nonzero rank-two solution over the integers modulo four.

Over an idyll, choosing the induced tract laws identifies nonzero solutions
with strong representatives. Projection onto strong coefficient matroids
is surjective with exactly the unit orbits as fibres and commutes with
coefficient change between idylls and bijective relabelling. For general
bands, nonvanishing alone does not imply that the coordinates generate
the unit ideal. The [affine criterion](band-line-families.md#affine-points-and-support) detects generation by a unit pivot on nontrivial bands.

[For rank two on four labels](../../Applications/Matroid/PluckerBandQuadric.lean),
restriction to the six increasing pairs is a natural equivalence over every
band. Repeated labels reduce to opposite pairs. Permuting distinct labels
only needs scaling by the sign and its square law. This explains why the
same permutation proof works for a tract and for a band with zero divisors.

### Normalizing a minor

The [ordered chart](../../Applications/Matroid/OrderedCharts.lean) at j adds
the null pair consisting of the j-coordinate and the negative of one.
Uniqueness of additive partners makes the j-coordinate equal to one in
the quotient band. A cone point with invertible j-coordinate normalizes
by multiplying every entry by its inverse. This commutes with coefficient
maps since units remain units. Swapping two positions multiplies the
normalized tuple by the band sign. In a nontrivial band a repeated pivot
or a rank larger than the number of labels gives an empty chart. A trivial
band gives one point even there. The empty tuple gives one point over
every band.

The [overlap algebra](../../Applications/Matroid/OrderedOverlaps.lean)
localizes at the monoid generated by a set of coordinates. For the
pair {j,k}, a map out of chart j extends exactly when the image of k
is invertible. Holding the denominator set fixed, two changes of pivot
agree with the direct one. The proof applies both to points and to the
contravariant maps of localized bands. Enlarging the denominator set
commutes with these transitions. The algebraic laws allow infinite sets
of denominators. The geometric gluing problem uses finite intersections
of principal opens. On four labels the [comparison](../../Applications/Matroid/OrderedQuadric.lean)
identifies the resulting chart, pair and triple Hom functors with those
using six increasing coordinates and successive localizations. The
[examples](../../Examples/MatroidOrderedCharts.lean) transport the ratio
one half and exclude the integer two as a pivot.

Over an idyll the chart maps injectively to projective classes. For
finite labels its image consists exactly of the classes where the pivot
labels form a basis. On a general base a generating family can have a
different frame section on each open. Global normalization requires
one section that is a frame everywhere. Even the ordinary unit-ideal
test for two and three over the integers fails to characterize generation
on the band spectrum, as the [line-family examples](band-line-families.md)
explain.

### The ordered Plücker scheme

For a finite set of denominators, a homomorphism inverts each generator
exactly when it inverts their product. Applying this twice gives inverse
[band homomorphisms](../../Applications/Geometry/BandFiniteLocalization.lean)
between the simultaneous and principal localizations, commuting with
the original maps. On spectra the simultaneous localization therefore
gives an open immersion with image the intersection of the basic opens.
The empty product gives the whole space. A zero product gives the empty
open, including when the individual factors are nonzero zero divisors.

The [ordered patches](../../Applications/Geometry/OrderedPatchGeometry.lean)
combine a change of pivot and restriction in a single map. A map from
an affine band space factors through a patch exactly when every selected
coordinate becomes a unit on global sections. For a pair only the other
pivot needs testing. The integral example fails at the entry two. The inclusion
of the triple patch in a pair is the open lift of its chart map. Its
image is exactly the inverse image of the other pair. This proves the
pullback property for intrinsic band spaces and for native band sheaves.
[`BandSpace.OpenAtlas`](../../Applications/Geometry/BandOpenAtlas.lean)
transports the rotation and cocycle to the canonical pullbacks used
in sheaf gluing.

For finite E in `Type u`, the [glued scheme](../../Applications/Geometry/OrderedPluckerGeometry.lean)
has band spaces and chart bands in universe u. Its charts cover, and
their pairwise intersections recover the specified patches. In rank
zero the empty tuple gives a single chart isomorphic to the whole
space. A prime of a chart makes its coordinate band nontrivial, so its
pivot tuple must be injective. Thus repeated tuples give empty opens
and excessive rank gives an empty space. Permuting a tuple leaves the
open unchanged. The chart map multiplies each coordinate by the sign
of the permutation and commutes with the inclusions into the scheme.

To define a morphism out of this space, give maps on normalized tuples
over affine bands in the same universe, natural in the band and
independent of the chosen invertible pivot. Evaluate on the universal
charts and verify agreement on the universal overlaps. This gives the
[isomorphism with the six-chart space](../../Applications/Geometry/OrderedQuadricGeometry.lean)
in universe zero. Choose an increasing pair with invertible coordinate,
normalize there and restrict to increasing pairs. Such a pivot exists
by reordering the given pair, or by triviality of the band. Alternating
extension defines the inverse. Checking the composites on the covering
charts gives both inverse laws on the glued spaces. The
[examples](../../Examples/MatroidOrderedGeometry.lean) include the
rational pivot change with value one half. The [ordered family theorem](band-line-families.md#ordered-families-of-arbitrary-rank)
identifies maps into this scheme with isomorphism classes of generated
lines satisfying the strong equations. The comparison with six charts
preserves the actual universal sections under alternating extension.

### Field and Krasner points of the ordered scheme

The [affine classification](band-line-families.md#affine-points-and-support)
specializes over a commutative group with zero carrying band and tract
laws. Primitive then means nonzero, and common-unit classes are precisely
strong projective coordinates. [`idyllPointEquiv`](../../Applications/Geometry/OrderedAffinePoints.lean)
intertwines precomposition by spectrum maps with coefficient change.
A point occurs on an ordered chart precisely when its pivot range is a
basis. The labels are fixed throughout.

[Field points](../../Applications/Geometry/OrderedFieldPoints.lean)
give rank-r row subspaces. For columns v with a nonzero maximal minor,
normalizing at j reads every ordered minor i as det(vᵢ)/det(vⱼ).
The row space is unchanged. The [signed example](../../Examples/MatroidAffinePoints.lean)
reads −1/2 and 1/2 in opposite orders. Coefficient maps between fields
give scalar extension. The native Grassmannian of the same subspace has
quotient rank |E| − r and its inverse comparison needs r ≤ |E|. Label
rescaling can change that subspace, as the rows (1,1) and (1,2) show.

[Krasner points](../../Applications/Geometry/OrderedKrasnerPoints.lean)
identify with matroids of rank r whose ground is the entire finite label
type. Erasing coefficients via the support homomorphism preserves the
native matroid. Allowing the ground to be a finite subset of an ambient
type and varying the rank recovers all finite labelled matroids there.
A loop remains on the ground and an outside label stays outside it.
These point comparisons leave geometric base extension and the
universal pasture problem open.

### Representations of a fixed matroid

The [fixed family construction](band-line-families.md#fixed-matroid-realization-spaces)
selects units on every basis and zero elsewhere. Over a commutative
group with zero carrying band and tract structures, these conditions
are equivalent to recovering the given full-ground matroid.
[`Realization.projectiveEquiv`](../../Applications/Geometry/RealizationPoints.lean)
identifies points with strong projective representations on that
support. It commutes with coefficient change. Over fields, these are
the row subspaces whose maximal minors give exactly those bases.
Over Krasner, existence and uniqueness give a single point. The empty
basis works in rank zero, and the ground can include loops and parallel
elements. The [uniform four-label example](../../Examples/MatroidRealizationSpace.lean)
recovers cross ratio two before erasure to Krasner.

Normalization removes common scaling. Elementwise rescaling is still
visible to this functor.

### Ordinary generation by short null sums

Given an idyll F, keep its group with zero and take finite sums of
its null sums with at most three nonzero terms. Each summand can
already be scaled and padded with zeros. Removing one zero from a
sum removes it from one summand. This [ordinary closure](../../Applications/Matroid/ShortNull.lean)
therefore gives an idyll with exactly the original short relations.
Maps from it to any band correspond to multiplicative maps with zero
preserving the short relations of F.

The identity into F induces a [bijection of weak projective
points](../../Applications/Matroid/ShortPlucker.lean). For injective
tuples the nonzero term count is bounded by the size of the indexing
difference. Repeated tuples are covered by alternation. Thus short
preservation suffices for the three-term test, and the bases are
unchanged. A multiplicative map preserving short sums acts on weak
points by lifting along this bijection and then using a full map.
For a full coefficient map this agrees with the existing action.

The [rational example](../../Examples/MatroidShortNull.lean) takes the
three standard vectors, their sum, (0, 1, −1) and (1, −1, 0). With the
first four columns in the long tuple and the last two in the short
tuple, the four signed products of minors are 1, 1, 1 and −3. A sum
assembled by ordinary addition would contain a nonempty short null
subsum. Checking every submultiset rules this out. The weak lift fails
the long relation, although its image over the rationals is strong.
Fusion restores this particular relation by cancelling −2 and 2
between (−2, 1, 1) and (2, 1, −3). The map characterization above
uses ordinary ideal generation. It makes no identification with
fusion closure or generation of an order by ternary relations.

### Universal strong idyll

For a nontrivial band B, [adjoin zero to its group of units](../../Applications/Matroid/UnitIdyll.lean).
Declare a finite sum null exactly when its image in B is null. The
negative of one is a unit, so every element still has its partner.
Injectivity gives uniqueness. Every coefficient map from an idyll to B
lifts uniquely, naturally in both arguments. The range is precisely the
subobject of units and zero. Using `WithZero` gives the group structure
directly and uses the existing lift of the units map. A subtype would
make inclusion immediate but would need a choice of inverse for each
nonzero member. For a trivial target the separate zero and one become
equal under inclusion, and the induced predicate makes one null.

In a [normalized realization](../../Applications/Matroid/RealizationIdyll.lean)
each coordinate already lies in that subobject. All signed relations
descend because the inclusion reflects arbitrary finite null sums.
Apply descent to the universal tuple in its own nontrivial algebra.
The resulting classifying map is a section of the inclusion, since the
composite fixes every coordinate. Thus **every** element is a unit or
zero. This conclusion also holds on collapse. The argument only uses
representability and the range condition. It avoids separate induction
on signed monomials, localization and the two quotients.

The presentation gives more explicit information. Clear a denominator
from the monoid generated by basis coordinates. Surjectivity of the
chart quotient then exhibits a signed monomial or zero as numerator.
The proof uses the free-band evaluation map to interpret this numerator.
It gives existence of a fraction. Different fractions can agree.

For a [finite labelled matroid](../../Applications/Matroid/UniversalIdyll.lean)
on its full ground, a Krasner realization provides a map to a nontrivial
target, ruling out collapse. The algebra therefore carries the universal
strong idyll. Its distinguished representation is classified by the
identity. Every strong projective representation with that native
matroid comes from exactly one coefficient map. Normalizing at any
other basis gives inverse maps carrying the distinguished representations
to one another. This uses the chart cover directly, so labels and
coefficients may inhabit different universes. The
[examples](../../Examples/MatroidUniversalIdyll.lean) include an impossible
rank-zero support, the actual empty matroid and a rational specialization
of the universal cross ratio.

The universal property uses the full finite null predicate. Identifying
a ternary pasture requires checking [which closure generates the relations](f1-framework-comparison.md#pasture-conventions-are-part-of-the-api).
Ordinary ideal generation, fusion and order generation can impose
different tests.

### Weak representations and short maps

Fix a finite labelled matroid on its full ground and a pivot basis.
The [weak presentation](../../Applications/Matroid/WeakPresentation.lean)
sets nonbases and repeated tuples to zero, normalizes the pivot to one,
imposes alternation and the three-term equations, then inverts all
ordered basis coordinates. Over any band, specifying explicit units
with the prescribed values gives the same assignments as localization.
The [unit descent argument](../../Applications/Matroid/WeakIdyll.lean)
works for any presented band whose remaining generators vanish.
The Krasner point rules out collapse. Prescribed support supplies basis
exchange. Normalization selects exactly one representative of each
weak projective class, retaining the action of individual label weights.

Write W for the [universal weak idyll](../../Applications/Matroid/WeakUniversal.lean)
and S for its strong counterpart. The universal weak point lifts to
the short-generated ideal on W. Mapping back gives an endomorphism
fixing that point, hence the identity by uniqueness. Thus every null
sum of W is generated by short ones under ordinary ideal closure.

The [comparison](../../Applications/Matroid/UniversalComparison.lean)
from W to S classifies the strong universal point with only its weak
laws retained. It commutes with pivot change. A map out of W factors
uniquely through S exactly when its point satisfies the long equations.
Rescaling labels preserves this condition.

There is a second way to test preservation of short sums. Enlarge the
target idyll by admitting every sum with at least four nonzero terms.
Addition and scaling preserve the enlarged predicate. Multiplicative
maps with zero between groups with zero preserve the nonzero count, so
a full map from the short-generated source is equivalent to a full map
from the original source into the enlarged target. Every weak point
there is strong. Indeed the [circuit orthogonality theorem](../../Applications/Matroid/SignatureOrthogonality.lean)
bounds relations by the actual number of contributing labels, even
when the indexing difference is larger. For injective long tuples this
counts the nonzero terms, and repeated tuples cancel automatically.

Apply this change of target to the comparison. It identifies W with
the short-generated ideal on S. In particular W and S have the same
multiplicative elements. A full inverse exists exactly when the
universal weak point satisfies all long relations, equivalently when
the null ideal on S is already generated by short sums.

| Source | Maps into an idyll | Classified projective points |
| --- | --- | --- |
| W | All finite null sums preserved | Weak |
| W | Short null sums preserved | Weak |
| S | All finite null sums preserved | Strong |
| S | Short null sums preserved | Weak |

Here short means at most three nonzero terms, and maps preserve zero,
one and multiplication. This is the ternary pasture map convention on
the underlying ternary data of idylls. Neither fusion generation nor
order generation is used. A comparison of those closures would require
separate proofs of generation and reflection.

The [examples](../../Examples/MatroidWeakIdyll.lean) check invertibility
on four points in rank two. The six-label rank-three example has the
same multiplicative elements on both sides and an extra null relation
on S. A short-preserving map out of S sends its universal point to a
weak point that fails a long relation.

### An idyll for strong rescaling classes

The first universal property retains rescaling by separate units on
the labels. To divide out that action, choose one root per exchange
component. Choose a path to the root for each label and an ordered
listing of each basis. A step from x to y carries a basis B containing
x and the basis C obtained by exchanging x for y. Its weight is the
ordered coordinate of C divided by that of B. The common scalar
cancels. A label rescaling t multiplies this weight by t(y)/t(x).

The [path product](../../Applications/Matroid/ExchangeNormalization.lean)
therefore changes by t(root)/t(x). Multiply each label by its path
product, using the empty path at every root. The selected products
become one. Any initial rescaling now contributes only a component
constant, which acts trivially by the [stabilizer criterion](../../Applications/Matroid/RescalingStabilizer.lean).
This includes isolated loops and coloops. Two projective representations
have the same normalization exactly when they are in the same orbit.
The [section of the orbit quotient](../../Applications/Matroid/RescalingClasses.lean)
commutes with coefficient maps since each path retains its basis choices.

A rooted spanning forest provides one possible set of paths. When the
path at x starts with an exchange to y and continues along the chosen
path at y, that exchange itself acquires weight one. The proof works
with independent paths in the graph of **all** basis exchanges. It
uses the same components as the stabilizer criterion and needs neither
a comparison with the fundamental graph at a single basis nor a proof
that arbitrary closed walks have weight one. Different choices can
select different representatives.

Apply normalization to the universal strong representation. Its unique
classifying map is an idempotent endomorphism by naturality and the
fact that normalizing twice agrees with normalizing once. Take its
[fixed elements](../../Applications/Matroid/IdyllRetract.lean) with
exactly the inherited null sums. The projection followed by inclusion
is the endomorphism, and inclusion followed by projection is the identity.

The [resulting idyll](../../Applications/Matroid/StrongFoundation.lean)
represents strong rescaling classes. Restricting a coefficient map along
the inclusion takes its orbit. Extending along the projection selects
the normalized representative. In particular, two maps agree on the
fixed elements precisely when their representations differ by label
rescaling. The universal orbit determines unique comparison maps between
choices of paths and pivots. They are inverse, compose coherently and
commute with the inclusions after pivot change.

In [rank zero](../../Examples/MatroidRescalingClasses.lean) there is one
map into each idyll. In rank two on four uniform labels, the existing
classification identifies maps with the ordered pair of nonzero cross
ratios satisfying one ternary relation. Both identifications use the
full coefficient category. The term *strong foundation* here refers to
this representing property. No identification with a ternary pasture
or a particular null-ideal presentation follows from it alone.

A degree approach assigns each normalized minor the difference of the
basis and pivot indicator vectors. Products of degree zero cancel the
label weights, as do cross ratios. The split construction proves
completeness of restriction to the fixed elements without needing
generators for that subgroup. The [label degree calculation](#label-degree-and-the-fixed-units)
below identifies this subgroup with the degree kernel. The [generation theorem](#generators-and-observations)
uses signs and generalized cross ratios.

### Weak rescaling classes

A [split inclusion](../../Applications/Matroid/ShortRetract.lean)
reflects null sums by applying the retraction. Both maps preserve
short sums, so this works again after ordinary generation by short
sums. In particular the short-generated ideal on the fixed elements
agrees with restriction of the short-generated ideal from the whole
object. This argument uses a retraction, and gives no such conclusion
for an arbitrary subobject.

Over a finite label set the [enlarged target](../../Applications/Matroid/WeakRescaling.lean)
turns weak points into strong ones without changing the label weights
or the support. Every strong point there comes from a weak point here.
The resulting quotient identifies exactly the weak representations
related by label rescaling. Under the change of target the strong
foundation therefore gives a [weak foundation](../../Applications/Matroid/WeakFoundation.lean)
by retaining its group with zero and generating the ideal from its
short relations. Equivalently one can use short-preserving maps from
the original foundation. Both descriptions commute with coefficient
change, using the corresponding notion of map.

Transport the normalization along the comparison of universal idylls.
Its [fixed elements](../../Applications/Matroid/FoundationComparison.lean)
are the image of the weak foundation with precisely its null sums.
Restriction takes a weak point to its orbit. Changes of pivot and paths
carry the universal orbit to the new one and compose coherently.

The full foundation is generated by short sums exactly when the full
universal idyll is. One direction uses the retraction. Conversely, if
every relation on the foundation is generated by short ones, its
inclusion in the weak universal idyll preserves all null sums. Composing
with the strong projection then yields a strong point in the universal
weak orbit. The long equations are invariant under rescaling, so the
universal weak point itself is strong.

On [four uniform labels and six rational columns](../../Examples/MatroidWeakFoundation.lean)
this recovers the two ordered ratios in rank two and shows that the
six-label weak orbit contains no strong point. In particular the extra
long relation on the universal idyll survives as a failure of short
generation on the foundation.

## Integrating basis values

For a matroid on a finite label type, let each basis have a value in
an abelian group. [Quadrangles.integrate](../../Applications/Matroid/QuadrangleIntegration.lean)
characterizes the functions of the form `q(B) = k ∏_{e ∈ B} t(e)`.
Take a basis B and two replacements a → x and b → y. Whenever both
single replacements and the double replacement D are bases, require

```
q(B) q(D) = q(B−a+x) q(B−b+y).
```

The four labels are distinct by the membership conditions on the
three steps. Both crossed replacements may also be bases. Values off
the bases are immaterial. Two choices of t work for the same q, with
possibly different k, exactly when their pointwise ratio is constant
on each exchange component. This includes singleton loops and coloops.

The [fundamental graph](../../Applications/Matroid/FundamentalPivot.lean)
has the labels as vertices. Weight a → x by `q(B−a+x) / q(B)`.
A square balances by using one of the neighbouring bases as the
starting corner of the equation. On a longer chordless cycle, pivoting
at the middle edge of a three-edge segment creates an edge joining
its endpoints. Simultaneous exchange supplies the necessary bases.
[The equations](../../Applications/Matroid/QuadrangleWeights.lean)
preserve the product along the segment and each remaining edge weight.
[Induction on closed walks](../../Applications/Graphs/WalkShortcut.lean)
therefore gives a potential at every basis, one starting value per
connected component. Choose a basis and use its potential as t. Set k
by the value there. The resulting formula holds at every neighbour.
Agreement propagates along basis paths because a second exchange either
stays in this neighbourhood or completes a quadrangle.

The [binary six-column example](../../Examples/MatroidQuadrangles.lean)
has a six-cycle and no square at the initial basis. A single sign
change on that cycle precludes a potential, so checking only those
initial squares would miss an obstruction.

Compare [Baker and Lorscheid, §7.3](https://arxiv.org/pdf/1809.03542#page=71).
Their inner Tutte group is the kernel of label degree. Theorem 7.12
generates it by the sign and nondegenerate cross ratios, with degenerate
relations already imposed in the Tutte group. [Theorem 2.28 of
*A modern perspective on Tutte’s homotopy theorem*](https://arxiv.org/pdf/2601.02582#page=32)
uses Tutte’s path theorem and induction by deletion with hyperplane
representations. Here the induction changes the basis while retaining
the whole matroid. We apply this to units modulo signs and quadrangle
ratios and factor the resulting basis values.
This step allows torsion and uses division throughout. It gives no
quadratic generation assertion for a polynomial toric ideal.

## Label degree and the fixed units

Fix an ordered pivot I of a matroid on a finite label type E with full
ground. For each label e take the [trivial tropical valuation](../../Applications/Matroid/TropicalKrasner.lean)
of the Krasner point, rescale just e by the tropical unit of exponent
one and restore the pivot value to one. Define the e-coordinate of
[the degree](../../Applications/Matroid/LabelDegree.lean) of a universal
unit u to be the exponent of the quotient of the new and original
evaluations. This constructs a homomorphism to the free abelian group
on E without choosing a monomial expression for u. Lean uses
`E → Multiplicative ℤ`, so the identity represents the zero vector.

The sign has degree zero. An ordered basis unit at J has degree
`1_{range J} − 1_{range I}`. For every evaluation f into an idyll and
every family t of target units, the evaluation g classifying the
rescaled representation satisfies

```
g(u) = f(u) ∏_{e ∈ E} t(e) ^ deg(u)(e).
```

Indeed the pivot determines the common scalar. This gives the formula
on basis units. [Induction on units](../../Applications/Matroid/UniversalUnits.lean)
extends it to all u by clearing denominators and decomposing the signed
numerator. A zero factor would contradict invertibility.

Thus degree zero gives invariance in every target. Conversely the
single-label tests suffice. Two maps giving the same rescaling class
agree on the image of the foundation, so every fixed unit passes these
tests. Normalization itself is a rescaling and fixes every degree-zero
unit. Consequently [the image of the foundation units](../../Applications/Matroid/FixedDegree.lean)
is exactly the degree kernel for every choice of exchange paths.
This is the label grading of [Baker and Lorscheid, §7.3,
Definition 7.11](https://arxiv.org/pdf/1809.03542#page=71) on normalized
generators. Identifying a presentation by cross ratios and determining
the null relations are separate questions.

[The rank-one example](../../Examples/MatroidLabelDegree.lean) gives
a unit of degree (−1, 1) invisible to all Krasner rescalings. On the
same line the sign is fixed and differs from one, as witnessed over
the rationals, while its binary specialization is one. In rank zero
every unit is fixed.

## Splitting the label degree

Write A for the strong universal idyll on a finite full ground E with
a chosen ordered basis, B for its split foundation and C for the set
of exchange components. The sequence

```
1 → Bˣ → Aˣ → ℤ^E → ℤ^C → 0
```

is exact. The last map [sums the entries on each component](../../Applications/Matroid/ComponentDegree.lean).
It is onto by concentrating each total at a root. Rescaling by an
integer probe constant on each component fixes the projective point,
so each component total of a degree vanishes.

Conversely, choose a root in each component and a path from each label
to its root. [The path weight](../../Applications/Matroid/ExchangeLoop.lean)
has degree equal to the terminal indicator minus the initial indicator.
For each nonroot x take the **inverse** weight at the universal point.
Its degree is +1 at x and −1 at the root. Multiplying these units to
the powers given by the nonroot entries gives a [section on the kernel
of the totals](../../Applications/Matroid/DegreeSection.lean). The root
entries are forced. This section projects to one in B, so the
[unit equivalence](../../Applications/Matroid/DegreeSplitting.lean)
sends u to its foundation projection and its nonroot degrees. With
the same paths, changing pivot transports both the parameters and the
degree. Changing roots changes the coordinates. Changing paths can
change the lifts, but two lifts of the same degree differ by a
foundation unit. The degree image and kernel are independent of these
normalization choices under the pivot comparison.

[On strong projective points over a tract](../../Applications/Matroid/RootParameters.lean),
the inverse weights recover the scalars taking the normalized
representative back to the given point. One slot per root is set to
one. Thus the number of free slots is the number of labels less the
number of components, including singleton components in the count.
[Two parallel pairs, a loop and a coloop](../../Examples/MatroidDegreeSplitting.lean)
give two free slots among six labels.

For any band R, [restriction and evaluation](../../Applications/Matroid/RescalingParameters.lean)
give a natural bijection

```
Hom(A,R) ≃ Hom(B,R) × (Nonroot → Rˣ).
```

Over idylls the inverse extends the foundation map along the projection
and rescales. Evaluation of a unit multiplies the foundation value by
the character of its nonroot degrees. For a nontrivial band, maps out
of either idyll factor through the units and zero with the induced
null relations. The trivial target follows separately. The point
argument checks preservation of null relations through classification.
A group splitting alone says nothing about which sums are null.

### Laurent coordinates and the fixed-support product

[Iterating the one-variable Laurent band](../../Applications/Geometry/LaurentTower.lean)
over B gives a band with the same maps into every band R as A.
Each step tests nullity coefficientwise. An enumeration names the
variables by the nonroot labels. Evaluate the natural equivalence at
the identity to obtain the base map and the named units. Between
[two such presentations](../../Applications/Geometry/LaurentPresentation.lean)
there is a unique band map preserving these data. Its reverse is an
inverse by the same uniqueness, so both directions preserve null sums.

The [resulting isomorphism](../../Applications/Geometry/FoundationLaurent.lean)
sends the variables to the inverse path weights of the universal point.
The projection to B is evaluation at one in every variable. Changing
the enumeration commutes with the isomorphism over B. The choice of
roots and paths is still part of these coordinates.

Over the free band on no generators the same construction represents
[tuples of global units](../../Applications/Geometry/UnitTorus.lean).
The [product of band schemes](../../Applications/Geometry/FoundationProduct.lean)
has the fixed-support realization scheme as its vertex. Its projections
go to Spec B and this split torus. For every test scheme, including
nonaffine ones, a pair of maps into the factors lifts uniquely.
[Transport to families](../../Applications/Geometry/FoundationFamily.lean)
identifies pullback with precomposition on the first map and pullback
of global units on the second factor. Normalization is the section at
all ones. The ordered Laurent isomorphism respects both projections.

[Examples](../../Examples/MatroidLaurentSpace.lean) recover the foundation
space on the empty ground and prescribe two global units independently
on the six-label example above. These are statements for a fixed
support, with frame sections on the bases and actual zero sections
elsewhere. Varying the support and passing to ordinary schemes by
base change are separate questions.

Compare [Baker and Lorscheid, Lemma 7.23 and Corollaries 7.24 and
7.26](https://arxiv.org/pdf/1809.03542#page=74) on the Tutte group
degree, free extension of the weak universal pasture and rescaling
stabilizers, and [Baker, Jin and Lorscheid](https://arxiv.org/pdf/2601.02582#page=21)
on the inner Tutte group as foundation units. Here we work directly
with strong coefficients and their full null relations. The exact
sequence gives the analogous kernel and cokernel without identifying
the two presentations of the Tutte group.

### Where the strong relations enter

The same enumeration gives a [weak Laurent presentation](../../Applications/Geometry/WeakLaurent.lean)
over the weak foundation. The [short-generation argument](../../Applications/Geometry/ShortPresentation.lean)
works for any presentation of an idyll X by free units over an idyll D.
For an idyll target F, move the restriction on the source across Hom.
A map out of ShortNull X is a map from X into LongNull F. Split the
latter into a map on D and a tuple of units, then transfer back on D.
The units stay unchanged. For a nontrivial band target use its induced
idyll of units with zero. The trivial band admits just one map.
Transport along the isomorphism from the weak universal object to
ShortNull A recovers the existing weak inclusion and retraction.

In these coordinates [the comparison](../../Applications/Geometry/LaurentComparison.lean)
extends the foundation map ShortNull B → B and fixes each named unit.
An inverse on foundations extends to the variables. Conversely, evaluation
at one recovers an inverse on foundations from any inverse on the extensions.
This gives the weak free extension with the variable count of Corollary
7.24 above in the finite-null-sum band setting. It does not identify
the underlying categories with ordered blue schemes.

On band schemes the arrows reverse. The strong realization scheme is the
[pullback](../../Applications/Geometry/FoundationPullback.lean) of the weak
one along the map from the strong foundation space to the weak foundation
space. Given a compatible pair of maps from a test scheme, take the units
from the weak realization and the coefficients from the strong foundation.
[Uniqueness on these data](../../Applications/Geometry/FoundationSquare.lean)
gives the unique lift, even for a nonaffine test scheme.

[On six labels](../../Examples/MatroidWeakLaurent.lean) the weak foundation
admits maps into the short-generated rational idyll and every tuple of
free units occurs. The strong foundation admits no such map. The
obstruction therefore persists after all free parameters are removed.

## Generators and observations

Choose one ordering for each basis. For a [quadrangle](../../Applications/Matroid/BasisQuadrangle.lean)
with B as above, write A and C for its first and second single
replacements and D for the double replacement. Its [universal ratio](../../Applications/Matroid/QuadrangleRatios.lean)
is

```
q(B) q(D) / (q(A) q(C)).
```

Here q records the ordered basis units. A change of ordering can
introduce a sign. If either crossed exchange fails, the Plücker
relation on a followed by D against B with a removed has only the
terms indexed by a and x left. [They cancel](../../Applications/Matroid/DegenerateQuadrangle.lean),
so the ratio is one or the sign. This is the degenerate relation in
the conventions of [Baker and Lorscheid, §7.3](https://arxiv.org/pdf/1809.03542#page=71),
with sign retained separately to allow arbitrary listings.

[The sign and nondegenerate ratios generate the fixed units](../../Applications/Matroid/FoundationGenerators.lean).
Indeed any map of units to an abelian group killing those elements
makes the listed values independent of order and balanced on all
quadrangles. Integration supplies label weights. The pivot fixes the
scalar, so on every basis unit the map is evaluation of the degree
at those weights. Both maps also kill the sign. Unit induction extends
the equality to every unit. Apply this argument to the quotient by
the proposed generators to see that they generate the whole kernel.

For the reverse inclusion, distinguish two graphs. On the basis graph
the product of successive coordinate quotients telescopes. On the
label graph each edge remembers a witnessing basis, which can change
between steps. Taking b to y at A and returning at B yields exactly
the displayed ratio. Every [closed label path](../../Applications/Matroid/ExchangeLoop.lean)
has degree zero since the endpoint weights cancel. Allowing all these
loops together with the sign therefore gives the same subgroup.

[The observations](../../Applications/Matroid/CrossRatioObservation.lean)
commute with coefficient maps of tracts. For strong representations
over an idyll with the same labelled support, equality of all the
nondegenerate ratios is equivalent to rescaling equivalence. Indeed
the two classifying maps agree on the sign automatically and therefore
on all foundation units, and both send zero to zero. The full induced
null predicate remains in force. Multiplicative generation gives no
presentation of that predicate by ternary sums.

[The four-point check](../../Examples/MatroidQuadrangleRatios.lean)
chooses listings for the two orders (0,1,2,3) and (0,3,2,1), recovering
both entries of the existing null pair. A direct sum in rank three
has two parallel pairs, a loop and a coloop. It admits a quadrangle
but no nondegenerate one. Only the sign is needed there, and there is
at most one strong rescaling class over any idyll.

### Cross ratios over arbitrary tracts

The same observations separate **weak** rescaling classes over any
tract on a fixed finite labelled matroid (#1387). The proof first
changes the null relation while retaining every coordinate and unit.
[Admit every sum with at least four nonzero terms](../../Applications/Matroid/UniversalComparison.lean).
Adding two null sums with nonzero terms gives at least four such
terms, since a single nonzero term cannot be null. A summand of
zeros contributes only padding. Thus the enlarged relation gives
an idyll even if the input lacks additive closure. Conversely,
[ordinary generation from the short sums](../../Applications/Matroid/TractNullBounds.lean)
gives the least idyll relation with those short sums. The identity
on values maps this smaller hull back to the original tract exactly
when the tract accepts all generated sums.

[Weak points](../../Applications/Matroid/TractWeakPoints.lean) correspond
bijectively to strong points over the enlargement. Short relations
are reflected, the remaining Plücker relations hold automatically,
and the correspondence commutes with label rescaling. For a bare
tract use `LongNull.tractOfTract` locally. The usual instances for
idylls still apply. [Closed paths](../../Applications/Matroid/TractRatios.lean)
now give the same complete test with a common basis listing, using
only nondegenerate quadrangles. Their values commute even with maps
preserving just the short sums. In particular an injective coefficient
map reflects equivalence. Forgetting strong to weak preserves the
observations and is injective on orbits, giving strong separation too.

The image of forgetting consists precisely of classes whose weak
representative admits a strong lift over the original tract. The
[examples](../../Examples/MatroidTractRatios.lean) show both boundaries.
Two copies of the sign pair prevent the short hull from mapping back
to the initial signed tract by the identity, yet passage to rational
coefficients reflects weak rescaling there. On six labels the weak
orbit over the short-generated rational idyll has no strong lift.
Its image over the rationals agrees with an explicit strong orbit on
every closed path. Yet that strong orbit cannot descend, since any
such descent would lift the original weak orbit by injectivity.
Thus lifting all loop values alone cannot ensure strong descent
along an injective map that fails to reflect null sums (#1388).

### Descent and the smallest field of definition

Fix a labelled rescaling class on a finite set and an embedding of
coefficient objects. Suppose first that both are idylls and the
embedding reflects null sums. Then the class descends exactly when
every nondegenerate quadrangle ratio lies in the image.

Indeed, classify a representative by a map out of the strong universal
idyll. Its restriction to the foundation lands in the smaller object
because [the sign and all the generating ratios lift](../../Applications/Matroid/OrbitDescent.lean).
Each value has a unique preimage. Injectivity proves multiplicativity
of the resulting function and [null reflection makes it a coefficient
map](../../Applications/Matroid/CoefficientDescent.lean). This gives a
lift of the class, unique by ratio separation. It imposes no descent
condition on the free scalars of the chosen representative.

[For tracts](../../Applications/Matroid/WeakDescent.lean), reflection
on sums of at most three nonzero terms gives the weak criterion via
enlargement. Given a weak lift of a strong class, test the long
relations on any representative of that lift. They are necessary
and sufficient. Reflection on sums of length r + 1 suffices for that
test in rank r because each strong relation has this length, counting
zero terms. The six-label example above satisfies the short reflection
hypothesis and fails the extra test.

[For fields](../../Applications/Matroid/FieldOfDefinition.lean), take
the subfield generated by the signed ratios inside the ambient field.
Field embeddings reflect vanishing sums. Hence this subfield is
contained in a given subfield exactly when there is a unique descended
orbit there. Taking the generated subfield itself proves existence at
the minimum. This characterization removes dependence on the basis
listing, while passage to the orbit already removes dependence on
the representative. [On row spaces](../../Applications/Matroid/SubspaceDescent.lean)
the criterion means that extending a smaller subspace by linear span
and then applying a diagonal automorphism gives the specified subspace.

Compare [Pendavingh and van Zwam, Theorem 2.27](https://arxiv.org/pdf/0806.4487#page=12).
They scale a partial-field matrix into the partial field generated by
its matrix cross ratios. Our proof uses the universal foundation and
labelled quadrangles. The field statement concerns a fixed embedding.
We do not identify the raw sets of ratios under the two conventions.

[Over ℚ inside ℂ](../../Examples/MatroidFieldDescent.lean), the line
(1, i) descends after independent label scaling, although its projective
point does not. The four-point configuration of ordered ratio i has
rational invariant J(i) = 1/2 but no rational labelled orbit lift.
A scalar value in the ground field need not come with a configuration
realizing it there. The [unlabelled count](https://github.com/VladimirMarko/conaled/issues/1185)
counts values actually attained by field-valued configurations.

### A support with weak points and no strong points

The [six-label example](../../Examples/MatroidSixSupport.lean) separates
realizability itself. Its only dependent triples of distinct labels are
015 and 124. It has an ordinary rational representation and a weak point
over the short-generated rational idyll. No strong point over that idyll
has this native matroid, even allowing arbitrary rank and a change of orbit.

The [obstruction](../../Applications/Matroid/SixObstruction.lean) works
over any field K. Write Aᵢⱼ for the minor on 0ij times the minor on its
increasing complement, after forgetting to K. Put

    (a,b,c,d,f,g,h) = (A₄₅,A₂₃,A₁₃,A₁₂,A₂₅,A₃₄,A₁₄).

These products are all nonzero. The [tuple relations](../../Applications/Matroid/SixRelations.lean)
with short tuples 05, 14 and 03 give f = −a, h = f + b and g = c − b.
The tuples 45 and 25 give (−a,b,−c,d) and (−f,g,h,−c). Each must
[split into opposite pairs](../../Applications/Matroid/ShortPairing.lean)
because every nonempty generated sum contains a nonempty null subsum
of at most three nonzero terms. In the first tuple pairing −a with b
would kill h, and pairing it with d would kill g. Thus −a = c = f.
In the second tuple pairing −f with either g or h would kill b.
The remaining pairing gives 2c = 0, forcing characteristic two.

[Columns](../../Applications/Matroid/SixColumns.lean) consisting of the
standard basis followed by (1,1,1), (0,1,t), (1,t⁻¹,0) have this support
whenever t avoids 0, 1 and 2. Take t = −1 over the rationals. Over the
field of four elements choose either element outside the prime field.
[Every zero sum there is short-generated](../../Applications/Matroid/FourElementNull.lean)
since any four nonzero terms include two equal entries which cancel.
This supplies a strong point and leaves open which other fields of
characteristic two work.

## Universal ring recovery

`CoefficientRing.lean` reuses the contracted integral monoid algebra from #735 and quotients it by the ideal generated by evaluations of all null multisets. `UniversalRing.homEquiv` identifies ring maps from this actual quotient with coefficient maps into a ring. The lift/restriction inverse laws, induced maps, identity/composition, unit naturality and naturality in both Hom arguments are proved. This construction works for any finite-null predicate; it does not silently add Band or fusion hypotheses to its source.

For an ordinary commutative ring, the coefficient unit becomes a ring map by the proved null-Hom conversion. The evaluation counit and this unit form `UniversalRing.ringEquiv`, naturally in ring maps. The proof includes trivial rings and zero divisors. This is recovery after ring extension, not recovery of an arbitrary coefficient object: the Krasner null pair and triple force its universal ring to have 1=0, and its unit is proved noninjective. The independently constructed positive-blueprint ring route now agrees naturally with this quotient, as described below.

## Positive ordered-blueprint comparison

`PointedMonoidSemiring.Free` is the native semiring congruence quotient of the natural monoid algebra by the zero basis generator. Its independently proved erased-Finsupp normal form establishes generator injectivity and a canonical multiset view. The complete free-extension Hom equivalence works into arbitrary commutative semirings. Generation, extensionality, computation and map/naturality laws retain zero divisors, trivial monoids and pointed maps that kill nonzero elements. Public controls exercise `ZMod 6`, `ZMod 1` and integer reduction modulo two.

`OrderedBlueprint` records a pointed monoid injectively generating an ambient commutative semiring, with a compatible partial order. It does not require 0≤1. `UniqueWeakInverses` is a separate capability for general null extraction. A one-field extracted carrier wrapper has an explicit multiplicative equivalence to the original values and prevents the extracted null predicate from being confused with another instance on the same representation. The positive band embedding uses the free semiring and the order t=s+n for a null increment n. Its partial-order laws, multiplication compatibility, minimality and exact finite-null reflection are proved. Unique weak inverses on that image follow from band partner uniqueness; they are not assumed independently.

Restriction and free extension give both Hom inverse laws and naturality in each argument. `positiveHomEquiv` proves full faithfulness, while `recover` and `embedRecovered` give the coefficient isomorphism q(i(B))≅B with both round trips. The derived negative is preserved. Finite GP expressions reflect through the public finite-family theorem, including all-zero expressions. Whole existing GP coordinate objects retain their actual group-with-zero/tract hypotheses; this is not a general ring-family interface.

`BlueprintRing.lean` independently quotients the contracted integral monoid algebra by differences of formal sums whenever their ambient evaluations satisfy an order relation. Its universal property first uses coefficient maps killing all such inequalities, then proves these equivalent to genuine blueprint morphisms into equality-order rings. The ambient semiring map is derived from additive generation and independence of presentation. `positiveRingEquiv` compares this actual order-equation quotient with `UniversalRing.Extension`, proving both inverses, agreement on generators and naturality under coefficient maps. The two rings are not identified by definition.

The image boundary is explicit. The canonical evaluation from the positive embedding of extracted coefficients need not recover arbitrary ambient data. In the positive presentation of integers, the formal sum [1]+[−1] is nonzero even though ordinary ring evaluation sends it to zero. A checked positive blueprint map sends both integer signs to one in the usual ordered natural numbers, but that target does not have unique weak inverses. Neither a signed map nor additive generation alone supplies that capability. The initial-tract and fusion controls below distinguish the remaining closure assumptions. This comparison does not claim reversible recovery for arbitrary bands.

For #738, the existing globally nonzero field-like coordinates do not replace locally generating sections of an invertible sheaf. The ordered family classification proves the strong case by descent from the unit charts. The cited strong representability result does not justify an analogous weak representability claim.

## Initial signed coefficients and fusion

`InitialCoefficients.lean` constructs the three-element signed tract with pointed, unit-scaled opposite pairs as its null sums. Its `hom`, `hom_unique` and `homEquiv` prove initiality among tracts; `hom_natural` gives compatibility with coefficient maps. The construction allows the two signs to have the same image, as checked over `ZMod 2`. A nonzero-count bound proves this tract is not a band. This matches the initial tract in [Baker–Bowler, Example 2.1](https://arxiv.org/html/1709.09707v2#S2.SS1).

The initial band is `FreeBand.Carrier PEmpty`. Its initial Hom equivalence applies to every band, including trivial bands and rings with zero divisors. `coeffEquiv` identifies its three coefficient values with those of the initial tract, while `fromTract` preserves the smaller null set. `null_map_iff` identifies the band's null sums exactly with `SignedNull.Closure`, which adds additive closure and arbitrary scalar multiplication to opposite pairs and pointed laws. A doubled opposite pair is null in this band and is not null in the tract. The band initiality convention agrees with [Baker–Jin–Lorscheid, Lemma 1.39](https://arxiv.org/html/2402.09612v2#S1.SS11.SSS1).

`FusionClosure.lean` constructs the ordinary `NullIdeal.generated` by the two mixed sign ternaries on the initial band and takes its native quotient. The invariant `Counts` expresses its positive and negative counts as `(a+2b+c, a+b+2c)` for natural numbers a,b,c. It contains the original null sums and the generators, and is closed under addition, scalar multiplication, zero insertion/removal and binary substitution. Binary relations force equality, so `coefficient_injective` proves that the quotient preserves the distinct signed values. The quotient inherits the checked Band laws and unique negatives from `NullIdeal.Quotient`.

The invariant excludes the count vector `(3,1)`. Thus `four_not_null` proves that three positive units and one negative unit do not form an ordinary null sum. `four_fusion` derives precisely that sum by fusing two copies of the positive mixed ternary. Here `FusionClosure` means closure under repeated fusion starting with actual null sums; it does not assert a new quotient or identify this operation with binary substitution. The distinction follows the separate fusion axiom and null-ideal substitution rule in [Baker–Jin–Lorscheid, §1.1 and Definition 1.9](https://arxiv.org/html/2402.09612v2#S1.SS4). The count obstruction and its native quotient implementation are checked local constructions.

## Checked applications

[MatroidCoefficients](../../Examples/MatroidCoefficients.lean) uses these public constructors and laws:

- Two rational four-column configurations with parameters two and three give strong rank-two coordinates. Their coefficient images are equal, but their global-unit projective classes are unequal. Hence projective coefficient erasure is not injective.
- Rank-one rational coordinates `(1,1)` and `(1,2)` are related by label rescaling and are not global scalar multiples.
- The retained three-column configuration gives strong rational coordinates and strong Krasner coordinates through the coefficient map.
- An ambient four-label fixture has ground `{0,1,2}`, a proved loop at `2`, singleton nonloop bases at `0` and `1`, and `3` outside the recovered ground. The two-element circuit `{0,1}` certifies the named parallel nonloops. All these observations survive the native-to-Krasner recovery.
- Empty-ground rank-zero objects exist; rank-zero projective objects on a nonempty ground are unique. Recovery checks include an empty native matroid, every all-loop matroid on a subset of three labels, and full-rank free matroids with exact independence. The retained native U₂,₃ also recovers its independent pair and dependent triple.
- Direct `singleCircuit` elimination data retains its prescribed circuit after recovery; direct `uniformRank` submodular data retains every truncated-cardinality rank value. These use the primitive inputs without assuming a native realization.
- Rank-three/six-label coordinates use the arbitrary-rank determinant constructor over both ℚ and `ZMod 2`. Their strong relations, row-space dimension and repeated-label vanishing in characteristic two are checked. Weak labelled recovery also preserves the existing loop/parallel fixture.
- Every minor of the rational U₂,₄ configurations is reconstructed by the public chart API. Their distinct projective classes give distinct actual subspaces. Field recovery checks empty/rank-zero and full-rank subspaces, and rejects rank four on three labels. Scalar-extension checks use arbitrary target-field multiples and the RingHom naturality law.
- The nonadditive tract control uses the public primitive laws and rejects an unintended band instance.

These examples use the public constructors and recovery equivalences.

## Sources and conventions

The coefficient primitives follow [Baker–Jin–Lorscheid v2, §§1.1–1.2](https://arxiv.org/html/2402.09612v2). The tract and GP contracts follow [Baker–Bowler, *Matroids over Partial Hyperstructures*, v2, §1.1 and §3.5](https://arxiv.org/html/1709.09707v2), alongside the required [hyperfield v5 reference, §3.4](https://arxiv.org/html/1601.01204v5). The local rank-zero branch extends the sources' positive-rank presentation explicitly.

The circuit work uses the tract paper's primitive weak/strong predicates and unit-saturated pushforward. The older hyperfield paper's displayed pushforward set allows zero scalars in Lemma 4.5 (printed page 19) and Corollary 4.8 (page 20), despite its nonzero-circuit axiom. The tract paper's Lemma 3.39 explicitly uses target units.

Global projective scaling and label rescaling remain different. The field target is rank-r subspaces of the labelled coordinate space. Pinned Mathlib's `Module.Grassmannian` records quotient rank. A direct comparison at quotient rank |E| − r must retain r ≤ |E| because subtraction is truncated; alternatively a proved annihilator/dual bridge can target quotient rank r. `FieldPlucker.grassmannianEquiv` now proves the direct comparison with that explicit rank bound. `coefficientGrassmannianEquiv` composes it with `subspaceEquiv`; its forward/inverse compatibility and maximal-minor row-space law are checked. `dependencySpace` is the kernel of labelled column combination. Membership is equivalent to annihilating every row-space vector under the coordinate pairing. A nonzero maximal minor makes the column map surjective, identifies its dependency quotient with k^r, and proves kernel dimension |E| − r. `dependencyGrassmannian` consequently has quotient rank r; this is a different underlying subspace from the row-space bridge. The rational row (1,2) and dependency span (−2,1) explicitly distinguish them. Empty, zero, full and excessive ranks are checked: above |E| the rank-subspace source is empty, while truncated subtraction can still give a nonempty native quotient-rank-zero target. Field naturality uses the proved scalar extension, not the bare pointwise image; arbitrary coefficient Homs are converted through the now-proved ring-Hom equivalence.

## Remaining parent scope

The five substantive #737 components remain owned here:

| Component | Remaining work |
|---|---|
| Coefficients and GP transport | General repeated-tuple zero/two-term reduction without additive closure; finish ambient relabelling and rank transport for labelled families. Fixed-ground weak and strong projective objects carry the label action. Weak/strong coefficient maps and fixed-ground relabelling/rank transport are now supplied; characteristic-two and rank-three maximal-minor controls are checked. |
| Labelled Krasner recovery | Both weak and strong labelled equivalences, inverse laws and native support are proved, including weak/strong coincidence. Strong recovery has explicit standard-constructor/observable compatibility. Extend the remaining relabelling/transport API consistently with these results. |
| Field recovery | The strong arbitrary-rank equivalence, every-minor chart reconstruction, both inverse laws, chart/basis independence and RingHom scalar-extension naturality are proved. The column-kernel/row-space comparison, dependency quotient and native quotient-rank Grassmannian bridge with explicit rank bound are now proved, with convention and boundary controls. Weak-field coincidence, reconstruction from single replacements and weak subspace recovery are proved above. Arbitrary null-preserving coefficient Homs between ordinary field instances now satisfy scalar-extension naturality through the ring-Hom comparison. |
| Generalized circuits | The signature-pair and circuit expansion presentations agree on a given support matroid. Primitive modular elimination recovers ordinary supports and agrees at every expansion cutoff. Primitive transport now computes the actual circuit sets and their stabilizers. |
| Coefficient comparison | Ordinary-ring Hom recovery and the actual universal null-equation quotient, its Hom universal property and natural ring recovery are proved. Free pointed sums, positive embedding/extraction, the Hom adjunction/full faithfulness, finite null/GP reflection, coefficient round trips and independent natural ring-route comparison are now proved. Initiality for the signed tract and initial band, their additive-closure comparison, and an actual ordinary-null-ideal/fusion counterexample are now proved. No general reversible recovery or recovery of arbitrary ambient blueprint data is claimed. |

The explicitly permitted sign/oriented and tropical/valuated successors also retain their full model, correspondence and pushforward obligations. Sign nullity must admit the all-zero relation for a nonzero loop-containing Plücker vector. The tropical model above uses multiplicative maxima. Its valuation maps supply field pushforwards. A general comparison with valuated matroid axioms remains open. Neither successor is discharged by the present coefficient records. Scheme geometry is not a prerequisite for any of this algebraic work.

## Validation boundary

The checkpoint receives focused Lean builds of its public example module and dependencies, with no resource-limit increases. The aggregate public entrypoint imports the examples. The implementation handoff records the exact snapshot and focused results. Integrated build/proof audit and independent Standards/Spec review remain required before incremental integration; no parent completion is claimed by this report.
