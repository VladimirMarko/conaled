# Minimum changes and bounded Grassmann–Plücker relations

Two distinctions matter for [#737](https://github.com/VladimirMarko/conaled/issues/737).
For finite delta-matroids, minimum changes from a fixed start are the
**bases** of a matroid. Arbitrary feasible changes
**span** it. For Plücker relations, the indexing sets determine the
possible terms. The underlying matroid determines which terms survive.
The coefficients still determine whether the sum is null.

## Which changes are nearest?

Let F be a nonempty family on finite E. Starting at S, a change D
is feasible when S △ D belongs to F. Thus the family of changes is the
twist F ∗ S, and the distance is the smallest size of a feasible change.
Brijder and Hoogeboom call a system *isodistant* when the
inclusion-minimal members of **every** twist have equal size. This is
equivalent to symmetric exchange by [*Nullity and Loop Complementation for Delta-Matroids*, Lemma 3.1, Definition 4.1 and Theorem 4.2, pp. 4–6](https://arxiv.org/pdf/1010.4497#page=4).

Finiteness alone gives a minimum and puts an inclusion-minimal member
inside every feasible change. In a given twist, equicardinality of these
minimal members then says precisely that every feasible change contains a
minimum-size one. Conversely, that containment forces every minimal
member to be minimum. Basis exchange needs a further argument. Apply
symmetric exchange in the twist from a minimum B toward a feasible D,
removing a label of B outside D. A second removal or a single toggle
would reduce size, so the move swaps in a label of D outside B.
Taking D minimum gives basis exchange. The resulting matroid is the
*lower matroid* of the twist. See [Chun, Moffatt, Noble and Rueckriemen, §§2.4–2.5, p. 5](https://arxiv.org/pdf/1403.0920#page=5). Their Lemma 2.4
also gives containment directly by testing the complement of D.

In [`DeltaTwist`](../../Applications/Matroid/DeltaTwist.lean),
`isDeltaMatroid_iff_minimum_changes` packages the finite characterization
with a full-ground matroid at every S.
`IsChangeMatroid` asks only that bases give feasible changes and that
every feasible change contain a basis, retaining all labels. Equal basis
sizes give `isBase_iff` and hence `unique` on finite labels.
`IsDeltaMatroid.of_changeMatroids` even works without finiteness.
As in the proof of Theorem 4.2, start one toggle from a feasible X
toward a feasible Y. If that start is infeasible, toggling back to X
contains a singleton basis. A basis inside the changes to Y must
also be a singleton, supplying the second toggle. The [three-label endpoints](../../Examples/MatroidDeltaTwist.lean) pass the empty start
and fail exchange. Starting at a singleton gives minimal changes
of sizes one and two.

## What greedy optimization requires

For integer weights w let N consist of the strictly negative labels.
The [cost identity](../../Applications/Matroid/MaskCost.lean) is

    cost(T) = cost(N) + ∑ i ∈ N △ T, |w(i)|.

Koana and Wahlström give this identity for rational weights in
[*Faster algorithms on linear delta-matroids*, §4.1, Lemma 13, p. 16](https://arxiv.org/pdf/2402.11596#page=16).
Their Theorem 5 maximizes via a column basis in a contraction
representation, with the contracted columns first and remaining
absolute weights decreasing. That section also distinguishes the
signed greedy algorithm using a separation oracle.

For minimization, every feasible change contains a lower basis
and the summands are nonnegative.
[`IsDeltaMatroid.minimizer_iff`](../../Applications/Matroid/DeltaOptimization.lean)
therefore classifies **all** optima. T must be feasible and N △ T
must contain a minimum absolute-weight basis of the lower matroid at
N with only zero-cost labels left over. Feasibility is essential even
for free extras. If no weight vanishes, the change itself must be
such a basis. [`greedyScan_empty_minimum`](../../Applications/Matroid/GreedyBasis.lean)
uses a decidable independence test. `IsDeltaMatroid.greedy_minimizer`
scans a supplied covering list in increasing absolute weight, allowing
ties in list order. The [field specialization](../../Applications/Matroid/GreedyMask.lean)
chooses this test classically. A runnable binary oracle is the subject of
[#1297](https://github.com/VladimirMarko/conaled/issues/1297).

## Nullity and the actual minimizing sets

For a symmetric or skew-symmetric matrix A over a field, take the
sets indexing nonsingular principal submatrices. The distance from
S is the nullity of A[S]. One nearest set inside S comes from a column
basis of A[S] by the strong principal minor theorem
([Brijder and Hoogeboom, Proposition 6.1 and Theorem 6.2, p. 10](https://arxiv.org/pdf/1010.4497#page=10)).
This includes binary symmetric matrices. The statement about distance
alone leaves open which changes can also use labels outside S.

The library starts with a field subspace W on enumerated finite labels.
The [masked radical](../../Applications/Matroid/CoordinateRestriction.lean)
R at S consists of vectors in W orthogonal to W when the dot product
ignores S. It retains vectors supported entirely inside S.
In a row basis A of W this is the kernel in basis coordinates of
the Gram matrix of the columns outside S. Its size as a matrix is
fixed by the dimension of W as S varies.
[`least_distance` and `bijective_read_iff_closest`](../../Applications/Matroid/MaskedDistance.lean)
give distance dim R to masks with zero radical and identify every
nearest T by bijective coordinate restriction from R to the changed labels S △ T.
[`changeMatroid_eq_coordinateMatroid`](../../Applications/Matroid/DeltaOptimization.lean)
identifies the lower matroid at S with the coordinate matroid of R.

For a full-ground binary matroid M on enumerated finite labels, assuming
even circuit–cocircuit intersections, use W equal to the circuit span
of M for an odd number of bases containing T and of its dual for an
odd number avoiding T. The [distance and restriction tests](../../Applications/Matroid/BinaryDistance.lean)
and [signed optimization](../../Applications/Matroid/BinaryOptimization.lean)
apply to both.

There is a direct translation to Brijder and Hoogeboom's
[*Quaternary Bicycle Matroids and the Penrose Polynomial for Delta-Matroids*, pp. 4, 9 and Theorem 5.2 on p. 11](https://arxiv.org/pdf/1210.7718#page=4).
Write + for loop complementation and ∗ for twist, applied left to right.
Odd containment is the full dual pivot H = ((M ∗ E) + E) ∗ E.
Put Y = E ∖ S. The following comparison uses their flip identities.

    H ∗ S = ((M + Y) ∗ E) + E.

On S both sides twist then complement loops. On Y the two words are
twist–complement–twist and complement–twist–complement, which agree.
Loop complementation preserves inclusion minima. Thus the lower matroid
of H ∗ S is dual to the upper matroid of M + Y. The latter is their
relative bicycle matroid. In the binary case its **cycle space** is
exactly R, since projection to Y must lie in the orthogonal complement
of the cycle space of M. The **coordinate matroid** of R is dual to
that bicycle matroid, as the [cycle space of a native dual](../../Applications/Matroid/Bicycle.lean)
is the original row space. This translation is a
deduction from the paper and the library definitions.

## Three different tests on a relation

Take positive rank r and injective tuples with ranges I and J of
sizes r+1 and r−1. For brevity, write B for the family of nonzero
bases. The following sets describe one relation.

| Set | What it measures |
|---|---|
| I ∖ J | Labels eligible by the indices alone |
| L = {e ∈ I ∖ J ∣ I ∖ {e} ∈ B and J ∪ {e} ∈ B} | Labels of nonzero products |
| C ∩ K | Common support of a circuit and cocircuit, given matroidal support and a surviving pivot |

Bokowski, Guedes de Oliveira and Richter-Gebert in
[*Algebraic Varieties Characterizing Matroids and Oriented Matroids*, Definition 2.1, p. 164](https://www.sciencedirect.com/science/article/pii/000187089190070N)
index *k-term* polynomials by disjoint blocks. Their B block is
I ∖ J, their A is J ∖ I and their C is I ∩ J. They group polynomials
by a cutoff on k. Their Definition 2.7 and Lemma 2.8, pp. 166–167, test
for a single surviving monomial on basis indicators.

For tracts compare [Baker and Bowler, *Matroids over Partial Hyperstructures*, Definitions 3.15 and 3.20, pp. 16–17](https://arxiv.org/pdf/1709.09707#page=16).
The [signed products](../../Applications/Matroid/GrassmannPlucker.lean)
use their one-based exponent in (3.16), so the first sign
is tract epsilon. `Strong` requires nullity for all relations.
`Weak` requires basis exchange and the tests with exactly three labels
in I ∖ J. [`Bounded m`](../../Applications/Matroid/BoundedRelations.lean)
tests differences of size at most m with no support axiom. Lean
also allows repeated indices and rank zero. The [reduction to injective tuples](../../Applications/Matroid/LowRankRelations.lean) gives
`bounded_two` automatically and `bounded_three_iff` identifies level
three with `ThreeTerm`. The [two disjoint triples](../../Examples/MatroidBounded.lean)
show why exchange is separate. Over fields
[`bounded_iff_threeTerm_gap`](../../Applications/Matroid/BoundedField.lean)
for m ≥ 3 additionally requires bases fewer than m replacements apart
to be connected by single replacements through supported bases.

In [`TermSupport`](../../Applications/Matroid/TermSupport.lean),
`mem_termSupport_iff` gives L and `term_count_eq` counts it when the
long tuple is injective. Repetitions can collapse different positions
to one label. On uniform support every eligible label contributes
([`FullSupport.term_count`](../../Applications/Matroid/UniformCoordinates.lean)).
For a strict inequality take three parallel pairs {a,a′}, {b,b′}, {c,c′}
and bases choosing one per pair. With I = {a,a′,b,c} and J = {b′,c′},
only a and a′ survive. This relation has four eligible labels and two
nonzero terms.

Given any matroid with exactly the specified bases, a pivot e in L
identifies L with the fundamental circuit at e for I ∖ {e} intersected
with the fundamental cocircuit at e for J ∪ {e}.
[`termSupport_eq_inter` and `realize_intersection`](../../Applications/Matroid/IntersectionRelations.lean)
prove this and realize every nonempty intersection by injective tuples.
The two bases can be chosen independently for that result.
Su's [*Matroids over Skew Tracts*, Definition 3.12, p. 6 and proof of Theorem 4.2, pp. 12–13](https://arxiv.org/pdf/2012.03253#page=6)
uses exactly L under the name I₁. The quasi-Plücker axioms treat two
survivors by a ratio identity and three or more by a normalized null
sum. The proof passes between I₁ and intersections in both directions
for three or more.

If nullity depends only on the nonzero count, the support calculation
already suffices. [`strong_iff_intersections_of_count`](../../Applications/Matroid/CountingIntersections.lean)
tests the count rule on every intersection, including the automatically
allowed empty case. For the [counting tract](../../Applications/Matroid/CountingTract.lean)
with cutoff m ≥ 2, allowed counts are zero and 2 through m. Hence a
weak system on finite labels is strong exactly when all native
intersections have size at most m. See [the four-label intersection, parallel pair and rank-zero checks](../../Examples/MatroidIntersections.lean).
The [rank and corank bounds](../../Applications/Matroid/CorankRelations.lean)
show that a failure beyond m requires at least 2m labels. For every
m ≥ 3 [`sharp`](../../Examples/MatroidUniformObstruction.lean)
attains this minimum with a weak uniform rank-m example satisfying
level m and failing m+1. The tract varies with m.

## Restricted orthogonality and Wick relations

[Baker and Bowler, Definitions 3.25 and 3.27, p. 19](https://arxiv.org/pdf/1709.09707#page=19)
test orthogonality of circuit and cocircuit signatures on all pairs
or on intersections of size at most three. For the identity involution
this means nullity of the products X(e)Y(e) summed formally over the
intersection. Their [§4.10, pp. 31–32](https://arxiv.org/pdf/1709.09707#page=31)
explicitly uses (DP3)ₖ for every cutoff k in the induction proving
weak implies strong over perfect tracts. Bowler and Pendavingh call
this [*k-orthogonality*, p. 4 before Theorem 3](https://arxiv.org/pdf/1908.03420#page=4)
for skew hyperfields. The numerical cutoff restricts the orthogonality test.
Larger intersections remain possible.

Jin and Kim, [*Orthogonal matroids over tracts*, Definition 3.3, Proposition 3.4 and Remark 3.5, pp. 11–12](https://arxiv.org/pdf/2303.05353#page=11),
distinguish weak Wick tests at four differing positions from
*moderately weak* tests with at most four nonzero products. On their
lift of an ordinary matroid, a pair of transversals indexed by I and J
differs at |I △ J| = 2|I ∖ J| − 2 positions. Only labels on the long
side can contribute. Thus four positions correspond to the ordinary
three-term test. [Definition 3.8 and Remark 3.9, p. 13](https://arxiv.org/pdf/2303.05353#page=13)
distinguish the corresponding intersection bounds four and three.
Their [Examples 4.22 and 4.23, p. 31](https://arxiv.org/pdf/2303.05353#page=31)
use one-unit tracts with positive null lengths 2 through 3 and
2 through 4 on lifts of U₃,₆ and U₄,₈ respectively. These are direct
precedents for the first two sizes of the counting construction.

## Duality and a route to circuit recovery

[Baker and Bowler, Theorem 3.24, p. 18 and §4.1, p. 24](https://arxiv.org/pdf/1709.09707#page=18)
use a reference order and a coefficient involution.
[`signedComplement_apply`](../../Applications/Matroid/SignedComplement.lean)
uses the identity involution and lists the original block first.
Swapping blocks of lengths r and s contributes the single global unit
ε^(rs). The dual relation uses E ∖ J and E ∖ I, preserving the
difference I ∖ J exactly. [`matching_terms`](../../Applications/Matroid/ComplementTerms.lean)
compares products up to one common unit.
[`signedComplement_bounded_iff`](../../Applications/Matroid/TractDuality.lean)
preserves and reflects every level before assuming exchange.
The projective weak and strong duals are involutive after rank
transport, give native duality and invert label weights.
[`tractDual_eq_dual`](../../Applications/Matroid/ComplementAnnihilator.lean)
compares with the field annihilator.

For weak coordinates on a finite labelled ground the
[formal comparison](../../Applications/Matroid/SignatureOrthogonality.lean)
identifies `Bounded m` with orthogonality of the associated circuit
and cocircuit signatures on overlaps of size at most m.

1. [Compatible bases](../../Applications/Matroid/IntersectionRelations.lean)
   realize each nonempty intersection as the entire indexing difference.
   As in [Baker and Bowler, proof of Lemma 4.7, p. 26](https://arxiv.org/pdf/1709.09707#page=26),
   extend C ∖ {e} to a basis B avoiding K ∖ C. In the dual extend
   K ∖ {e} to a basis D avoiding B ∖ K. For I = B ∪ {e} and
   J = E ∖ (D ∪ {e}) we have I ∖ J = C ∩ K.
2. The [normalized replacements](../../Applications/Matroid/CocircuitChart.lean)
   give cocircuit vectors. Applying them to the signed complement
   gives circuit vectors. Short relations transport the ratios across
   basis exchanges, so any two vectors on the same support in either
   family differ by a unit. Compare [Lemma 4.5 and Definition 4.6, p. 25](https://arxiv.org/pdf/1709.09707#page=25).
3. Complete the injective long tuple to an ordering of the ground.
   In the complementary system prepend a varying label to the remaining
   tuple. In the original system prepend the same label to the short
   tuple. The [product of these two entries](../../Applications/Matroid/CircuitVectors.lean)
   is the corresponding signed term times a fixed unit, with zeros
   outside the long tuple. Dividing by a contributing pivot gives the
   product of normalized entries as in [equations (4.8)–(4.12), pp. 26–27](https://arxiv.org/pdf/1709.09707#page=26).
   The fixed-unit identity also covers all-zero families.

Compatible bases give the forward implication. For the reverse
implication only contributing labels matter. In positive rank
`bounded_iff_termSupport` shows that even a relation with a larger
indexing difference is null when at most m labels contribute.
Reconstructing coordinates from abstract signatures still requires
[consistency around basis exchanges](https://github.com/VladimirMarko/conaled/issues/1323).

The search for [#1296](https://github.com/VladimirMarko/conaled/issues/1296)
covered isodistance, lower matroids, signed greedy, relative bicycles,
k-term Grassmann–Plücker polynomials, k-orthogonality, dual pairs,
quasi-Plücker coordinates and moderately weak Wick functions.
The cited texts provide intermediate tests and specific separations.
The search did not locate a statement in those texts combining every
ordinary tract cutoff with the sharp uniform examples. This comparison
makes no claim of priority.
