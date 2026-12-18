# When one more bit of trellis state saves work

An error-correcting code adds redundancy so a receiver can recover a
message after some symbols change. One decoding rule picks a valid word
that differs from the received word in as few positions as possible.
More generally, each choice of symbol can carry a cost.

A trellis reads one position at a time. It merges partial words that
admit exactly the same completions, keeping a cheapest history for each
live state. The widest layer determines how many scores must coexist
in that layer. The sum of the layer sizes determines how many choices
our binary decoder tries across the whole pass. A trellis can spend many steps at its
minimum achievable peak. Raising the limit can allow most other layers
to shrink.

## What separates

Fix a binary linear block code. Permute its coordinates, carrying costs
with them. Use the conventional minimal trellis with one bit per stage.
After i positions let dᵢ be the dimension of its live state space. For
the set S of positions read, the [connectivity theorem](../../Applications/Matroid/CodeConnectivity.lean)
gives dᵢ = r(S) + r(E ∖ S) − r(E) on ground E. The [decoder](../../Applications/Matroid/SyndromeDecoder.lean)
tries both bits before testing whether a completion exists. Its
[checked candidate count](../../Applications/Matroid/SyndromeWork.lean)
for an order π of n positions is

    Tπ = 2 Σ_{i=0}^{n−1} 2^dᵢ.

Let T(w) be the minimum of Tπ over orders with every dᵢ ≤ w.
Increasing the cap by one doubles the permitted peak number of states.
It says nothing by itself about bytes per state, storage for histories,
order selection, suffix preparation, winner comparisons or elapsed time.

* The [17-label replay](../../experiments/trellis-order/Conflict.lean)
  gives T(2) = 102 and T(3) = 98. The [cap solver](../../Applications/Matroid/TrellisCap.lean)
  can certify infeasibility or produce an optimal order. One application
  is planning repeated decoding for the same checks under a state budget.
* [Repeated columns](../../Applications/Matroid/TrellisRatio.lean)
  give arbitrarily large ratios at consecutive caps starting at minimum
  width. [Simple and cosimple examples](../../Applications/Matroid/TrellisCloudRatio.lean)
  remove parallel and series pairs. At minimum width w = 10a + 1,
  a ≥ 12, T(w) > 2^a T(w+1). The length is at most 2^(7a).
* [Growing distances](../../Applications/Matroid/TrellisSparseBounds.lean)
  gives a different family. For s = 2^a, a ≥ 12 and 2 ≤ d ≤ s/(8a),
  length is at most s⁷, minimum width is 4s and T(4s) > s T(4s+1).
  Every nonzero codeword has weight greater than d and every nonzero
  dual word has weight at least d. This rules out an explanation based
  on short dependencies or short checks of bounded size. It does not
  establish positive relative distances. These are existence proofs.
  The [construction](matroid-coefficients.md#growing-both-distances)
  avoids short sums globally while meeting local two-hyperplane tests.
  [Borello, Schmid and Scotti, Theorem 2.6](https://arxiv.org/pdf/2406.04034#page=6)
  explain the local connection with intersecting codes.

## Comparison with prior work

[Kiely, Dolinar, McEliece, Ekroot and Lin](https://authors.library.caltech.edu/records/b1pat-qd236)
separate minimization for a fixed order from choosing a permutation.
Their dimension/length profile bounds can certify simultaneous optima.
The question at the end of their discussion of uniformly efficient
permutations concerns three totals (vertices, edges and mergers).
Our peak constraint leaves that question open.

The [checked translation](../../Applications/Matroid/TrellisEdges.lean)
uses their vertex and labelled edge counts. Count both endpoints
in the total Vπ of minimal trellis vertices. The final layer has one state,
so Tπ = 2(Vπ − 1). The ratio result therefore compares minima of the
standard total vertex count after subtracting the common terminal vertex.
For the number Eπ of legal labelled edges, each live nonterminal state
has at least one extension and at most one per bit. Hence

    Tπ / 2 ≤ Eπ ≤ Tπ.

Minimizing each expression over the same feasible orders preserves these
bounds even when their minimizers differ. Thus T(w) > k T(w+1) implies
E_min(w) > (k/2) E_min(w+1) under the same **state** caps. The unbounded
gap survives counting only valid edges. The [transfer proof](../../Applications/Matroid/TrellisPrices.lean)
starts with a factor of 2k to obtain a strict factor of k. It uses one bit per stage and
does not compare sectioned or tail-biting trellises.

[Jain, Măndoiu and Vazirani](https://ics.uci.edu/~vazirani/trellis-hard.pdf)
study hardness of permutation optimization for peak states, total vertices
and total edges with a varying field. [Kashyap](https://arxiv.org/abs/0705.1384)
identifies minimum width with matroid pathwidth and proves hardness for
width even over a fixed finite field. [Jeong, Kim and Oum](https://arxiv.org/abs/1507.02184)
give a fixed-parameter algorithm for finding a layout within a width
bound over a fixed finite field. Feasibility, the cost of finding an order,
and the difference between the two attained optima are distinct questions.

I searched for trellis state profiles, dimension/length profiles, uniform
efficiency, minimum total vertices and edges, coordinate permutations,
matroid pathwidth, decision diagram width versus size, and intersecting
codes. I found no equivalent consecutive-cap ratio in the sources checked.
This is a candidate contribution, especially with both distances growing.
Priority is unresolved. In particular, comparisons with branching programs
must check whether dead states, skipped coordinates and variable orders
are counted in the same way.

## Convolution gives the value, pruning gives the work

For parity-check columns hᵢ, a valid word satisfies Σ bᵢhᵢ = 0 in the
binary syndrome group. A syndrome is the running sum of contributions
to the parity checks. Assign cost cᵢ(b) to bit b at position i. Use the
min-plus semiring on integers with positive infinity. Its sum takes the
minimum and its product adds costs. Define

    fᵢ(z) = min { cᵢ(b) | b hᵢ = z }, with min ∅ = +∞
    (f ⋆ g)(z) = min { f(x) + g(y) | x + y = z }.

Each factor contributes at most two locations. A zero column can send
both bits to the same location. Taking their minimum preserves the best
score. Expanding the convolution gives one term per assignment before
minimization, so the product at zero gives the minimum valid word cost.
The [finite convolution](../../Applications/Convolution/Finite.lean)
has exactly this shape with the additive group written multiplicatively.
The same decomposition with ordinary sums and products counts assignments
or aggregates independent likelihoods if colliding bit contributions are
summed. [Kschischang, Frey and Loeliger](https://www.cise.ufl.edu/~arunava/Teaching/cap6617sp21/Readings/frey2001factor.pdf)
place trellis algorithms in the factor graph calculus.
[Mao and Kschischang](https://site.uottawa.ca/~yymao/impact/MaoKschischang05.pdf)
develop group convolution for code realizations.

The precise connection to width uses **both** sides of a cut. With finite
bit costs, a prefix product has finite values on the span of its columns.
For a total of zero, its syndrome must also lie in the suffix span, since
every binary vector is its own negative. Every point in the intersection
gives a compatible pair of assignments by joining the disjoint prefixes
and suffixes. Its dimension is dᵢ. The decoder retains only this
intersection in the winning table. It tries both bits at each retained
entry before filtering the next layer. Reordering factors
preserves the final score while changing the sequence of these intersections.
The separation applies to this evaluation strategy. It gives no lower
bound for every algorithm computing the convolution.

### An intrinsic interpretation of the layer size

[Karthik Sheshadri, Theorem 1 (preprint)](https://arxiv.org/pdf/2607.23471v1)
considers the matrix of distances to a binary linear code. Its rows and
columns range over received words on opposite sides of a fixed cut.
The least number of terms in a representation

    distance(x,y) = min over j of (Lⱼ(x) + Rⱼ(y))

is exactly the number of live states, even allowing arbitrary functions
of the two halves. This result concerns Hamming distance over **all**
received words. It does not require the factorization to come from
a trellis.

The [Lean proof](../../Applications/Matroid/CodeFactorRank.lean) follows
Sheshadri's Proposition 1 and Lemmas 2–3 for the factorization claim
over ℝ ∪ {+∞}. The paper also treats tropical and Kapranov ranks,
outside this formalization. The proof works for any finite field.
Each state permits every pairing of its left and right halves, so
separate minima in a fibre give one term. Conversely take one codeword
per state. Crossing two different representatives gives strictly positive
distance. A term attaining zero on both diagonal entries would sum to
zero on the crossed entries too, contradicting the lower bounds.

Assign each cut its min-plus factorization rank. T(w)/2
is exactly the minimum sum of these ranks over the nonterminal cuts
of an order with every rank at most 2^w. Thus doubling the cap on
individual ranks can reduce the optimum sum by an unbounded factor,
even with growing primal and dual distances. This compares rank
profiles. It does not bound the runtime of general distance algorithms.

### Checked comparison on one product

The [coordinate factors](../../Applications/Matroid/SyndromeProduct.lean)
use finite convolution and signed integer fees. For distinct coordinates,
permutation preserves the entire score function. The [live support](../../Applications/Matroid/SyndromeSupport.lean)
counts exactly the classes of completable prefixes distinguished by their
possible suffixes. The [pruned table](../../Applications/Matroid/SyndromeScores.lean)
retains their exact prefix scores. The decoded word attains the value at
zero. A scalar score loses the identity of tied witnesses.

The [selector](../../Applications/Matroid/SyndromeEvaluation.lean) detects
infeasibility or attains the minimum number of bit trials under the live
support cap. The [checked client](../../Examples/MatroidTrellisProduct.lean)
uses the same growing-distance codes for three comparisons. For each
distance target and factor k, both codes (primal and dual) are nonzero
and meet the target. Starting at the smallest feasible peak and doubling it,
each of the following smaller-cap minima exceeds k times its larger-cap
counterpart. Each optimization ranges over all coordinate orders.

* `rank_separation` sums ranks at cuts 0 through n−1 with a peak rank cap
  on cuts 0 through n.
* `edge_separation` counts legal labelled edges at all n stages of the
  conventional minimal binary trellis under the peak state cap.
* `evaluation_separation` counts both bit trials per live nonterminal
  syndrome for sequential pruned evaluation of the same product, for
  every fixed choice of signed fees.

For an executable comparison on the 17 labels, charge zero for bit zero
and ((11i+4) mod 19)−9 for bit one, starting at i = 0. The direct convolution
stores all eight scores at every step. In syndrome order 0 through 7,
least significant bit first, it gives [−36, −35, −37, −36, −35, −36, −36, −37].
Two live states are infeasible. Four and eight give the same minimum −36
at zero in 102 and 98 bit trials respectively. A separate tied zero-column
check exercises coincident contributions. These statements concern the
specified sequential evaluation and its live keys. They give no general
algorithmic lower bound on time or memory.
