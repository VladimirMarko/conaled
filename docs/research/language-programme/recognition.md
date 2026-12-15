# How difficult is recognizing a uniform program?

A successful [bounded probe](bounded/README.md) gives one term that
works on all finite monoids with a chosen unary operation. Searching
for *some* such term has the same logical strength as searching an
arbitrary Boolean stream for a true bit. This holds even for a family
of requests that ignore the unary operation. For a programming
interface, expose a supplied term, a positive probe and an inconclusive
probe as distinct outcomes. An author who has a proof ruling out all
terms can supply that too.

## What the reductions establish

Work with monoids equipped with an injection into a bounded interval
of natural numbers. The interval may have holes. Maps are monoid
homomorphisms commuting with the unary operations, with no requirement
on the numberings. The request takes a seed and returns an element.
It must commute with every such map, including identities between
different numberings. Availability means one typed term, open in
the seed, implements the request on all those models.

The [logical reductions](../../../Examples/SearchRecognition.lean)
distinguish three questions.

| Uniform capability for every preserved request | Equivalent stream capability |
|---|---|
| Prove availability or its negation in Prop | Prove that a true bit exists or that none exists, the limited principle of omniscience |
| Infer availability from its double negation | Given that the stream cannot be all false, prove there is a true bit, the Boolean form of Markov's principle |
| Return a verified term or a proof of impossibility | Return an index with a true bit or a proof of absence |

The first two equivalences are `disjunction` and `stability`. The
last row gives functions in both directions, `fromBits` and `toBits`.
Each consumes a solver for the other task. A disjunction in Prop
alone supplies no executable solver here. The second row uses the
same principle as [finding a differing column](positive.md) but
applies to a different question.

## From programs to bits

[NumberedProbe](../../../Examples/NumberedProbe.lean) defines bit n
by trying a capped word model of size limit n. The bit records
whether that probe can emit a term. As before, a successful probe
suffices by projecting from the paired image, and a supplied
implementation guarantees success at the size of its expanded word.
The image need never be enumerated. An injection on the product
restricts to an injection on the image. At the capped word model use
positions in the list of states.

## From bits to programs

[SearchPower](../../../Examples/SearchPower.lean) inspects positions
0 through N − 1 for an index bound N. If the first hit is k, return
the seed raised to (k + 1)!. If no bit succeeds locally, return its
N! power. These positive powers agree across the apparent boundary.

[FiniteIndex](../../../Examples/FiniteIndex.lean) proves that among
powers 0 through N some two coincide. Their distance divides N!,
which is already past the first of the two. Hence the N! power is
idempotent. Every later factorial is a positive multiple of N!,
so an unseen late hit would have the same effect. If either side of
a map sees a hit, that hit gives a single exponent valid on both
sides. If neither sees one, both results in the target are idempotent
positive powers of the mapped seed and therefore equal. This proves
preservation without deciding whether a global hit exists.

A hit supplies a uniform term by repeating the seed. To go backwards,
interpret a candidate term as a word w and take the cap at its size.
If this finite model saw no true bit, w would survive the cap and
be idempotent there. Multiplying it by itself would still have to
give that same visible word. Its size would have to be zero. Yet
the answer is also a positive power of the generator. Since this
power survives, its size is positive. The finite search therefore
finds a true bit. The argument provides a positive witness.

## Costs and limits

The large finite model only enters the proof of extraction.
`size_exact` gives the expanded width W = (k + 1)! for any
implementation when the first hit is k. Since 2^k ≤ W, the number
of binary digits of W suffices as the search bound. Interpret the
term using zero for the point, addition for the product, successor
for the unary operation and one for the seed. `measured` proves
this gives W without allocating the word. `extract` uses that count.

The recurrence for `first` has N successor steps and at most N bit
queries. For a hit at 2 the expanded width is six and the extractor
checks a prefix of length three. On capped addition with maximum
one, the model uses the fallback and returns one. With maximum seven
it sees the hit and returns six. The [controls](../../../Examples/SearchPrefix.lean)
also include a stream with no hit and a hit at 63 beyond the first
63 positions. Testing the prefix itself never computes 64!.

This search bound concerns only the bit queries during extraction.
Computing W still evaluates the term with natural numbers. The direct
positive producer `powerCode` expands a factorial number of seed
copies. Computing the finite request literally can also involve a
huge power. Neither is a practical powering algorithm. The upper
reduction may enumerate a large capped word model, and the solver
passed to it has its own costs.

`no_local_decider` rules out a correct Boolean decider whose answer
on the encoded family is determined at the all-false stream by some
finite prefix. A pulse just outside that prefix changes availability.
This is a conditional impossibility theorem. It does not establish
that every function in the host satisfies the locality assumption.

## Dependencies and replay

[SearchFintype](../../../Examples/SearchFintype.lean) connects the
numbered formulation to the original finite models. Picking a
numbering for an abstract finite type uses classical choice.
`runs_iff` proves agreement for each candidate term. The particular
stream request computes from the cardinality alone. The comparison
also gives the two propositional equivalences for the earlier model
interface.

Run the following after building the imported examples.

```sh
lake build Examples.SearchPrefix Examples.SearchFintype
lake env lean --stdin <<'LEAN'
import Examples.SearchPrefix
import Examples.SearchFintype
open BoundedProbe.Numbered BoundedProbe.Numbered.Search
#print axioms disjunction
#print axioms stability
#print axioms fromBits
#print axioms toBits
#print axioms no_local_decider
#print axioms within_bits
#print axioms expansion
#print axioms runs_iff
#print axioms reduce
#eval [trial 2 1, trial 2 7]
#eval answer (pulse 2) six
#eval first (pulse 5000) 5000
#eval first (pulse 5000) 5001
LEAN
```

The first seven reports use propositional extensionality and quotient
soundness. Only the last two also report classical choice. The trials
give the two model observations above, recover index 2, then return
none and index 5000 on successive prefixes. The dependency reports
describe these Lean proofs. They supply no independence result for
a separate formal foundation.
