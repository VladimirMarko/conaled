# Finite countermodels for semigroup identities

For the distinction between refuting universal agreement and supplying
a finite witness, see [positive separation](positive.md).

[Project #1027](https://github.com/VladimirMarko/conaled/issues/1027)
extends [semigroup identities](semigroups.md). Keep the fast decision by
word equality. When a reader wants to check a negative result, send the
first word. The reader can reconstruct a finite semigroup from that word
and evaluate the two original trees in it. The reader need never trust
that the producer sent the right word.

For example, take 010 and 001. Keep the empty word, 0, 1, 01, 10 and
010, with one extra zero element (distinct from the letter 0). Multiply by
concatenating, sending any missing result to zero. The first tree evaluates
to 010 and the second to zero. A descriptor consisting only of the letter
0 sends both trees to zero. That certificate fails even though the identity
is false. The commutative model in the earlier experiment misses the
permutation for every assignment.

## The bound and its cost

A [window](../../../Examples/FactorLibrary.lean) lists words. Membership
of a concatenation implies membership of each part. Hence a failed lookup
can never be repaired by further multiplication on either side.
`FactorModel.product` proves projection preserves concatenation and
associativity follows on the hits by projecting list associativity. Zero
is absorbing. Every variable maps to its projected singleton, including
variables absent from the list.

[`detects_at`](../../../experiments/expressions/finite/Semantics.lean)
needs only membership of the left word. Equality of the two folds recovers
word equality because projection is injective at that word. This gives
two constructions for a left word of length n over k distinct letters.

* List the prefixes of all suffixes. Counting occurrences, including
  repeated empty factors and a single zero cell, gives
  1 + (n + 1)(n + 2)/2 entries. `cover` proves surjectivity and
  [`card_bound`](../../../experiments/expressions/finite/Compare.lean)
  bounds the actual cardinality. Exchanging the trees lets a producer use
  the shorter word.
* [Length truncation](../../../experiments/expressions/finite/Lengths.lean)
  uses every word of length at most n over the k letters and zero.
  `length_size` gives 1 + Σᵢ₌₀ⁿ kⁱ entries. This can be a shorter list on
  a unary alphabet. Neither construction enumerates the ambient alphabet.

[Measurements](../../../experiments/expressions/finite/Cases.lean)
use binary variables. Tree sizes count leaves and forks after substitution.
The certificate contains only the letters in the third column.

| Pair | Input nodes | Letters | Factor entries | Distinct cells | Length entries |
|---|---:|---:|---:|---:|---:|
| 010 and 001 | 5 + 5 | 3 | 11 | 7 | 16 |
| Nested locals, 01001 and 010010 | 9 + 11 | 5 | 22 | 13 | 64 |
| 32 shared letters followed by 1 and 0 | 65 + 65 | 33 | 596 | 67 | 17,179,869,184 |

Replay counts the factor entries and deduplicates cells. It computes
the final column by the proved recurrence and also enumerates the
64-entry example. `far_apart` proves rejection for every prefix length.
The last row deliberately keeps both letters in the descriptor.

There is no search for a multiplication table or assignment. For the last
pair the checker folds 66 leaves and 64 products. Each projection can scan
595 entries and compare lists of up to 33 letters against the candidate.
The factor occurrences contain 6,545 letters in total, counting repeated
positions (sum of i times 34 − i for i from 1 to 33, with the difference
taken first). These are logical sizes. Allocation depends on list sharing.
The enumeration for measuring cardinality performs extra projections.
No minimality or runtime advantage over comparing normal forms follows.

## Author and host

[The 77-line extension](../../../experiments/expressions/finite/finite.forms)
reuses the original fusion law twice in `recover`. An arbitrary operation
and map out of words suffice if the map preserves multiplication and
reflects equality at the selected word. The author instantiates this
lemma with the factor model, proves both implications for finite validity,
transports the previous decision and independently defines `matchesAt`.
A false result from that last test certifies separation. A true result
only records agreement at this descriptor and assignment.

The [direct proof](../../../experiments/expressions/finite/Semantics.lean)
uses mathlib's multiplicative lift, a short induction and rewriting.
The author repeats the carriers, maps and endpoints of both fusion steps.
[Comparison](../../../experiments/expressions/finite/Compare.lean)
identifies the quantified propositions, decisions and tests, including
the polarity of the certificate check. The direct checker also accepts
the empty list as input. All descriptors must pass the evaluation test.
Both routes share the factor library and generated trees. This checks the
negative answer independently of the normalizer, within the same Lean
development. It assumes the supplied trees are the intended inputs.

The first missing author operation in building the model itself is forming
the carrier with one zero and a word carrying a membership proof, then
eliminating those cases in multiplication. The current imports provide
neither a generic construction for that datatype nor the list closure and
counting proofs. The host supplies these, decidable equality on cells and
the map laws. The author can quantify over smaller models without knowing
how this particular one is built. Keep that distinction in future
experiments with data definitions and induction.

## Which principle is needed?

Use small types throughout. `FiniteAgreement` quantifies over semigroups
with an explicit covering list and decidable equality. With decidable
variable equality, `finite_iff` proves equivalence with validity in all
semigroups and `rejection` realizes the negative case by a descriptor.
`finite_models` separately gives the usual classical statement with
mathlib `Finite` and arbitrary variables.

[Principles](../../../experiments/expressions/finite/Principles.lean)
asks what suffices without a variable equality test. For each X,
`exact_requirement` equates completeness for the explicit finite tests
with the following proposition.

> Whenever every function from X to Bool agrees on x and y, x equals y.

For necessity take one-letter trees. In any test, equality with the value
assigned to x gives a Boolean observation. For sufficiency color both
words by any Boolean observation, use the finite model of the colored
left word, and recover the original lists one position at a time.

At X = Prop completeness implies double negation elimination. Under
propositional extensionality, a doubly negated proposition and True
cannot have different Boolean observations. Observation equality is
decidable, so the two propositions are equal. Now one can prove existence
of an observation separating True and False and use it to classify every
proposition. Conversely such a classifier tests equality propositions
for any X. Thus `all_alphabets` equates uniform completeness with
existence in Prop of a Boolean classifier. The final example transfers
this equivalence to the authored finite law.

These theorems concern implication and existence. They supply no general
program extracting a coloring from unequal variables. The reported
dependencies of `finite_iff`, `exact_requirement` and `all_alphabets`
are propositional extensionality and quotient soundness. This comparison
inside Lean establishes no independence result over a weaker foundation.

## Replay

Run `bash experiments/expressions/finite/replay.sh` from the repository
root in the project shell. It builds the shared library, concatenates
the original laws and clients with the extension, emits and replays
explicit Lean, checks the standalone proofs and compares the observations.
The printed temporary directory retains generated files and logs.
