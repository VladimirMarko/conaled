# Finite convolution, sparse monoid semantics and proper closure

This implements the first three capabilities in [#681](https://github.com/VladimirMarko/conaled/issues/681):
finite-decomposition convolution [#682](https://github.com/VladimirMarko/conaled/issues/682),
sparse monoid semantics [#683](https://github.com/VladimirMarko/conaled/issues/683),
and proper weighted word closure [#684](https://github.com/VladimirMarko/conaled/issues/684).
The [research report](generalized-convolution-and-closure.md) records the primary
sources and the separate assumptions needed for further extensions.

## Independent constructions

[Finite.lean](../../Applications/Convolution/Finite.lean) uses Mathlib's
`Finset.HasMulAntidiagonal` to enumerate every multiplication fiber. Associativity
is proved by reindexing the two finite sets of grouped triple factorizations.
Neither index multiplication nor coefficient multiplication must commute.
`Finite.Series` distinguishes convolution multiplication from pointwise
multiplication; its semiring instance and `Finite.mapCoefficients` use these
proved laws. Units use decidable equality on indices. `finiteAntidiagonal`
provides an explicit finite-carrier enumeration without installing an overlapping
global instance. It is not a closure hypothesis.

The executable word enumeration comes from the original `splits` list and its
proved absence of duplicates. `word_convolution` recovers the existing recursive
multiplication; `wordEquiv` bundles the specialization as a semiring equivalence.
The old word API, derivative laws and implementation remain unchanged. The
executable word adapter requires decidable letter equality; classical equality
can be selected for purely mathematical use. The original word implementation
still works without that requirement. No efficiency improvement is claimed for
enumerating a finset instead of using the old structural recursion.

[Sparse.lean](../../Applications/Convolution/Sparse.lean) uses executable lists
of monoid elements and coefficients, allowing duplicate keys and zero entries.
Its mathematical decoder is Mathlib's `MonoidAlgebra`. Multiplication needs a
monoid and semiring; normalization additionally needs decidable index equality.
The decoder is noncomputable, while the list operations themselves are
executable. Finite support permits multiplication even on infinite groups with
infinite full multiplication fibers.

`denote_mul`, `denote_normalize` and `normalizedMulSquare` provide the semantic
contracts. `denote_push` reuses Mathlib's monoid-homomorphism pushforward, which
adds coefficients when keys collide. `word_denote`, `word_mul`,
`word_normalize_eq` and `word_normalize` recover the old word representation and
its multiplication/normalization contracts without converting its lists.
`Finite.monoidAlgebra_mul` connects finite-support and all-function multiplication
when the index monoid supplies finite fibers. A finite polynomial representation
is not closed under star: even a single nonempty word generates infinitely many
supported words.

[Proper.lean](../../Applications/Convolution/Proper.lean) retains arbitrary
semiring coefficients and constrains only the operand by `Proper f`, meaning
`f [] = 0`. `properStar` specifies a coefficient as the sum of powers through the
output-word length. `pow_apply_eq_zero` proves that all higher powers contribute
zero. The separately defined `closureApprox` repeatedly unfolds `1 + f * x`;
`evalProperStar_correct` proves that this executable evaluator realizes the
finite-power specification. There is no asymptotic improvement claim.

Both unfold equations hold for proper operands. `proper_solution_unique` proves
uniqueness of `x = f*x + r`, and `eq_properStar_mul` identifies its solution with
`properStar f * r`. The result of closure has empty coefficient one and need not
be proper. The finite evaluator is defined on all inputs, but its closure and
uniqueness laws require properness. `no_nat_nullable_star` proves that an operand
with empty coefficient one cannot admit even a left-unfold star over natural
numbers.

## Preservation and combined clients

`map_properStar` shows that coefficient semiring homomorphisms preserve the finite
construction. `support_properStar` recovers language star from natural-number
coefficients; it relies on properness and retains the distinction between a
count and its nonzero test. No statement about cardinalities of arbitrary parse
witness types is inferred.

`derivative_properStar` gives the consuming derivative law.
`ClosureMachine.nextTerm` uses the existing weighted-language term and
concatenation machine after the first character. `run_nextTerm` derives its
observation from the existing coalgebra-morphism theorem. It makes no finite-state,
minimization, runtime sharing or full weighted-regex completeness claim. This is
a compositional interpreted client of the library law, not a new source frontend.

[GeneralizedConvolution.lean](../../Examples/GeneralizedConvolution.lean) retains:

- Cauchy coefficient four from the four decompositions of three.
- Finite-group convolution and a proper-at-identity operand whose square returns
  to the identity, separating binary finiteness from finite repeated factorization.
- Sparse multiplication on the infinite group of integers and a pushforward
  collision adding weights three and four.
- Recovery of the original word-polynomial product coefficient ten.
- Matrix coefficients that distinguish the two multiplication orders.
- Ambiguous proper closure with expected count seven, its Boolean support, and
  the same count through the existing compositional machine.
- `combined_unfold`, transporting closure's unfold law to generalized convolution
  through `wordEquiv`, and a coefficient interpretation preserving the combined
  construction.
- Empty and zero cases and the natural-number nullable-star obstruction.

These cases use the public preservation results. Exact numerical expectations
are checked by kernel reduction, without native-evaluation axioms.

## Adoption and remaining work

Adopt the finite-decomposition semiring, sparse monoid decoder and proper word
closure as separate library interfaces. Their combination reuses semiring
homomorphisms, an equivalence and existing squares; it needs no new universal
preservation record or duplicate language-machine proof. Direct library callers
supply the structures their construction uses. Machine clients still select an
initial series/term and its observation; an arbitrary nullable operator needs
additional laws.

There is some adapter cost: word indices use `FreeMonoid`, and executable finset
and normalization adapters need equality decisions. Keeping the original word
API avoids imposing these on old callers. General sparse terms share the old
list representation, so their word specialization needs no runtime conversion.
These checked clients establish reuse, not a general author-productivity result.

The remaining choices are reconciled in the milestone synthesis below.

## Validation scope

The three modules and retained examples are imported by `SquareApplications`.
Formal acceptance uses the repository's isolated candidate build and exhaustive
proof audit, followed by independent Standards and Spec review. Review receipts,
exact candidate identity and command outcomes belong to the task's review record;
the declarations above state the delivered mathematical contracts.

## Milestone synthesis after nullable closure and shuffle

The combined word client above still decides the common interface question
for [#681](https://github.com/VladimirMarko/conaled/issues/681). The direct
coefficient and the language machine both give seven. The support map
retains acceptance and forgets multiplicity. Their comparison uses an
existing square, coefficient homomorphism and machine observation. Keep
those interfaces. Another domain needs to exhibit a missing preservation
law before [#235](https://github.com/VladimirMarko/conaled/issues/235) or
[#290](https://github.com/VladimirMarko/conaled/issues/290) changes them.

| Client | Reuse | Obligation that stays with the caller |
|---|---|---|
| All functions or sparse lists | Use finite multiplication fibers for arbitrary coefficients on an index monoid. Use sparse multiplication for finite inputs, including infinite groups. | Choose the enumeration or representation. Supply equality for executable normalization. Neither path licenses arbitrary repetition. |
| [Nullable words](nullable-weighted-closure.md) | Use the proper recursion for natural counts. With a chosen scalar star, reuse the nullable construction and its proper specialization. | Prove the scalar laws used by each transport. An empty factor can repeat without consuming a letter. Extended counts can report infinity. Naturals cannot satisfy the unfold law in that case. |
| [Repeated-letter shuffle](witness-convolution.md) | Count decomposition witnesses before mapping coefficients. Group by length to obtain binomial weights. | A relation loses distinct choices with the same outputs. Keep ordered coefficients. Divide by factorials only where the required units exist, as the characteristic-two control shows. |
| [Polynomial jets](../../Examples/NormalizedJets.lean) | Send normalized coefficients to a truncated power sum. Compare with smooth evaluation on the entire polynomial algebra. | Supply a nilpotent increment or use the displacement of an augmentation. An evaluation can lose coefficients even when the two routes agree. |

[The jet comparison](../../Applications/AD/NilpotentJets.lean) uses the
factorial identity for Hasse derivatives. It identifies each normalized
coefficient with the coefficient of the translated polynomial. Ordinary
polynomial evaluation then supplies multiplication and composition. Every
extra term past the cutoff vanishes. This avoids a second convolution proof
specialized to real scalars and leaves the ordered rescaling theorem intact.
The smooth comparison uses freeness on one generator. The compiler theorem
substitutes the actual iterated derivatives of the source evaluator.
Augmentation naturality allows the order to change with the target.

At the cubic stage the term of degree three survives, disappears on
quadratic truncation and would be six times too large without normalization.
The substitution ε ↦ ε + ε² sends the square to ε² + 2ε³. These tests
exercise algebra maps and finite sums. They give no runtime guarantee
for a compiled differentiator.

### Follow-up boundaries

Keep finite category arrows, a public coalgebra interpretation and a
coherent Day comparison with the [witness research scopes](witness-convolution.md#caller-costs-assessment-and-follow-up-ownership)
under #681 until a client needs them. Respectively require a multi-object
factorization example, a morphism comparison preserving the observation,
and a triangle and pentagon preserving repeated-letter choices.
The [epsilon-cycle obligations](nullable-weighted-closure.md#adoption-and-epsilon-cycle-obligations)
need a matrix and run semantics client. Defer FFT, analytic and general
infinite-sum extensions until there is a specific normalization or
convergence contract. The first milestone requires no migration to
any of these constructions.
