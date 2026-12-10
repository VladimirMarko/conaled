# Convolution over decomposition witnesses

Issue [#686](https://github.com/VladimirMarko/conaled/issues/686), within
[#681](https://github.com/VladimirMarko/conaled/issues/681) and #743.
Assessment date: 2026-11-29.

**Decision: adopt the finite witness presentation for word splits and
multiplicity-aware shuffle, with a sum-level associativity contract.** The
integrated adapters recover native word convolution and finite multiplication
fibers. A checked natural-number coalgebra interpretation supports later Mathlib
reuse. Coherent witness composition, a categorical realization, and the full
shuffle-to-Jets bridge were separate follow-up scopes; #820 delivers the latter below.

The earlier [research](generalized-convolution-and-closure.md) and
[implementation assessment](convolution-foundations-implementation.md) supplied
the questions and recovery targets. This comparison uses Lean `v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and repository base
`e1b2c1f0f606e45221d2a4109f07c988e42af99e`. History at `02df448f` and
`7503ef05` explains the native word/witness and finite/sparse interfaces.
The preserved [comparison probes](../../experiments/witness-convolution/README.md)
give exact source hashes and reproduction commands.

## What the integrated interface proves

[`Decomposition.lean`](../../Applications/Convolution/Decomposition.lean)
assigns each output `x : M` a finite type `D.Witness x` with ordered labels
`D.left d`, `D.right d`. Finiteness covers the **whole output family**.
Finitely many witnesses for each fixed label pair is insufficient when there
are infinitely many pairs contributing to an output.

For every semiring `R`, with no commutativity assumption on multiplication,

```text
D.convolution f g x = ∑ d : D.Witness x, f (D.left d) * g (D.right d).
```

`Reassociation` supplies an equivalence

```text
(Σ d : D.Witness x, D.Witness (D.left d))
  ≃ (Σ d : D.Witness x, D.Witness (D.right d))
```

preserving the ordered triple `(a,b,c)`. `convolution_assoc` expands the two
sums, reindexes by this equivalence, and uses `(f a * g b) * h c =
f a * (g b * h c)`. The final convolution law is derived rather than a field
of the structure.

`UnitData` supplies a decidable predicate `isUnit` and, for each output, exactly
one witness with unit left label and exactly one with unit right label. Their
other labels equal that output. `UnitData.coeff` is the 0/1 indicator, and
`unit_left`/`unit_right` follow by eliminating the other summands. This permits
several identity labels, as a multi-object category needs. Associativity does
not require unit data.

These data do **not** assert coherent witness composition. The independent
[`ContractProbe`](../../experiments/witness-convolution/ContractProbe.lean)
constructs a twist of shuffle reassociation which preserves the ordered factor
triple and hence every weighted associativity equation, but changes a binary
witness after contraction of the middle unit. Its
`twisted_triangle_failure` separates the unit triangle from the sum laws.
The canonical map passes that particular case; universal triangle and pentagon
proofs are not supplied. Repeated use of scalar associativity proves equality
of bracketed sums, not equality of the witness transport paths.

## Why relational existence is insufficient

[`RelationalConvolution.lean`](../../Examples/RelationalConvolution.lean)
checks the exact eight-element example `{e,a,b,c,p,q,r,z}`. The identity is `e`;
the only other nonempty products are

```text
a·b = {p,q},   p·c = {z},   q·c = {z},   b·c = {r},   a·r = {z}.
```

The file proves relational associativity, both identity laws, constant source
and target maps with weak compatibility, and an additive degree with only the
identity at degree zero. Locality fails: equal source/target does not make
`a·a` nonempty. For natural-number delta functions,

```text
((δa ⋆ δb) ⋆ δc)(z) = 2,       (δa ⋆ (δb ⋆ δc))(z) = 1.
```

The two relevant intermediate-witness types have cardinalities two and one;
`no_reassociation` rules out an equivalence between them. Existential
recognition still satisfies associativity.

The target is the weak catoid axioms printed in
[Cranch–Struth–Wagemaker, v1 §2][catoids] and the arbitrary-semiring lifting
claimed in [v1 Theorem 4.2][lifting]. The result does not reject functional
category composition or the idempotent/Boolean observation. Existence equates
possible outcomes; ordinary addition also counts how many times they occur.

## Recovery and native callers

### Multiplication fibers and word splits

[`MonoidDecomposition.lean`](../../Applications/Convolution/MonoidDecomposition.lean)
uses a supplied `Finset.HasMulAntidiagonal M` for a monoid `M`.
`fiberEquiv` identifies its witness with
`{p : M × M // p.1 * p.2 = x}`, preserving both labels.
Its reassociation sends `((a*b,c),(a,b))` to `((a,b*c),(b,c))`;
the inverse and factor equations are proved. Units are `(1,x)` and `(x,1)`.
Only identity recognition is needed for the unit indicator; arbitrary monoid
equality is not needed for the witness maps.

`convolution_eq` recovers `Finite.convolution` exactly.
`unit_eq` recovers `Finite.unit` at that API's `DecidableEq M` assumptions.
`monoidAlgebra_mul` reuses the existing finite-support comparison.
The ordered coefficient factors are never exchanged.

[`WordDecomposition.lean`](../../Applications/Convolution/WordDecomposition.lean)
packs native `splits w` with `splits_nodup` directly into a finset.
It selects this antidiagonal locally and inherits the monoid witness maps.
`fiberEquiv` identifies witnesses with append factorizations, and
`convolution_eq` recovers the native recursive convolution through
`convolution_splits`. `unit_eq` recovers `epsilonFn`.
`wordEquiv_mul` connects the existing bundled `wordEquiv` at its original
decidable-letter-equality assumptions.

The new word evaluator, reassociation, units, and comparison with native
`Series` require **no `DecidableEq α`**. A checked client computes the count
three for `[id,id]` with letters of type `ℕ → ℕ`.
The position alternative `Fin (w.length + 1)` with `take`/`drop` labels is also
checked in `RecoveryProbe`; the duplicate-free splits route recovers the
existing implementation with less adapter code.

### Shuffle

[`Shuffle.lean`](../../Applications/Convolution/Shuffle.lean) uses a Boolean
choice for each output position, with false/true selecting its left/right
subword. Equal letters at different positions remain distinct choices.
Both iterated witness families are put in bijection with ordered three-colour
assignments. `leftFactors_encodeLeft` and `rightFactors_encodeRight` prove that
these assignments retain the ordered three subwords. Reassociation and both
weighted unit laws then use the generic theorems.

Ordinary callers have `Shuffle.convolution`, `unit`, associativity and unit
theorems, plus computation equations:

```text
(f ⋆ g)([])    = f([]) * g([])
(f ⋆ g)(a::w)  = ((fun u => f(a::u)) ⋆ g)(w)
                + (f ⋆ (fun v => g(a::v)))(w).
```

[`WitnessConvolution.lean`](../../Examples/WitnessConvolution.lean) checks:

- Two distinct witnesses with the same labels `([a],[a])` at `[a,a]`.
  The coefficient is two over `ℕ`; Boolean existence is true.
- Three identical singleton factors have coefficient six in both bracketings.
- Empty-word and general unit clients.
- Noncommutative natural-number matrix coefficients: one multiplication order
  has the tested entry two, the reverse order zero. Word convolution gives
  one versus zero for the corresponding unique split.
- Integer cancellation: a zero sum despite contributing nonzero factors.
- Native series recovery, infinite parse fibers, and a finite parse count.

The computations are executable checks, not timing or asymptotic benchmarks.

## Observation maps and their assumptions

| Observation | Exact integrated contract | What it forgets |
|---|---|---|
| Coefficient change | `map_convolution` for a semiring homomorphism `R →+* S`. | A homomorphism may identify distinct coefficients or send a nonzero one to zero. |
| Weighted parses | `Product P Q x = Σ d, P(left d) × Q(right d)`; `weighted_product` sums supplied ordered parse weights when every `P x` and `Q x` has a `Fintype`. | Parse identities with the same total weight. |
| Cardinality | `card_product` specializes those weights to one in `ℕ`. | Everything except the finite count. |
| Existence | `nonempty_product` identifies `Nonempty (Product P Q x)` with the existential recognition predicate, without finite parse fibers. | Identity and multiplicity of witnesses and parses. |
| Boolean recognition | `recognizes p q x = decide (∃ d, p(left d)=true ∧ q(right d)=true)`; `recognizes_eq_true` proves the exact predicate. | Counts and payloads. Boolean-valued inputs supply the decisions. |
| Natural-number support | `nat_support_convolution` identifies a nonzero coefficient with existence of a witness whose two coefficient factors are nonzero. | Positive magnitudes. It does not claim that every parse has nonzero weight. |

For support preservation over a general semiring, sufficient additional
conditions are zero-sum-free addition and absence of zero divisors. Observing
existence of **all parses** through weighted support also requires nonzero
weights for those parses. These are sufficient mathematical conditions, not
extra hypotheses silently added to the integrated `ℕ` theorem.
The integer cancellation example, and `ContractProbe`'s nonzero matrix
zero-product and inhabited zero-weight examples, distinguish all three
failures.

[`DecompositionBridge.lean`](../../Applications/Languages/DecompositionBridge.lean)
is an adapter importing the word and native witness interfaces.
`concatEquiv` retains the split equation and **both** dependent parses.
`nullableEquiv` and `derivativeEquiv` reuse
`LanguageWitnesses.nullableConcatIso` and `derivativeConcatIso`; they introduce
no finite parse assumption. Concrete payloads seven and eleven survive the
nullable conversion, and the equivalences accept infinite `ℕ` parse fibers.
`nonempty_concat` gives existence; explicit `concatFintype`,
`weighted_concat`, and `card_concat` give finite observations equal to native
word convolution. The test with two and three parses per word gives eighteen
parses over a two-letter output.

The native `Witnesses` and `Parser` dependency boundaries stay lightweight.
Nullable-star isomorphisms may retain arbitrarily long lists of nullable
parses. They do not imply finite parse fibers or finite weighted nullable
closure, and this construction introduces no dependency on #685.

## Category arrows and finiteness

This is a paper construction, not an integrated category adapter. For a small
category, take total arrows as labels and complete factorizations as witnesses:

```text
M = Σ A, Σ B, (A ⟶ B)
Fact(f : A ⟶ B) = Σ Z, { (g : A ⟶ Z, h : Z ⟶ B) // g ≫ h = f }.
```

Require a finite enumeration of all of `Fact(f)`. Finite hom-sets alone are
insufficient: in the pair groupoid on an infinite object set, every hom-set is
a singleton, but a fixed arrow factors through every object.
Both iterated families flatten to a three-arrow chain with composite `f`.
Functional composition determines the grouped arrows; associativity provides
the inverse regroupings. Units are `(𝟙 A,f)` and `(f,𝟙 B)`, with equality
transports on endpoints. An executable adapter also needs decidable recognition
of identity arrows; classical recognition suffices for a mathematical one.

For literal paths of length `n`, there are `n+1` cuts of that fixed path,
even in an infinitely branching graph. This fixed-output argument conflicts
with the restriction claimed in [v1 Example 3.8(4)][paths]: infinitely many
paths between endpoints are not infinitely many decompositions of a chosen
path. This is a paper-level correction, not a new Lean rejection theorem.
For poset intervals, finite intervals supply the enumeration and bound strict
chains; a global additive grading is unnecessary.

Two distinctions from the implemented baseline remain essential:

1. **Finite support versus finite full fibers.**
   [`Sparse.lean`](../../Applications/Convolution/Sparse.lean) and the integer
   group client in
   [`GeneralizedConvolution.lean`](../../Examples/GeneralizedConvolution.lean)
   retain meaningful finite-support multiplication when a full output fiber
   is infinite. Also, over infinitely many objects the all-function identity
   indicator has infinite support; a finite-support category algebra needs a
   different unit contract or an object-finiteness condition.
2. **Binary finiteness versus closure bounds.** A finite category or group has
   finite binary fibers but may have arbitrarily long nonidentity
   factorizations. The existing two-element-group example separates these
   properties. Word/path length and finite strict interval chains supply
   bounds in their respective examples; the present generic interface does
   not supply a closure operation.

## Coalgebra interpretation: checked feasibility

Pinned Mathlib [coalgebras][coalgebra] use a commutative scalar semiring.
Its [convolution semiring][coalgebra-convolution] permits a noncommutative
target semiring with an algebra structure; the commutative convolution
instance separately requires a commutative target and cocommutativity.

The preserved `NatCoalgebra.lean` constructs `B = M →₀ ℕ` with basis `eₓ`:

```text
Δ(eₓ) = ∑ d : D.Witness x, e_(left d) ⊗ e_(right d)
ε(eₓ) = if U.isUnit x then 1 else 0.
```

It extends these maps by [`Finsupp.lift`][lift], proves coassociativity from
`Reassociation` and both counit laws from `UnitData`, constructs
`Coalgebra.Repr`, and uses `Coalgebra.Repr.convMul_apply` to prove

```text
(lift f ⋆ lift g)(eₓ) = D.convolution f g x
```

for **every `Semiring R`**. Natural-number scalars supply the algebra
structure; there is no field or factorial assumption. `Finsupp.lift` relates
all functions `M → R` to these linear maps; it imposes no finite support on
the coefficient functions. The probe obtains `LinearMap.convSemiring` and
checks its actual matrix multiplication in both orders.

There is a concrete packaging cost: Mathlib's [existing `Finsupp` coalgebra][diagonal]
is diagonal on basis vectors over `ℕ`. Merely installing a different
`Coalgebra` allowed multiplication notation in an earlier attempt to select
the default `CoalgebraStruct`. The checked probe selects both explicitly.
A public interpretation should hide that choice in a type synonym or a
deliberately selected construction. Three tensor proofs needed local
elaborator transparency settings; these are encoding costs, not mathematical
obstructions. Pinned `convNonUnitalSemiring` also takes the counital
`Coalgebra` class, whereas the direct witness associativity theorem needs no
unit data.

Linearization preserves labelwise multiplicity and all coefficient
observations in the comparison theorem. It merges witnesses with identical
labels, forgetting selected position assignments, parse payloads and the
chosen reassociation. A `Coalgebra.Repr` retains a presentation; the bare
coalgebra does not recover it canonically. The checked interpretation therefore
supports the witness interface rather than replacing its `Product`.
Mathlib's `AlgHom.convPostcomp` and `CoalgHom.convPrecomp` offer useful later
morphism reuse; an arbitrary label map does not automatically preserve
comultiplication and counit.

## Witness spans and Day convolution

A paper presentation retaining the witnesses is the span
`M × M ← (Σ x, D.Witness x) → M`, with finite output fibers, or the discrete
type-valued kernel

```text
P(a,b;c) = {d : D.Witness c // left d = a ∧ right d = b}.
```

Its product of families recovers `D.Product`. The reassociation and unit
witnesses supply candidate associator and unitor maps. A coherent
promonoidal structure additionally requires their pentagon and triangle.
The twist probe shows why label preservation alone does not discharge these
requirements.

Pinned Mathlib [Day convolution][day] assumes monoidal source and target
categories and a pointwise left Kan extension of the external product along
the source tensor. The [`DayFunctor` monoidal instance][day-functor] requires:

- Such extensions for every pair, and the unit extension from `PUnit`.
- Preservation by tensoring on either side of the target of the indicated
  `CostructuredArrow` colimits for `tensor C` and `fromPUnit (𝟙 C)`.
- The stated right-tensor preservation for the colimit shapes of
  `(𝟭 C).prod (fromPUnit (𝟙 C))` and `(tensor C).prod (𝟭 C)`.

The actual source proves the [pentagon][pentagon] and constructs
[`monoidalOfHasDayConvolutions`][day-monoidal]; introductory TODO text is not
an accurate inventory of its capabilities.
For a suitably sized category of types with cartesian tensor, the relevant
small colimit preservation can be supplied by the library. Discrete words
with append offer a prospective monoidal source for ordinary concatenation.
Partial composition in an arbitrary category, or shuffle on word labels,
does not itself provide such a tensor. A chosen realization through a larger
category must prove that colimit identifications retain the required
subwords and equal-letter position witnesses.

This is an unbuilt comparison, not an obstruction to Day methods. A useful
next test is universal three-/four-colour normal forms proving the triangle
and both pentagon paths on actual shuffle witnesses, followed by a specific
categorical comparison.

## Jets: count subsets before considering division

The existing [`Jets.jet_leibniz`](../../Applications/AD/Jets.lean) concerns
`Polynomial ℝ` and gives

```text
jet (p*q) n x =
  ∑ k=0..n, (choose n k : ℝ) * (jet p (n-k) x * jet q k x).
```

`jet_correct` and `jet_successor` supply the polynomial derivative meaning.
This is not an analytic convergence claim.
The preserved `JetsPositions.lean` proves, for any semiring and all `n`,

```text
∑ S ⊆ Fin n, f(n-|S|) * g(|S|)
  = ∑ k=0..n, (choose n k : R) * (f(n-k) * g(k)).
```

It uses Mathlib's [`sum_powerset` and `sum_powersetCard`][powerset], specializes
the result to `jet_leibniz`, and checks the shuffle length-two formula.
The central natural scalar counts the subsets; coefficient multiplication
retains its order.

The all-length bridge is now integrated in
[`ShufflePositions.lean`](../../Applications/Convolution/ShufflePositions.lean)
under #820. `coloringSubsetEquiv` identifies `Coloring Bool w` with
`Finset (Fin w.length)`, with true selecting the right factor.
`subword_true_length` and `subword_false_length` identify the factor lengths;
`convolution_subsets` reindexes the actual shuffle sum and `convolution_length`
derives its binomial coefficients over any semiring, retaining factor order.
The subset aggregation proof was promoted from the preserved experiment.

[`ShuffleJets.lean`](../../Examples/ShuffleJets.lean) connects this result to
`jet_leibniz`, the existing `towerMulSquare`, and analytic `iteratedDeriv` at
every polynomial derivative order. It checks the empty word, distinct position
subsets for repeated letters, the two-versus-one multiplicity control, and
matrix coefficients whose products change when the factors are reversed.
The resulting product is binomial convolution, not ordinary additive-index
Cauchy convolution.

Factorial rescaling is a separate contract. Central invertibility of the
relevant factorial scalars suffices, for example in a `ℚ`-algebra; a coefficient
field is unnecessary. A bounded tower needs inverses only through its bound.
No such inverse is assumed by the witness interface or subset-counting
identity. Extensions beyond polynomial jets need their own differentiability
hypotheses.

## Caller costs, assessment, and follow-up ownership

| Presentation | Work paid by its builder | Work at a coefficient call |
|---|---|---|
| Functional multiplication/category composition | Enumerate complete output fibers; derive regrouping and units from composition. | Functions, output, and coefficient semiring. |
| Relational existence | Relational associativity and identities. | Suitable for existence/idempotent observations; insufficient for the required counting law. |
| Adopted witnesses | Finite output families, ordered labels, factor-preserving equivalence, and optional unique unit witnesses. | The word/shuffle adapters supply these once. Parse sums additionally need finite parse fibers and weights. |
| Natural-number coalgebra interpretation | Linear extensions, three tensor laws, deliberate instance selection, coefficient recovery. | Raw use exposes `Finsupp.lift` and `WithConv`; a future public adapter can hide them without adding scalar assumptions. |
| Coherent family/Day interpretation | Witness coherence, chosen categorical realization, Kan extensions and colimit preservation. | Specialized clients should receive these from an adapter, rather than repeat them at each finite sum. |

Three independent design lenses examined the same initial snapshot. The
contract lens established the coherence separation and observation limits;
the implementation lens checked equality-free recovery routes; the alternatives
lens checked the natural-number coalgebra and subset/Jets constructions.
The adopted code uses the smallest checked recovery preserving native
assumptions and adds useful shuffle computation equations. This comparison is
based on statements, source inspection and checked clients, not a productivity
or performance benchmark.

Named follow-up scopes for root to attach to #681 or the appropriate owners:

1. **Finite category-arrow adapter:** total-arrow labels, complete finite
   factorization families, identity recognition, derived maps and a genuinely
   multi-object client; retain the loop/closure distinction.
2. **Witness-to-coalgebra interpretation:** package the checked free-`ℕ`
   construction with deliberate instance selection, bundled coefficient
   recovery and useful morphism comparisons, retaining witness observations.
3. **Coherent witness convolution and Day realization:** prove universal unit
   triangle and four-factor pentagon maps, then compare with a specified
   categorical convolution preserving repeated-letter witnesses.
4. **Shuffle-to-Jets length aggregation:** delivered by #820 as described above.
   Optional factorial rescaling remains separate with its own invertibility contract.

These are proposed scopes, not claims that new issues have been assigned.
The required word/fiber recovery, observation maps, selected shuffle client
and this comparison are implemented here. Formal acceptance additionally
requires the integrated build, exhaustive audit and independent Standards/Spec
review on the captured whole-task candidate. Focused checks and the preserved
probes alone do not establish that acceptance.

[catoids]: https://arxiv.org/html/2509.00168v1#S2
[lifting]: https://arxiv.org/html/2509.00168v1#S4
[paths]: https://arxiv.org/html/2509.00168v1#S3.Thmtheorem8
[coalgebra]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Coalgebra/Basic.lean#L33-L86
[coalgebra-convolution]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Coalgebra/Convolution.lean#L44-L212
[lift]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LSum.lean#L139-L174
[diagonal]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Coalgebra/Basic.lean#L382-L435
[day]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L59-L75
[day-functor]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/DayConvolution/DayFunctor.lean#L92-L119
[pentagon]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L359-L413
[day-monoidal]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L1298-L1342
[powerset]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Powerset.lean#L50-L64
