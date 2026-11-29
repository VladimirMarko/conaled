# Nullable weighted word closure

[Nullable](../../Applications/Convolution/Nullable.lean) extends the existing
proper word closure using a selected scalar star. The first coefficient model
is extended natural numbers, `ℕ∞`: zero has star one, and every nonzero
coefficient has star infinity. Addition still counts multiplicity.
[Checked examples](../../Examples/NullableConvolution.lean) retain a finite
count of seven for a proper operand, compute nullable counts and rejection,
transport coefficients, and count one particular infinite type of empty parses.

## Source comparison and selected laws

Elliott's [convolution manuscript](https://conal.net/papers/convolution/convolution-long.pdf),
Lemma 11 and Appendix A.8, places the starred empty coefficient to the left of
the derivative product. Lemma 4 constructs a solution of an affine equation;
it does not assert that every solution is that one. Here the derivative formula
is proved from the constructed closure, rather than inferred from arbitrary
nullable unfolding.

Bloom, Ésik and Kuich's
[Partial Conway and iteration semirings, v1](https://arxiv.org/pdf/0712.2952),
Definitions 3.1–3.2, distinguish star on an ideal from total star and specify
sum/product identities. Corollary 5.9 covers proper word series over any
semiring; Remark 5.11 describes extension from coefficient Conway structure to
all word series. Their introduction includes `ℕ∞` as an extension of natural
counts. These results guide the comparison; the Lean implementation below
claims only its separately listed theorems.

| Interface | What it supplies | Use here |
| --- | --- | --- |
| Scalar operation only | A chosen value `r∗` for each coefficient | Native `KStar`; enough to construct the normalized finite recurrence |
| Left unfold | `r∗ = 1 + r*r∗` | Separate `LeftStarUnfold` law; derives left word unfolding and `0∗ = 1` |
| Conway / partial Conway | Sum/product-star identities, with an ideal domain in the partial case | Both scalar identities are checked for `ℕ∞`; general series and matrix liftings are not asserted |
| Kleene induction | Order bounds and induction over an idempotent semiring | Existing Mathlib Kleene algebras specialize to `LeftStarUnfold`; counting does not require this stronger interface |
| Complete sums | Indexed sums with partition and distributivity laws | An alternative semantic contract; a general equality with this construction would require a further proof |

The pinned [Mathlib Kleene interface](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/Kleene.lean)
explicitly extends `IdemSemiring`. The checked `ExtendedCount.not_idempotent`
shows why that interface cannot express the retained counting operations.
Operation choice and laws remain separate; no global Kleene-algebra instance
is installed on extended counts. Their star instances are scoped by
`Convolution.ExtendedCount`.

## Construction and recovery

Let `a = f []`, let `b = properPart f` remove only that coefficient, and let `e`
be the series concentrated at the empty word with coefficient `a∗`. Define

```text
g = e * b
nullableStar f = properStar g * e
```

The body `g` is proper for every scalar operation. The existing proper solution
theorem therefore gives `x = g*x + e` for the constructed `x`. Its empty
coefficient is `a∗`. At a nonempty word, expanding finite convolution gives

```text
x (c :: w) = a∗ * (derivative c f * x) w
```

Equivalently, this sums over nonempty prefixes of `c :: w`, with the remaining
suffix strictly shorter. `derivative_nullableStar` states the whole-series
equality. Coefficient multiplication may be noncommutative; the leading `a∗`
is not moved across the derivative coefficient. No infinite summation or
commutative-multiplication assumption occurs in these proofs.

With `LeftStarUnfold`, expanding the scalar factor proves
`nullableStar f = 1 + f * nullableStar f`. The normalized consuming equation
has a unique solution by the existing `proper_solution_unique` theorem.
This does not establish uniqueness for arbitrary nullable unfold equations:
`ExtendedCount.nonunique_unfold_solution` checks that `x=1` satisfies
`x = 1*x + 0`, but differs from `1∗*0=0`.

For proper `f`, the sole extra requirement for exact recovery is `0∗=1`.
Then `e=1`, `b=f`, and `nullableStar_eq_properStar` identifies the two closures.
Left unfolding implies that scalar requirement. Natural-number coefficients
still use the original proper construction, with no total scalar star added.
The existing `no_nat_nullable_star` rejects even left unfolding when the
empty coefficient is one.

`map_nullableStar` takes an ordinary semiring homomorphism and the additional
equation `φ(r∗)=(φ r)∗`. It derives preservation of the entire construction from
`map_properStar`, finite convolution transport, and the scalar equation. No
extra star laws on either side are needed for this transport theorem.
The concrete `supportCoefficient` forgets extended counts to zero/one languages;
its scalar-star preservation is proved and consumed by `support_transport`.

## Checked clients and witness comparison

The nullable input has coefficient one at the empty word, two at `[false]`,
and zero elsewhere. Its closure has coefficient infinity at the empty word,
at `[false]`, and at `[false,false]`, but zero at `[true]`. These calculations
use the public recurrence and distinguish unlimited empty repetition from an
impossible consuming step. They are semantic Lean results, not runtime or
complexity measurements.

A separate matrix control uses an intentionally non-unfolding scalar operation.
The recurrence remains available under its operation-only contract: the correct
left factor gives matrix entry one, while moving it to the right gives zero.
`operation_does_not_supply_unfold` proves that this operation cannot satisfy
`LeftStarUnfold`. It tests the separation of construction from unfolding laws;
it is not proposed as the nullable counting model.

The earlier proper operand has weight two on a singleton and three on a
two-letter word. The singleton pair contributes four and the two-letter piece
contributes three. `proper_count_seven` recovers seven after the coefficient map
`ℕ → ℕ∞`, through proper-closure recovery and the existing checked count.

The existing [witness isomorphisms](../../Applications/Languages/Witnesses.lean)
retain a list of nullable parses before the first consuming parse. This is the
information represented by the scalar-star factor. For the particular family
with one empty witness and no consuming witnesses, `emptyStarParse` injects
natural numbers into empty-word star parses via `nullableStarIso` and lists of
repeated units. `empty_witness_count` proves its extended cardinality is infinity,
agreeing with the nullable coefficient above. The derivative isomorphism is also
retained at its full type. No finite cardinality, weight assignment or general
cardinality-preservation theorem is inferred for arbitrary witness families.

## Adoption and epsilon-cycle obligations

Adopt this construction for word series with a specified scalar star, and use
the precise law needed by each theorem. Retain direct proper closure for ordinary
natural counts. The concrete extended-count model additionally has checked
Conway sum/product identities. This does not yet package a general Conway
interface or prove all-series Conway identities, right unfolding in full
generality, least-solution semantics, or complete-sum semantics.

A finite automaton with epsilon-transition matrix `E` needs a chosen matrix
closure `E*`. For row-vector convention, a prospective word semantics has shape
`initial * E* * A(c₁) * E* * ... * A(cₙ) * E* * final`.
Scalar closure alone does not prove the matrix laws or correctness of epsilon
elimination. Bloom–Ésik–Kuich, Definition 3.4 and Corollary 3.6, provide the
matrix-construction comparison to formalize. A consumer must prove its chosen
matrix closure, state-order/block comparisons, coefficient transport and run
semantics. Relating a chosen closure to all runs or a least solution needs the
corresponding summation/order contract. These obligations and a full automata
compiler remain with #681 and the language programme; they are not delivered
by the bounded nullable-series result.
