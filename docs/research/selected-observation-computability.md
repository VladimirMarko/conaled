# Selected observations in ordinary and oracle settings

[#792](https://github.com/VladimirMarko/conaled/issues/792) adds a bounded
[observation contract](../../Applications/OracleComputation/SelectedObservation.lean)
and [checked clients](../../Examples/SelectedObservation.lean). A pure total
construction can contain an unavailable oracle value while its first projection
lowers to ordinary code. Selecting the oracle value instead requires an
implementation of that capability. The construction's syntax is unchanged.

## Source, observations and executable evidence

The source fragment contains natural-number variables, constants, successor,
one unary query primitive, finite products and their projections. Scalar
expressions reuse `SquareKit.FinitaryTerm`; `Source` adds only typed product
construction and observation. Scalar substitution expresses composition with
named input computations. This is a small observation-normalization layer,
not a replacement for the existing simply typed compiler or oracle language.

`Source.denote` interprets this fragment using an arbitrary **total** mathematical
function `Nat → Nat`. It may be noncomputable. `normalize_correct` proves that
normalizing product projections preserves the complete selected result.
`Source.denote_bind`, `Source.bind_assoc`, `Scalar.code_bind` and the existing
`FinitaryTerm.fold_bind` connect source substitution, mathematical composition
and substitution of selected code. Laws are derived from constructors and the
primitive interpretation, without assuming correctness for every composite.

The target is the existing `OracleComputation.Code`, with partial denotations
`Nat →. Nat`. Its ordinary counterpart is Mathlib's `Nat.Partrec.Code`.
`Scalar.code_correct` proves that supplied total leaf behavior and total oracle
behavior realize the selected total observation in this partial model. It does
not make all oracle programs total. `strict_pair_not_total` proves that the
existing strict partial-code pairing of successor with a divergent program
still diverges when followed by first projection. Thus the source elimination
law is not an optimization rule for arbitrary strict partial or effectful code.

`Scalar.OrdinaryPrimitive` separately retains an actual ordinary program and
its equality with the requested primitive at **every input**. `Source.lower`
is an executable artifact constructor taking optional raw primitive code.
`lower_with_primitive` establishes its correctness only with that primitive's
law. The runner deliberately supplies a wrong zero implementation in one
control: it runs and returns zero, demonstrating that a raw artifact is not a
correctness certificate for the intended increment-by-two primitive.

When normalized syntax has no query, `lower_without_query` needs no ordinary
implementation of the mathematical oracle. `independent_of_oracle` justifies
using zero during code generation and proves equality with the same observation
under any total oracle. No existential code selector or noncomputable primitive
is executed during this lowering.

The ordinary effective comparison supplies the existing `plusTwo` program.
`Scalar.change_setting` and `discharge_comp` reuse
`OracleComputation.substitute_realizes` and `substitute_comp` for selected oracle
implementations. These equations preserve the full partial denotation, including
its domain. `toOrdinary_correct` justifies ordinary lowering. Repeated realization
retains the selected code rather than replacing it by a pointwise existence proof.
There is no fixed hierarchy of settings or privileged physical backend.

## What dependency inference decides

`needsQuery` computes query demand **after** product normalization.
`needsQuery_complete` proves equivalence with the independent inductive
`Scalar.QueryFree` predicate. This is complete query-occurrence inference for
the normalized scalar fragment. `queryFree_bind` proves closure under query-free
substitution; the checked `substitution_exposes_query` case inserts a query
through an input used by a previously query-free expression.

The analysis is sufficient, not semantically minimal. A constant interpretation
of the query gives a constant result although the syntax still reports a query.
The existing `Source.lower` result `none` means that this lowering route lacks
primitive code. It is not a noncomputability result. Other implementations or
supplied equivalence proofs could discharge the obligation. No inference about
arbitrary Lean function bodies, dependent indices, effects, general recursion,
termination, principal grades or weakest semantic requirements is claimed.

The halting negative is stronger than failed inference:
`second_no_ordinary` invokes the existing theorem that the ordinary halting
oracle is not partial recursive. It rules out every ordinary program realizing
the second observation for all inputs. `second_relative` realizes the same
source relative to the named halting oracle. That is a relative mathematical
executor, not a runnable implementation of the oracle on this machine.

## Checked examples and discriminating controls

| Observation | Positive evidence | Boundary |
|---|---|---|
| First projection of `(n+1, oracle n)` | Ordinary selected code returns 3 at input 2, even when `oracle` denotes `haltingAnswer`. | Direct Lean compilation of the transparent pair still rejects the noncomputable dependency. This is a compiler limitation, distinct from the positive ordinary realization theorem. |
| Named construction after input substitution | The same first observer returns 4 after an increment at input 2; denotation and code substitution commute. | Substituting a query into its used input changes the dependency result. |
| Second projection of the same construction | Relative halting-oracle code is total; supplied ordinary `plusTwo` code returns 4 at input 2. | Missing primitive code is diagnosed; no ordinary program implements the halting instance uniformly. |
| Captured function | `capturedFirst` executes the first projection while retaining the full function-bearing model logically. | Applying the captured `Unit → Nat` function demands the halting answer; no ordinary realization exists for all captured inputs. |
| Dependent pair `Σ k, Fin (k+1)` | `dependentPayload` executes its zero numeral while retaining the dependent model. | Observing the index demands the halting answer. The positive case does not erase an index needed by a runtime branch or decoder. |
| Existing FIFO rotation observer | `fifoFromContents` executes the native list client for arbitrary supplied contents and uses the existing `rotated_square` theorem to identify the selected result. The example returns `some 3`. | The contents-to-erased-state decoder equation is supplied separately; compatibility alone is not executable data. |
| Existing parser's selected decision | The realization retains and executes the exact left witness, with its original dependent decision type. | The existing `selected_no_factor` theorem rules out reconstructing selected decisions from the recognition quotient, even with noncomputable functions. |
| Bounded execution | `first_eventually_observed` follows from the existing evaluator completeness theorem; monotonicity and soundness remain available there. | Bound zero is unresolved although the selected program is total. An evaluator bound is not a modeled time or storage guarantee. |

The higher-order and dependent cases are explicit semantic realizations and
separating controls. Their terms are outside the automatic `Source` fragment.
They establish obligations that a future inference extension must preserve,
not automatic extraction for arbitrary closures or dependent programs.
`Realization` retains the full erased model logically, but its value alone does
not reconstruct that model at runtime. Parser equality compares the selected
Type-valued witness, not merely its Boolean success test.

## Reuse and mismatched hypotheses

The [ordinary/oracle study](../../Applications/OracleComputation/Core.lean)
already supplies relative closure, selected code substitution, ordinary-code
lowering and the halting separation. The
[synthetic study](tracked-multivalued-recursion.md) distinguishes a uniform
tracked family from pointwise realizability; this distinction is retained in
`pointwise_not_uniform` through the existing no-computable-answer-selector
control. No new evaluator, recursion theorem, assembly or sheaf is introduced.

[#781](executable-realization.md), [#782](stack-realization.md) and
[#783](executable-higher-order.md) supply the existing selected-model contract
and executable carriers. This work reuses `Realization`; it does not weaken
square recovery or arbitrary stack tails, replace higher-order compiler
primitives, or infer execution merely from inhabiting a realization type.

For construction and observation, the FIFO client consumes
[#267's contracts](observation-extension-contracts.md): its existing
`rotated_compatible` proof and `extend_iff` preserve precisely the old
identification while adding the observer. Its separate list executor consumes
the existing representation equation. The parser's incompatible stronger
observer retains the existing information-loss theorem.

[#268](compositional-constructor-observer-laws.md) uses `FinitaryTerm` substitution
and folds too, which this source reuses directly. Its `Rule.Compatible` requires
an output/transition coalgebra and successor templates; this total arithmetic
fragment supplies no such transition system. A generic specialization of
`run_fold` would therefore require additional data, not follow from arithmetic
projection normalization. [#269](pairing-observation-transport.md) remains a
paper assessment of backward query transport. The FIFO factor square is an
existing checked client; this change does not claim to have implemented that
assessment's universal adapter or its dependent-query transport proposal.

The source's total natural-number mathematics, the partial-code semantics,
and Lean's verification metatheory are distinct. Accepted axioms remain those
of the repository audit. There is no foreign-foundation interpretation or
new source deduction rule. Running on a host also assumes the Lean runtime and
host execute their specified operations. No physical-device refinement,
progress under environmental failures, storage bound or cost improvement is
established by these equations.

## Frontend recommendation and remaining owners

[#793](https://github.com/VladimirMarko/conaled/issues/793) should connect ordinary
projection and named composition syntax to this bounded normalization contract,
then discharge primitive code once at the setting boundary. The routine caller
should not construct `Source`, write `retainObservation`, duplicate executable
bodies or prove a fresh extraction theorem. This implementation is the checked
semantic boundary for that prototype, not its ordinary author interface.

Test the same source under the weaker and stronger observer. Diagnostics must
separate a missing realization, an unsupported source form, unresolved bounded
execution, and a proved obstruction. A frontend may extend the fragment using
checked equivalences, but must preserve type- and runtime-dependent information
and the source's totality/effect assumptions. Retain matched Felix/Agda trials
under #793; these results establish no replacement-language preference.

Existing residual ownership is unchanged: #522 owns relative universal
evaluation and recursion; #523 owns data-bearing oracle sheaves and gluing;
#772 owns the finite-evidence runner; #776 owns general grade-constraint trials;
#481 owns admitted backend evidence; #796/#797 own recursive carriers and explicit
closure code. #794/#795 own broader adoption and cost trials. This bounded
query flag does not complete any of those programmes or authorize migration.

## Reproduction and evidence limits

```sh
direnv exec . lake build Examples.SelectedObservation
direnv exec . experiments/selected-observation/check.sh
```

The harness retains source hashes, the pinned Lean version, focused build log,
four exact compiler-rejection controls, actual `lean --run` output, generated C
and its inspection. It checks 11 runtime outcomes, including a missing query,
an unresolved bound, a changed dependency and a wrong primitive. The generated
C contains the selected closure/index/FIFO/parser values without calls to
`haltingAnswer`, `Classical.choose` or `Erased.out`. The C is inspected, not linked
and executed; there is no separate native-binary comparison or timing claim.

The integrated modules are imported by `SquareApplications` and require the
normal exact-candidate build and exhaustive axiom audit. The runtime harness
supplements that audit. Source correspondence, environment assumptions and
compiler correctness are not proved merely by matching the tested outputs.
