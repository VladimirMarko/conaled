# Semantic program observations and effective finite evidence

[ProgramEvidence](../../SquareKit/ProgramEvidence.lean) proves the effective
Rice–Shapiro characterization for the repository's represented partial
recursive functions. [ProgramObservation](../../SquareKit/ProgramObservation.lean)
proves Boolean observation constancy with the switching transformer and fixed
computation retained. The [checked clients](../../Examples/ProgramObservation.lean)
exercise positive analysis, rejection, empty information and sequential composition.
This completes the mathematical scope of [#757](https://github.com/VladimirMarko/conaled/issues/757).

## The observation contract

`Computation` is the existing subtype of partial functions `Nat →. Nat` with a
partial-recursiveness witness. Its elements are semantic functions, and every
code computing that function realizes the same element of `computationAssembly`.
The observation class is the existing `Assembly.Admissible computationAssembly P`:
one partial recursive recognizer must terminate exactly when `P` holds, on every
code realizing each computation. It includes nowhere-defined and finite-domain
computations. No monotonicity, continuity or finite-evidence hypothesis is added.

The main declaration, in `Realizability.TrackedRecursion`, is:

```lean
admissible_iff_effective_finite_evidence (P : Computation → Prop) :
  Admissible computationAssembly P ↔ ∃ a : Code, ∀ p : Computation,
    P p ↔ ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) p
```

`GraphBelow p q` means every input/output fact of `p` is a fact of `q`.
The natural token `n` decodes into a code and a bound. Its `evidence n` is that
code's bounded `evaln` result, interpreted as a partial function. Every token
therefore describes consistent positive information. `finiteApprox_bound`
bounds its domain; `exists_finiteApprox` recovers any represented function with
a bounded domain. In particular the basis contains the empty partial function.
The theorem's single enumerator code `a` works uniformly for all tokens and
all semantic inputs `p`.

## Proof and effective constructions

`admissible_mono` derives graph monotonicity using a self-referential computation
that switches from one program to its extension when its own recognition
succeeds. `admissible_finite_witness` uses a different self-reference: it emits
bounded approximations of the accepted program until its own recognition
succeeds. If recognition never succeeded it would compute the original accepted
function. Once recognition succeeds, every emitted input is below that stage,
so its domain is finite. These arguments use ordinary `Code.fixed_point₂` and
prove the properties needed by the characterization.

For the forward effective construction, `FiniteApproxCompiler` retains a code
template and its evaluation law. `finiteApproxCompiler_nonempty` proves such a
template exists using Mathlib's code-completeness theorem. Given a template,
`FiniteApproxCompiler.compile` is an executable parameterization operation,
proved computable in both the original code and its bound. `enumerateEvidence`
applies the supplied semantic recognizer to this compiled finite information;
`enumerateEvidence_partrec` and `enumerateEvidence_dom` establish its effective
enumeration and exact accepted set. Choosing a template from its existence
proof is not presented as executable Lean code synthesis.

For the reverse construction, `evidenceStage` is an explicit total bounded test.
It checks a token's acceptance and every positive fact in its finite graph.
`Matches`, `matches_sound` and `matches_complete` connect that test to graph
inclusion. `recognizeEvidence` dovetails over tokens and both search bounds using
`Nat.rfindOpt`; `recognizeEvidence_partrec` and `recognizeEvidence_dom` prove its
semidecision contract. Rejection can diverge. Neither construction decides
negative information about an unfinished computation.

## Analyses and composition

`returnsRecognizer` semidecides whether a specified input produces a specified
output. `returns_admissible` connects it to the semantic observation class.
The client `zero_return_from_evidence` then reconstructs the same observation
through the full characterization and the general `recognizeEvidence` search.
`zero_return_controls` checks acceptance of constant zero and rejection of
constant one. Other clients retain the nowhere-defined computation, show that
accepting empty evidence accepts everything, and exclude admissibility of
absence of termination and of totality.

`compose p q` runs `p` and feeds its result to `q`. `postcompose` is tracked by
the actual `Code.comp` constructor. `postcompose_effective_evidence` uses
admissible pullback and the characterization to give effective evidence for a
downstream observation in terms of its upstream program.
`composition_finite_evidence` also establishes a direct equivalence: a composite
output occurs exactly when finite information from both programs supplies the
intermediate value and final output. The checked constant-two/successor pipeline
returns three and consumes both composition results.

`boolean_switch_fixed` and `boolean_observation_constant` give the total Boolean
boundary through the existing `realized_recursion` construction.
`booleanObserver` connects a computable analysis of represented codes to an
assembly morphism. `no_zero_return_analyzer` excludes a total semantic decision
for the same positive observation used above.

The controls have a different input assembly: `boundedEvaluationObserver` and
`syntaxObserver` consume encoded codes. Both have actual trackers. Their
separating theorems exhibit programs with equal unbounded denotations but
different control results. `boundedEvaluation` uses Mathlib's bound on values
encountered during evaluation, with recursive fuel; it is not a machine-step
cost model.

## Prerequisites and comparison

The initial [capability assessment](paradox-capability-reassessment.md#1-effective-self-reference-and-admissible-program-observations)
identified the observation bridge and finite-evidence characterization as
separate objectives. The implementation checked these prerequisites directly:

| Existing source | Reused declarations and role |
|---|---|
| `TrackedRecursion` | `Computation`, `represented_surjective`, `realized_recursion`: semantic domain, code coverage and the Boolean switching fixed computation. |
| `TrackedRecursionAssembly` and `AssemblyPartialMap` | `computationAssembly`, `Admissible`, `Admissible.pullback`: saturated observations and composition. |
| Mathlib `Computability/PartrecCode` | `evaln_bound`, `evaln_sound`, `evaln_complete`, `evaln_mono`, `primrec_evaln`, `fixed_point₂`, `exists_code`, `curry`: finite approximations, effective tests and self-reference. |
| Mathlib `Computability/Partrec` and `Primrec/List` | `Nat.rfindOpt`, its correctness/domain lemmas, partial recursive search and finite universal tests. |

The comparison uses Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned by this checkout.
Its `ComputablePred.rice` and `rice₂` in `Computability/Halting` already prove
the classical total-decision obstruction. The Boolean result here connects
that boundary to tracked assembly morphisms and retains the requested switching
witness. The finite-witness and effective-enumeration equivalence are new local
declarations; they do not follow just by wrapping Mathlib's Rice theorem.

The mathematical contract agrees with Thomas Streicher's
[*Computability Theory*, §8, Theorems 8.1–8.2](https://www2.mathematik.tu-darmstadt.de/~streicher/LOGIK2/turi.pdf):
semidecidable extensional classes are upward closures of recursively enumerable
families of finite partial functions. Our basis uses bounded program evaluation
and the checked forward proof uses self-reference. The statement is about
partial recursive functions; it does not claim the same result for an arbitrary
representation or for only total computable functions.

Ordinary recursion suffices for these results. Relative universal evaluation,
parameterization and positive oracle recursion remain owned by
[#522](https://github.com/VladimirMarko/conaled/issues/522); compiler recursion
remains with [#109](https://github.com/VladimirMarko/conaled/issues/109).
