# Reassessing the library's paradox-to-theorem capabilities

Assessment date: 2026-11-30. Inspected repository revision:
`550d49a9ea064b0098059e7d3db752e9763d5135`; Mathlib revision:
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Question and selection method

Which existing mathematics can best expand the programme in
[Paradoxes as sources of theorems](paradoxes-and-theorems.md)? The objective
includes nonexistence results, constructive adaptations of apparently
contradictory arguments, and abstractions retaining the argument and its
witnesses. A shorter proof or a new transport wrapper alone does not establish
an expanded mathematical capability.

This reassessment follows two conversational answers that selected directions
around the user's latest example, first #743 and then sheafification. Those
answers did not establish a comparative basis for their priorities.

An independent agent received no conversation history, issue shortlist or
suggested mathematical areas. Its brief was to inventory the library before
ranking opportunities against the original programme, inspect implementations
and clients, and report alternatives, missing prerequisites and uncertainty.
It could read the repository's existing recommendations; this was an independent
search, not an experiment eliminating every source of selection bias. The
originating agent separately inspected source and checked proposed gains against
delivered results. This report records their synthesis.

Selection considers four questions separately:

1. Does the direction add a family of conclusions, settings or constructions?
2. Does it provide a reusable argument, rather than an isolated counterexample?
3. Which prerequisites are already proved, and which would be new mathematics?
4. What positive and separating applications would test the proposed gain?

The inventory covered the repository's major source families and sampled their
implementations. It did not review every proof. A reproducible source inventory
at the revision above contains 2,043 Lean files under `SquareKit`, 1,245 under
`Applications`, and 1,213 under `Examples`. These counts describe the search
space, not the number of inspected or independently audited modules. Historical
reports are discovery aids; current declarations determine delivered scope.
No Lean build or exhaustive proof audit was rerun for this documentation task.
External searching in the independent pass reached primary-source abstracts and
excerpts, not full-paper review. This is a library capability assessment, not a
literature survey or a claim of research novelty. Proposed absence claims are
limited by the sampled code and terminology searched.

## Existing results that change the baseline

The original diagonal fixture is no longer the full starting point.

- [TrackedRecursion](../../SquareKit/TrackedRecursion.lean) proves
  `uniform_coverage`, `selected_diagonal` and `realized_recursion` for represented
  partial computations. Joint partial recursiveness supplies the coverage
  needed by the diagonal argument. The
  [assembly interpretation](../../SquareKit/TrackedRecursionAssembly.lean)
  connects uniform families to tracked maps. The
  [separator](../../SquareKit/TrackedRecursionSeparation.lean) has an inhabited
  relation with no fixed point and hence no computable realizing transformer.
  This is already a positive and negative use of one argument.
- [Oracle separation](../../Applications/OracleComputation/Separation.lean)
  already proves `jump_not_recursiveIn` and
  `haltingOracle_cannot_solve_own_jump`. Ordinary Rice's theorem is already
  available as `ComputablePred.rice` and `rice₂` in pinned
  [Mathlib Halting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Computability/Halting.lean).
  Reproving either basic result would not itself expand this library's capabilities.
- [SelfReference.Native](../../SquareKit/SelfReference/Native.lean) constructs
  Curry and conditional Löb derivations, while
  [FiniteModel](../../SquareKit/SelfReference/FiniteModel.lean) proves a concrete
  consistency result and rejects reflection and open necessitation. The
  [transport adapter](../../SquareKit/SelfReference/Transport.lean) retains
  derivations through certified substitution. Arithmetic coding and a proved
  syntactic diagonal lemma remain absent from this bounded construction.
- [DiagonalCoverage](../../SquareKit/DiagonalCoverage.lean) already weakens
  surjective-code transport through selected-row extension or image restriction.
  [Its clients](../../Examples/DiagonalCoverage.lean) separate fixed values,
  all-input representation and coverage. Another report recommending these
  existing alternatives would not be new work.
- [GuardedStreams](../../SquareKit/GuardedStreams.lean) constructs unique
  guarded solutions. [SelectedFixedPoint](../../SquareKit/SelectedFixedPoint.lean)
  selects least continuous solutions, and the
  [internal certificate solver](internal-selected-certificate-solver.md)
  records a constructed tracked selection with parameter-change laws.
  These conclusions have different assumptions and should not be identified.
  The older [cut iteration report](internal-cut-iteration.md) still calls P5
  open; the later solver and
  [prerequisite inventory](internal-sdt-prerequisites.md) supersede that status.

## Breadth of the comparison

The following records the families considered, not a claim that every file in
each family was reviewed. Links identify representative evidence; the leading
directions below have more detailed source checks.

| Family | Available mathematics and assessment |
| --- | --- |
| Self-reference and logic | Selected diagonalization and retained Curry–Löb proofs, discussed above. Arithmetic realization would add capability; another Boolean fixture would not. |
| Realizability and oracle computation | Uniform multivalued recursion, tracked function objects, partial-map classification and relative halting separation. A leading direct continuation. |
| Guarded, least and selected recursion | [Guarded solutions](../../SquareKit/GuardedStreams.lean), [least solutions](../../SquareKit/SelectedFixedPoint.lean), and [admissible feedback](../../SquareKit/SelectedFeedback.lean). These supply distinct existence, uniqueness and selection contracts. |
| Presheaves, sheaves and descent | [Local existential images](../../SquareKit/SheafImage.lean), [torsors](../../SquareKit/SheafTorsor.lean), and [decoder recovery](../../SquareKit/Internal/DecoderSheafification.lean). Relevant to compatibility and recovery obstructions; not automatically a contextuality theory. |
| Probability and execution | [Joint-law controls](../../Examples/ProbabilityCorrelation.lean), [coin paths](../../Applications/Probability/CoinPaths.lean), [hitting times](../../Applications/Probability/HittingTimes.lean), and [heavy tails](../../Applications/Probability/HeavyTail.lean). A distinct limit-sensitive argument mechanism. |
| Higher-order probability | [Quasi-Borel function spaces](../../Applications/Probability/QuasiBorel.lean) and [random-function laws](../../Applications/Probability/RandomFunction.lean). Useful settings for admissible observations, but the general probability-object/monad construction is not supplied by this fragment. |
| Quantum and reversible computation | [Finite density semantics](../../Applications/QuantumSemantics/Core.lean), [linear program denotations](../../Applications/QuantumSemantics/Program.lean), and [measurement separators](../../Applications/QuantumSemantics/Qubit.lean). Tensor/channel and measurement-cover bridges remain additional obligations. |
| Synthetic geometry and AD | [Algebraic KL](../../SquareKit/AlgebraicKL.lean), [smooth KL](../../SquareKit/SmoothKL.lean), and [synthetic/analytic clients](../../Examples/SyntheticProduct.lean). Already connects useful internal arguments to external mathematics. |
| Higher identity and universes | [Native cubical univalence](../../SquareKit/Internal/Cubical/NativeUnivalence.lean) and [classifier controls](../../Examples/CartesianClassifier.lean). Important witness-erasure tests; internal paths are not host Lean equality. |
| Interpretation and universal algebra | [Theory maps](../../SquareKit/DependentTheoryMaps.lean), [first-order naturality](../../SquareKit/FirstOrderNaturality.lean), and [Lawvere theories](../../SquareKit/Lawvere.lean). Support reusable arguments once their actual hypotheses and local certificates exist. |
| Constraints and observations | [Open networks](../../SquareKit/OpenConstraint.lean) retain internal assignments; [observation extension](../../SquareKit/ObservationExtension.lean) characterizes descent of observers and proves `no_factor`. Useful across several proposed theorem families. |
| Algorithms, resources and numerical transforms | [FFT entropy](../../Applications/Parallel/FFTEntropy.lean), [resource composition](../../Examples/Resources.lean), and [sorting](../../Examples/TextbookSorting.lean). Existing local-to-global lower-bound methods and finite algorithms; implementation volume alone gives no paradox priority. |
| Languages and convolution | [Decomposition witnesses](../../Applications/Convolution/Decomposition.lean) and [witness convolution clients](../../Examples/WitnessConvolution.lean). Useful evidence for preserving multiplicity; a different mechanism from logical inconsistency. |
| Reactive and external execution | [Guarded execution](../../SquareKit/GuardedStreamExecution.lean), [FRP drivers](frp-driver.md), [durability](../durability-direction.md), and [Wasm](wasm-artifacts.md). Potential consumers of recursion and probabilistic results rather than an independently selected paradox mechanism. |

## Ranked opportunities and concrete tests

The independent survey ranked admissible computability first as the strongest
direct continuation, local-to-global incompatibility first for expansion into a
different argument mechanism, then stochastic limits and synthetic geometry.
The synthesis retains that distinction. It does not claim that a bounded survey
establishes a unique optimum over all possible mathematics.

### 1. Effective self-reference and admissible program observations

**Decision: continue; strongest near-term continuation of the original
programme.** The existing recursion theorem already derives a fixed computation
from a computable code transformer. Its classical fixed-point-free separator
identifies the admission condition that fails. The next useful step should apply
that argument to observations or construct stronger witnesses.

The independent survey proposes: every assembly morphism from
`computationAssembly` to `encoded Bool` is constant. Given an observation distinguishing two
computations, construct a total computable transformer that returns a code for
the opposite observation. Applying `realized_recursion` contradicts the
observation's tracked, extensional behavior. Retain that switching construction
and its fixed computation. The ingredients are
[uniform recursion](../../SquareKit/TrackedRecursion.lean),
[the computation assembly](../../SquareKit/TrackedRecursionAssembly.lean), and
[actual prefix-code clients](../../SquareKit/TrackedRecursionClients.lean).

This is a semantic Rice theorem, not a new classical undecidability result.
Its first application should connect a proposed total semantic analyzer to the
existing compiled or represented programs. The controls must distinguish it
from a bounded evaluator and from intensional code inspection: neither is
excluded merely because a total extensional analyzer is impossible.

**Threshold for fundamental expansion:** this bridge alone is not enough.
Choose one substantial successor:

- Characterize a class of semidecidable extensional observations by finite
  evidence, with positive analysis constructions as well as rejection results.
  A Rice–Shapiro-style characterization is a research target, not a theorem
  established by this assessment.
- Construct parameterized self-reference for the arbitrary-oracle language,
  retaining relative code construction and its evaluation law. The
  [coding contract](../../Applications/OracleComputation/Coding.lean) and
  [tracked-recursion assessment](tracked-multivalued-recursion.md) distinguish
  syntax adequacy from the still-needed relative universal evaluator,
  parameterization and recursion proof. The existing relative jump is a
  separating application, not the missing positive recursion construction.

The originating agent gives the second successor particular weight: a reusable
positive relative construction would expand the current capability more clearly
than repackaging Rice. Readiness is high for the observation bridge and lower
for either successor. No executable fixed-code selector follows just from the
existing existential `realized_code_exists`.

### 2. Local compatibility without a global explanation

**Decision: investigate; strongest expansion beyond diagonalization.** The
proposed capability is a reusable obstruction certificate for extending local
constraints or distributions to one global explanation. It uses finite algebra,
retained assignments and probability. Presheaf language can express the
restriction structure; general sheafification is not a prerequisite.

First prove a finite parity-certificate theorem: a linear combination of
constraints with zero variable coefficients and nonzero constant term rules out
a simultaneous solution. Retain the selected equations and coefficients. Then
connect this certificate to actual restriction maps and probabilistic support.
[OpenConstraint.Network](../../SquareKit/OpenConstraint.lean) supplies retained
internal assignments and compositional behavior, while
[finite stochastic tables](../../Applications/Probability/FiniteKernel.lean)
and [their exact interpretation](../../Applications/Probability/FiniteKernelEquality.lean)
supply concrete laws. The
[correlation clients](../../Examples/ProbabilityCorrelation.lean) already show
why agreement on marginals is weaker than agreement on the joint law.

A proposed test uses three Boolean variables, with arithmetic in `ZMod 2`:

```text
x + y = 0,    y + z = 0,    x + z = 1.
```

Each pair constraint has solutions. Uniform distributions on those solutions
give the same uniform marginal for every shared variable. Adding all three
equations gives `0 = 1`, so no assignment satisfies all three. A proposed global
distribution with those pair marginals would assign probability one to each
constraint and hence to their empty intersection. This is a paper-level test
specified here, not a newly checked Lean example or a claimed quantum realization.

**Threshold for fundamental expansion:** prove the general link from global
distributions to support constraints and use the same certificate machinery in
both an empirical-model presentation and an independent constraint-network
presentation. A single three-variable contradiction would not meet that bar.
The comparison should include a compatible positive family with an actual
global distribution and a presentation-change law preserving the certificate.

Missing work includes measurement/constraint covers, marginalization, support
laws and the two adapters. If a quantum application is selected, its state and
measurements must be constructed and linked separately. Ordinary event
assignments gluing does not imply that every compatible family of probability
distributions glues. Nor does the
[existing torsor obstruction](../../Examples/SmoothTorsors.lean) automatically
prove contextuality. This is why the proposal is broader than the earlier
sheafification-centered answer, despite a possible presheaf presentation.

### 3. Probabilistic limits with operational witnesses

**Decision: investigate; substantive independent direction.**
[HeavyTail.all_samples_terminate](../../Applications/Probability/HeavyTail.lean)
and `lintegral_cost_eq_top` already separate termination of every sample from
finite expected work. [CoinPaths](../../Applications/Probability/CoinPaths.lean)
also retains a divergent exceptional tape alongside almost-sure progress.
Relabeling these existing results as a paradox would not expand capability.

The proposed first new application is a finite-horizon doubling strategy on the
existing fair tape. After at most `n` trials, its payoff is `1` if a success has
occurred and `-(2^n - 1)` if all trials fail. The proposed exact calculation gives
expectation zero at every finite horizon and eventual payoff one almost surely.
Its purpose is to expose the failed passage of expectation through the limit,
not to claim a profitable strategy under bounded resources. These statements
are proposed proof targets, not results added by this report.

**Threshold for fundamental expansion:** connect operational hitting times and
payoff processes to stopped-process theorems, derive a sufficient integrability
contract for a valid limit argument, and prove the doubling example fails that
contract. Retain stakes, stopping witnesses and exceptional executions. A
bounded-bankroll control should satisfy the repaired theorem's assumptions.

[HittingTimes](../../Applications/Probability/HittingTimes.lean) supplies the
operational deadline comparison. Pinned Mathlib's
[OptionalStopping](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Martingale/OptionalStopping.lean)
is available for reuse. New work is the filtration/adaptedness/stopping bridge
and exact integrability checks, not another abstract optional-stopping theorem.

### 4. Internal logic and admissible infinitesimal observations

**Decision: retain as a focused interpretation-law successor.**
[AlgebraicKL](../../SquareKit/AlgebraicKL.lean) already constructs coefficient
extraction and reconstruction, and
[SyntheticProduct](../../Examples/SyntheticProduct.lean) connects retained
synthetic reasoning to useful differentiation. The
[smooth KL clients](../../Examples/SmoothKL.lean) already separate internally
distinct slopes that real-stage infinitesimal observations cannot distinguish.

The proposed first theorem rejects a natural Boolean test deciding whether an
infinitesimal is zero at every stage: a nonzero universal epsilon restricts to
zero, while a constant Boolean-valued natural observation must preserve its
answer along that restriction. Specify the Boolean object and exact decision
equations before asserting the obstruction. Existing
[constant-label rigidity](../../SquareKit/SmoothConstantRigidity.lean) must be
reused rather than rediscovered.

**Threshold for fundamental expansion:** connect the obstruction to a specified
source logical rule and a new positive synthetic theorem with an analytic
application. The current scalar syntax is not a full internal logic with
arbitrary case distinction and quantification. Classical Lean reasoning about
the model must remain distinct from adding classical rules inside the model.
The immediate semantic rejection looks tractable, but would mostly clarify an
existing boundary unless this source-rule and application step succeeds.

## Alternatives and conditions that would change the ranking

| Alternative | Why it is not the default next project; what would justify promotion |
| --- | --- |
| Arithmetic Gödel, Tarski and Löb | Directly addresses a major original ambition and has high foundational value. Current selected diagonals do not discharge arithmetic syntax, effective proof coding, representability or derivability conditions. Promote if the desired outcome is actual arithmetic incompleteness and a substantial new foundation project is acceptable. |
| General categorical diagonal theorem | Useful unification across admitted morphism classes. The existing native argument needs less than a full CCC. Require a substantive second setting with its representation hypothesis proved; a categorical restatement of the Boolean example alone is insufficient. |
| Guarded versus unguarded self-reference | A delayed-negation solution versus instantaneous Boolean contradiction is a useful control, but mostly exercises existing guarded solutions. Promote a modular simultaneous-recursion/decomposition theorem with operational recovery, not another small equation example. |
| Berry, Chaitin and description length | Potentially a new theorem family. Finite code serialization does not establish a universal description-length model or its invariance and arithmetic proof obligations. More new prerequisites than the leading continuations. |
| No-cloning/no-broadcasting | A strong alternative information obstruction. Existing density-program linearity and measurement separators are not yet a tensor/ancilla/channel contract. Promote if that broader quantum capability is independently desired. |
| Symmetry and uniform choice | [UniformOperations.no_equivariant_choice](../../SquareKit/UniformOperations.lean) already gives the Boolean obstruction, and `syntaxEquiv` reconstructs uniform operations. Seek a new class of natural operations or a meaningful application before adding another choice rejection. |
| Univalence and identity erasure | Existing [native Boolean separation](../../Examples/CartesianClassifier.lean) and noncommuting transports already test retained identity witnesses. A general obstruction to a precisely specified erasing interpretation could add value; repeating the separation would not. |
| Freyd and universe-size results | Relevant original ambitions, but require exact universe and product hypotheses. The available cubical small-family constructions are not themselves an unrestricted universe. Promote with a concrete classification or compiler-universe consumer. |
| Surreal cofinality | Needs an appropriate universe-relative development; informal proper-class reasoning is not a new library theorem. Lower immediate reuse than the leading directions. |
| Invariant/resource lower bounds | [FFTEntropy](../../Applications/Parallel/FFTEntropy.lean) already turns local gate bounds into a global lower bound. Require a second genuinely different invariant-budget application before extracting a shared argument interface. |
| Sheafification and stackification by themselves | Delivered completion and recovery theorems are useful prerequisites or comparison cases. More completion infrastructure without a new obstruction, constructive application or interpretation law does not establish progress on this programme. |

## Recommended scope and acceptance

Keep self-reference as a core strand, and broaden the research question to:

> Which retained constructions expose incompatible requirements, and which
> restricted, enriched or differently interpreted requirements yield useful
> positive or negative theorems?

This permits diagonalization, incompatible local observations, limit arguments
and symmetry obstructions without pretending they are one proved universal
construction. A forgetful map is one possible comparison; a repair may instead
add information, restrict operations or change the interpretation.

For direct progress, select the tracked-observation bridge only together with a
substantive analysis application and an explicit decision about its stronger
successor. For a larger expansion, design the finite local-to-global certificate
programme against its two presentations. The independent survey and originating
agent agree on these two leading investments; the originating agent places more
weight on constructive relative self-reference than on the small semantic Rice
bridge alone. The probabilistic stopping bridge is a credible independent
alternative, not a dependency of either.

Any selected project should demonstrate:

- a theorem family derived from primitive requirements;
- a useful positive application and a separating case;
- the actual retained construction, witness or obstruction certificate;
- reuse in a second setting or a nontrivial operational/analytic application;
- the comparison with a direct proof and any existing dependency theorem.

The existing [theory-map](../../SquareKit/DependentTheoryMaps.lean),
[proof-map](../../SquareKit/Institutions/Capabilities.lean) and observation
interfaces remain candidate mechanisms. They should discharge repeated work;
they cannot replace missing representation or interpretation proofs. No new
universal syntax, global migration, automatic theorem-discovery claim or
full effective-topos construction is selected here.

The programme's existing coordination points are #290 and #235, with domain
owners to be selected for any approved implementation. This report neither
assigns those projects nor updates their live tracker status. #743 is relevant
background, not a prerequisite or selection boundary. Revisit the ranking when
a leading bridge has a second substantive client, when an arithmetic foundation
is commissioned, or when inspection finds a proposed missing capability already
implemented elsewhere.
