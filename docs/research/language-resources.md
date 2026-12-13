# What can we already use to build a language?

**Start with a program for which this repository already checks the connection
between proof and execution.** Give a new author a way to write, inspect,
change and run it. Then find out which parts of the language the author can
define. The most useful starting point I found is the [dependent pair
client](../../Examples/DependentPairSharedClient.lean) from
[#356](https://github.com/VladimirMarko/conaled/issues/356).

This is a planning recommendation. It selects a first example. It leaves
open the kernel, the surface, how many languages to build and whether any
one of them should have a primitive notion of model. The [language direction](../language-direction.md)
requires authors to be able to factor out the setting. Treat the description
of a language, its interpretations and their relationship as candidate
user definitions. Make a host-provided facility visible in the account of
what the prototype achieves.

## What the first example buys us

Take a family `B(k) = Fin (k + 2)`. Pair the successor of an input with
a selected element of the corresponding fiber. Ask for the second component
and retain its index. Substitute successor for the input, then double for
the new variable. At 2 the inner input becomes 5. The result is **6 in
Fin 8**, with index 6. A compiler that always returns zero in the right
fiber passes a type-only test. It fails `execution_rejects_wrong_selection`.
See the [independent specification and five rule families](dependent-shared-meaning-client.md).

The client already connects three things that are easy to demonstrate separately.

1. [Typing](../../Examples/DependentPairSharedTyping.lean) retains the
   native derivation. Translation changes a projection into dependent
   elimination with a motive.
2. [Quotation](../../Examples/DependentPairSharedQuotation.lean) checks that
   the executable code represents the very term in the translated judgment.
3. [Execution](../../Examples/DependentPairSharedCode.lean) computes the selected
   value. The client's `compiled_image` puts these claims together for every
   source proof in the fragment. Its `selected_joint` uses the same meaning
   for proof and realization. The [incompatible meanings example](progressive-institution-capabilities.md)
   explains why two separately correct comparisons can still disagree.

The context has one natural variable. The target comparison covers the
compiled image with source evidence. The [substitution code](../../Examples/DependentPairSharedSubstitution.lean)
and [proof grammar](../../Examples/DependentPairSharedFragment.lean) do not
give an author arbitrary binders, arbitrary target proofs or an extensible
language definition. The [independent extension trial](incremental-dependent-author-trial.md)
found both direct and compositional routes usable without library changes.
The latter still required boundary lemmas. Keep both baselines.

**Proposed first delivery.** Let an author supply named source text and the
two substitutions. Show the resolved binders, inferred family, generated
derivation, translated term and computed answer. Reject a free name at its
source position. Change one substitution and show the changed result.
Replay the generated evidence without the search procedure. Compare the
elaborated tree with the independent expected tree on fixtures, including
shadowing. A proof about the tree alone cannot detect a parser that read
the wrong program. Document what still trusts the host and what the author
had to write. Keep the existing Lean client runnable unchanged.

## Resources for making the example extensible

These are alternative starting points. The adjacent rows often use different
grammars or notions of equality. A common name does not supply a translation.

| Question | Evidence to reuse | What remains to demonstrate |
|---|---|---|
| Can binding be ordinary library data? | [Scoped expressions](../../SquareKit/DependentTheoryMaps.lean) specify binding arities, renaming, lifting and substitution. [Typed substitution](../../SquareKit/DependentTypedSubstitution.lean) adds weakening, lift and a derivation operation under local laws. [Templates](../../SquareKit/DependentTheoryTemplates.lean) express symbol translations. | Show the author can define an extension and obtain the required laws. A raw substitution function alone gives no typing theorem. |
| Which representation should authors see? | [Named telescopes](nominal-dependent-telescope.md) reject capture and resetting a chosen value. [Varying bodies](nominal-varying-bodies.md) exercise generated syntax under two binders. [Guarded sums](../../Examples/GuardedSigmaReindexing.lean) already compare successive and composite changes. | Compare the same observable result across named, scoped and combinator presentations. Vary telescope length and let body typing depend on the binder. |
| What can stay implicit in the implementation? | The [typed reference calculus](../../SquareKit/Internal/DependentJudgments/ReferenceCalculus.lean) has explicit judgments, finite tails and identity elimination. Its [forward translation](reference-dependent-calculus.md) needed additional equations. | Separate a convenient representation from specified computation. Forward soundness does not give reflection or conservativity. |
| Can a user define settings inside a program? | [NestedSetting](../../Examples/NestedSetting.lean) retains dependent choices under reindexing. The [two-stage language](../../experiments/interpretations/Settings.lean) computes guards and selections. Lean still constructs the dependent pairs and slices. | Add a third stage depending independently on both earlier choices, then another without editing the representation. Compare with the [original host boundary](author-defined-interpretations.md). |
| How little algebra can express a theory? | [Lawvere theories](../lawvere-theories.md) and the [finitary monad correspondence](lawvere-finitary-monads.md) give a single-sorted variables-and-substitution baseline. [Comprehension](../../SquareKit/Internal/DependentJudgments/Comprehension.lean) addresses dependent context extension. | Exhibit exactly where the single-sorted account stops serving the client. Keep a chosen comparison of generators when it matters. |
| How much preservation follows from local data? | [Felix's commuting square](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Type.agda), [local theory certificates](dependent-theory-maps.md) and [generated interpretation](signature-generated-preservation.md) offer different answers. The last derives preservation for a fixed signature from a model map and additional laws. | Count new laws, adapters and replay costs per operation. Try a relation that has no inverse. Compare with simply applying a theorem. |
| What makes an extension safe? | [FIFO rotation](language-extension-experiment.md) adds an operation under a simulation. [Cursor selection](../../Examples/SemanticTypeExtension.lean) preserves a dependent position in two layouts through a host-level type extension. [Set-model expansion](all-model-representation-extensions.md) reflects old semantic consequences. [Joint conversion](joint-conversion-extensions.md) tests interactions between equation packages. | Keep old-program behavior, extension of models, and computability of conversion separate. Adding a primitive to fixed syntax is a weaker test than adding a type former. |
| Can equality discard a witness? | The [higher identity application](higher-shared-meaning-client.md) retains a chosen action distinguishable from reflexivity. [Semantic clients](semantic-client-boundaries.md) must ignore a redundant bit while retaining a selected parse. | Require the author to say which observation is preserved. Keep the higher example as a semantic test even where there is no executable extractor. |

## From an author's expression to a checked artifact

The repository offers several ways to connect a declaration to an implementation. They answer different questions and have yet to form a single pipeline.

**Can two elaborators disagree on syntax?** The [packet elaborator](../../Applications/Elaboration/Elaborator.lean) takes already scoped, typed bodies or an overloaded outer literal. An expected sort resolves the literal. Finalization checks a supplied assignment against pending obligations. The [examples](../../Applications/Elaboration/Examples.lean) exhibit distinct generated terms that preserve the same five sevens, and disprove faithfulness of a well-typed substitution of five eights. This gives a test for a future parser or solver. Checking only the output type would miss the error.

**When does syntax itself matter?** The [dependent pair quotation](../../Examples/DependentPairSharedQuotation.lean) proves that translating the source quotation of every code tree in its fragment yields its target quotation, down to the motive of dependent second projection. [Local rule certificates](../../SquareKit/DependentMetavariableCertificates.lean) offer a way to implement derived rules. Under typed substitution laws and stability of open hypotheses, grafting eliminates certificate-level metavariable applications and recovers ordinary derivations. Search can happen outside this reconstruction step.

**Can conversion be a library service?** [Dependent function conversion](../../SquareKit/Internal/DependentFunctionConversion.lean) characterizes generated equality by normal forms for its grammar. In a [six-session trial](../../experiments/dependent-conversion-authoring/results-2026-11-12/README.md), both routes passed. Direct authors each wrote six or seven general helpers. Service users wrote none, though all three encountered finite-list simplification failures. The trial isolates repeated work and a remaining usability cost without establishing a general productivity advantage.

**Who chooses the stages?** [Arithmetic staging](../../SquareKit/ArithmeticStaging.lean) explicitly separates static and runtime contexts. Specializing quotes one computed integer into typed residual syntax. [Stack execution](../../Applications/Stack/Staging.lean) preserves every tail. Alternatively, authors can request a result directly. Lean's ordinary [failed declaration](../../experiments/observation-frontend/Negative.lean) projects the first field of a pair containing a noncomputable choice. The [observation command](../../SquareKit/ObservationFrontend.lean) normalizes that projection and produces a kernel-checked equality for each accepted definition. It rejects even discarded partial recursion. The [halting example](../../Examples/ObservationFrontend.lean) separately proves that no ordinary partial recursive code computes the second field everywhere. A rejection alone cannot establish this.

**What must be trusted?** The [affine circuit example](../../Examples/AffineEvidence.lean) connects two spellings of a modulo-16 decoder to one explicit term. A direct proof and a proved finite table checker both yield receipts. For every finite input list, `Receipt.run_ok` compares outputs and the decoded final state. The wrong coefficient provably fails admission. For proof generation, [graph emission](../../SquareKit/Internal/GraphEmissionContract.lean) decodes both the generated Lean type and proof body into a bounded semantics independent of the producer. [Host environment inspection, installation and execution](../../SquareKit/Internal/GraphEmission.lean) remain trusted.

**Can another language supply the source?** The [matched clients](../../experiments/existing-language-frontends/README.md) offer reusable tests for sum elimination and state. [Recorded runs](../../experiments/existing-language-frontends/evidence/results.json) agree on 18 Booleans across Haskell and Agda-generated Haskell. An unused failing branch succeeds while forcing bottom fails. Any importer must explain this evaluation distinction. These runs establish neither import nor proof transport.

## Tests that could overturn an attractive design

Choose cases that ask different questions before generalizing a feature.
Each case can challenge an assumption without adding a feature to the first
release.

| Tempting shortcut | Independent challenge | Consequence for design |
|---|---|---|
| Freely duplicate or share a computation | [Random functions](higher-order-random-functions-implementation.md) distinguish equal marginals from unequal joint laws. [Mapped aggregates](../../Examples/MappedAggregate.lean) give a deterministic client with explicit charges. | Ask separately whether a rewrite preserves results, correlation and costs. |
| A successful run tells us everything | [Interaction strategies](finite-interaction-strategies.md) compare pending and returned results and entire histories. [Weak higher-order behavior](weak-higher-order-comparison.md) distinguishes return and silent divergence. [Internal iteration](internal-selected-certificate-solver.md) recovers an independently specified partial result with a chosen trace. | Let a client specify how much execution it observes. Require separate evidence for totality. |
| A numeric grade proves safe use | [Mode compilation](mode-based-adjoint-compiler.md) distinguishes linear from duplicable uses. The [grade study](grade-constraints.md) rejects joining fractions with different origins even when their sum is one. | Check an inferred certificate independently. Keep provenance and usage counts distinct. |
| Every implicit coercion is harmless | [Variance](variance-and-subtype-evidence.md) supplies composition laws while membership and agreement of competing paths remain additional obligations. | Present alternative routes and expose unresolved comparisons. |
| A change of presentation always saves work | [Local universes](local-universes-dependent-constructors.md) share inputs for sums and products. The original Type implementation already had short strict laws. [Mixed recovery](sum-recovery.md) has a short direct precomposition route. | Compare against the best existing direct argument, including the setup of automation. |
| One kind of success transfers to every model | [Smooth cubical construction](myers-smooth-model.md) supplies model operations. The [crisp source obligation](https://github.com/VladimirMarko/conaled/issues/803) still requires the source judgments and their preservation. | Test a genuinely restricted context. A model of some operations cannot validate arbitrary source reasoning. |

## What to build or compare next

**Start with two author tasks.** Use the dependent packet above to test whether
the program being proved is the program being run. Use the queue cursor to
test whether someone other than the implementer can add a meaningful operation
or type. For example, start with the two layouts of `[1,2,3]` at position 2.
Deleting then appending 4 should yield `[2,3,4]` at position 2. Resetting to
position 0 should preserve the ordinary head observation and fail the cursor
contract. Keep the two programs separate until a repeated obligation makes a
shared abstraction worthwhile. Reserve a third domain unseen by the designers
for the [independent trial](https://github.com/VladimirMarko/conaled/issues/871).
Both examples here are already exposed.

**Compare three implementation strategies on the first task.**

* An embedded Lean declaration can exploit elaboration and checked evidence
  quickly. List every place where Lean supplies scope, substitution, equality,
  recursion or proof search. Count how much the author still writes.
* A small explicit source with a separate checker can expose those commitments.
  Start by targeting the existing derivations. If the frontend hardcodes
  every user theory, it has demonstrated a new notation. The next test is
  adding a theory through ordinary definitions without changing the checker.
* An algebra of context extensions, projections, pairing and composition may
  let users recover substitution from laws. Compare it against the existing
  scoped implementation on open terms and ordered substitutions. Record any
  extra coherence equations the author must provide.

For each route, separate the language specification, its implementation,
the libraries written by users and any optional optimization. Record exactly
what fails if host assistance is removed. A primitive deserves consideration
when a concrete program exposes a missing capability and the library
alternatives have been tried. Poor diagnostics or slow elaboration alone
are weak evidence for changing the semantics.

The [interpretation assistance trial](interpretation-assistance.md) already
separates generated applications from author-supplied mathematical laws.
The [proof requirement trial](proof-requirement-author-trial.md) and
[construction and observation comparison](construction-observation-author-trials.md)
provide protocols for separating discovery, proof construction and setup.
Measure first use and maintenance separately. Include repairs, failed checks,
preparation time, and how many definitions outside the client changed.
Require an independently checkable expansion if search is offered.
A failed search should leave a specific goal or a diagnosis of exhausted
search, never a claim of mathematical impossibility.

## Where open work intersects

These links route obligations. None makes completion of a whole programme
a prerequisite for writing the first client.

* [#288](https://github.com/VladimirMarko/conaled/issues/288) covers extension,
  [#289](https://github.com/VladimirMarko/conaled/issues/289) dependent
  judgments and [#290](https://github.com/VladimirMarko/conaled/issues/290)
  theory interfaces. Compare [#870](https://github.com/VladimirMarko/conaled/issues/870)
  against the existing binding implementations. Apply
  [#869](https://github.com/VladimirMarko/conaled/issues/869) to recovery and
  [#878](https://github.com/VladimirMarko/conaled/issues/878) to competing
  proofs. They test different automation claims.
* [#610](https://github.com/VladimirMarko/conaled/issues/610) is a smaller
  alternative if the immediate goal is removing explicit variable indices
  from ordinary scalar programs. [#609](https://github.com/VladimirMarko/conaled/issues/609)
  tests sharing. [#116](https://github.com/VladimirMarko/conaled/issues/116)
  and [#117](https://github.com/VladimirMarko/conaled/issues/117) address
  surface comparisons. [#834](https://github.com/VladimirMarko/conaled/issues/834)
  supplies [reproducible cases](dependent-elaboration-cases.md) for separating
  Lean behavior from a missing language feature.
* [#200](https://github.com/VladimirMarko/conaled/issues/200) connects
  logics and computations. [#109](https://github.com/VladimirMarko/conaled/issues/109)
  covers recursion, [#481](https://github.com/VladimirMarko/conaled/issues/481)
  frontend and reactive admission, and [#504](https://github.com/VladimirMarko/conaled/issues/504)
  a concrete foreign-source test. Preserve the narrower evidence each supplies.

The [existing agenda](language-research-agenda.md), [architecture comparisons](architecture-scaling-study/results.md)
and [semantic traditions survey](semantic-traditions-coverage.md) cover
alternatives and earlier decisions. The proposed missing deliverable is a
reproducible path from **author input through interpretation to independently
replayable evidence and a requested observation**, with a recorded cost for
adding something unexpected. None of the cases inspected established all
of those properties together.

## Scope and evidence

Survey on 2026-12-13 at [b392808e](https://github.com/VladimirMarko/conaled/commit/b392808eb3b2302d80411a005397e93996538f7f).
The inventory included 63 application directories, 46 experiment directories,
800 top-level research Markdown files and 899 GitHub issues excluding pull
requests (742 closed and 157 open). These are discovery counts. I screened
names, issue titles and selected issue histories, then traced promising
claims into linked code, experiment records and negative cases. This is a
purposeful sample. Historical research reports retain their original schedules.
Use the live issues for assignments.

I queried the built client using `lake env lean` with the following input.

```lean
import Examples.DependentPairSharedClient
open SquareKit.DependentPairSharedClient
#print axioms compiled_image
#print axioms selected_joint
#eval (initialCode.run environment).1
#eval (substitutedCode.run environment).1
#eval (targetCode.run environment).2.val
```

The three reads returned 3, 6 and 6. Both declarations used only permitted
axioms. The five [grade comparison tests](../../experiments/graded-ownership/test_constraints.py)
also passed. Other results above rely on the existing sources and records.
This survey did not repeat the historical author trials or rebuild the library.
