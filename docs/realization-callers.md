# Choosing an executable realization

Use the observation a caller needs to choose its interface. The owner-approved
scope recorded in [#811](https://github.com/VladimirMarko/conaled/issues/811)
adopts [#794's bounded author/capability findings](research/realization-author-trials.md#decision-matrix)
and offers [#793's observation frontend](research/observation-frontend.md) as
opt-in. These decisions do not depend on accepting a general performance claim.
[The #795 targeted cost report](../experiments/realization-costs/Decision.md)
records nested-closure costs, full-sort reuse and checked maintenance findings.
[#795 closed with publication acceptance](https://github.com/VladimirMarko/conaled/issues/795#issuecomment-7527640944)
under its narrowed scope. The accepted interfaces
establish neither general speed nor general author-productivity advantages.

## Nested closures with supplied primitives

For eligible simply typed clients returning or capturing nested functions,
prefer [ExecutableSquareCompiler](../SquareKit/ExecutableSquareCompiler.lean).
It reuses the existing categorical compiler for base, unit, product, sum and
function types. When preserving an existing enriched compiler's selected
behavior, use the exact
[RecursiveCarrierComparison](../SquareKit/RecursiveCarrierComparison.lean)
bridge:

1. Retain the original source, arbitrary base decoder and primitive package.
2. Supply `PrimitiveBridge` implementations on the recursive executable carriers,
   with equality to each logically transported primitive's selected runtime edge.
   `bridgePrimitives` derives decoder correctness from that evidence.
3. Use `compileRealization` for each source and the generic `compile_forward` /
   `compile_backward` laws to connect its complete result to the old model.

[HC](../Examples/RealizationAuthorTrial/HC.lean) checks a captured nested closure
and a second source sharing its result. Unlike the retained
[HB baseline](../Examples/RealizationAuthorTrial/HB.lean), it needs no per-program
`closureCode`/`closureCode_exact` or `bundleCode`/`bundleCode_exact`.
The baseline exactness proofs are short; the finding is removal of duplicated
runtime definitions and correspondence proofs, not a proof-time ranking.
Typed source/context construction and task-specific semantic proofs remain.
Primitive implementations and their bridge proofs are setup shared by programs.
The supplied operations must execute in the selected setting; a `PrimitiveBridge`
inhabitant alone is not evidence of successful compilation.

Keep the enriched mathematical interface and its full model available. The
recursive equivalence recovers products, sums and nested functions, including
selected tags and semantic values outside the decoder image. This is logical
full-model recovery, not reconstruction from runtime data: `backward` and
`Erased.out` are noncomputable. No injective, surjective or executable base
decoder is required by the comparison.

Decoder correctness alone does not preserve selected runtime tags. Full decoded
function equality includes off-image arguments; application-only `Related`
forgets that information and has a separate primitive admission condition.
The [checked controls](../Examples/RecursiveCarrierComparison.lean)
`OffImage.no_runtime_only_inspector`, `weak_not_exact` and
`HigherOrderControl.exact_not_relational` distinguish these guarantees.
An arbitrary semantic-inspecting primitive needs supplied executable evidence
or a richer representation. A logical equivalence cannot manufacture it.
See the [comparison contract](research/recursive-carrier-comparison.md).

## Optional adapters and retained interfaces

The letters below match the [frozen author trial](research/realization-author-trials.md#families-and-preserved-contracts).
Use an adapter when it removes repeated work in the actual caller; direct APIs
remain available under their original assumptions.

| Family | Caller guidance and checked route |
|---|---|
| D, exact squares | Optional [selected composition](../SquareKit/ExecutableRealization.lean). [DC](../Examples/RealizationAuthorTrial/DC.lean) reuses horizontal/vertical pasting with extensional middle agreement and whole-model recovery. Direct `Squares` composition remains suitable when its runtime bridge is already cheap. |
| M, measured stack | Optional [complete-budget realization](../Applications/Stack/MeasuredRealization.lean) when a caller reuses model budgets through composition. [MC](../Examples/RealizationAuthorTrial/MC.lean) transfers those budgets while retaining exact value/tail/count proofs. Direct `compileCode` and `Certified` remain available; the instruction tariff does not charge code construction or machine execution costs. |
| R, relational enclosure | Retain [the direct higher-order compiler](../Applications/Intervals/HigherOrder.lean). [RB](../Examples/RealizationAuthorTrial/RB.lean) already executes under the nonfunctional relation; packaging did not remove recurring work or recover semantic witnesses from intervals. |
| T, representation transport | Retain [ExecutableTransport](../Applications/Representations/ExecutableTransport.lean). [TB](../Examples/RealizationAuthorTrial/TB.lean) preserves both directions and actual intermediate-dependent bills. Value cancellation does not cancel its positive bill. |
| P, witness-sensitive parsing | Retain [indexed composition](../Applications/Languages/IndexedCompositional.lean) and [WitnessTrie](../Applications/Languages/WitnessTrie.lean). [PB](../Examples/RealizationAuthorTrial/PB.lean) retains exact word-indexed witnesses and restriction laws; Boolean recognition cannot recover the selected parse. |
| S, syntax generation | Retain [compileCode](../Applications/Stack/Realization.lean). [SB](../Examples/RealizationAuthorTrial/SB.lean) generates typed code without a semantic interpreter. Execution separately requires one; realization packaging is optional. |
| Q, selected records | Retain [Head's direct selector interface](../Applications/Sorting/Head.lean). [QB](../Examples/RealizationAuthorTrial/QB.lean) reuses the exact first-on-ties record in a reporting observer. Wrapping the same selector supplied no recurring-work benefit. Choose the algorithm as below. |

## Ordinary observation declarations

Use #793's opt-in `observation` declaration for its
[supported pure-total fragment](research/observation-frontend.md#frozen-fragment-and-setting):
ordinary products/records, projections, lets, transparent nonrecursive
combinators, composition, returned lambdas and supported dependent payloads.
[Checked clients](../Examples/ObservationFrontend.lean) retain the full `.source`
and kernel-checked `.correct`, without per-use duplicate programs or extraction
proofs. Opaque producers and replacement algorithms need reusable proved
provider equations; existing total recursive algorithms remain supplied
computations. Missing dependency metadata or demanded unavailable data is an
explicit obligation. Dropping unused fields does not justify dropping IO,
exceptions or divergence from an effectful contract. A stronger observation may
need richer data or new evidence.

## Head-only selection and full-sort reuse

For a standalone first maximum, use selection rather than computing a full sort.
Choose between direct `Head.select` and
[`Head.cachedSelectFast`](../Applications/Sorting/CachedHead.lean) for the workload.
The latter adds empty/singleton dispatch around the #808/#810 cached fold.
Its `cachedSelectFast_eq_run` theorem preserves the complete optional original record,
including first-on-ties identity and tags forgotten by arbitrary decoders.
[Checked cases](../Examples/CachedSortingHead.lean) include empty inputs, ties
and non-surjective decoding.

Under `measuredFast_work`, the fast cached route evaluates the combined key/decoder
zero times for lengths zero/one and `n` times for lengths at least two.
The original `cachedSelect` remains available with its unchanged `n`-score
contract. The direct selector evaluates the score `2 * (n - 1)` times, with
natural subtraction. All three make `n - 1` comparisons. The fast cached
route's tail-recursive accumulator and abstract slot bound address a different
cost from scoring. #795's retained descriptive singleton/expensive-key evidence
includes regressions; neither key caching nor those counts establish a preferred
implementation for every workload. Score/decoder work, construction, allocation
and backend behavior need their own assessment.

If the complete sorted sequence is required or reused, compute it once through
`Head.sorting` or `Head.insertion` and take its head. Selecting first and then
sorting repeats work for that observation; a selected record cannot recover the
full list. Erasure and realization packaging do not discover a new algorithm.
The [cached-selector report](research/cached-sorting-head.md) separates its
proved counts and abstract slots from backend allocation and machine timings.
The #810 score-only fold boundary moves the generic score-composition closure
from the per-element loop to selector setup in the pinned generated C.
`cachedSelect_eq_fold` preserves the exact previous result; that compatible route
still scores a singleton once. Setup constructs the composition even for an
empty input. This removes one recurring allocation site; it does not establish
a speed improvement or an allocation-free selector. Continue choosing the direct
or fast cached route according to the workload. #812's `cachedSelectFast` skips
the singleton score call and cached-accumulator construction, while reusing the
same fold for larger inputs. Its generic setup still constructs a composition
closure. No matched timing campaign establishes a speed ranking for this route.

## Existing consumers and remaining work

At the #811 base `8a4db0a8`, inspection of the existing compiler/carrier clients
found no additional eligible client with duplicated nested-closure runtime code
beyond the integrated examples and retained trial baselines. Preserve those
baselines as comparison evidence. Optional D/M wrappers do not by themselves
justify migration tasks.

[#809](https://github.com/VladimirMarko/conaled/issues/809) delivered saved typed
closures across process restart through
[ClosurePersistence](../SquareKit/ClosurePersistence.lean), using the
[explicit code/environment target](research/closure-code.md).
The [persistence report](research/closure-persistence.md#recovery-and-execution)
describes exact recovery of the selected typed code and captured environment.
`load_save` recovers that full runtime value under sufficient byte/depth limits;
`load_save_invoke` preserves its fuel-bounded result, including tags and traces.
`invocation_sound` states the separate decoded agreement. Independently
implemented functions are not equated merely because they decode alike.
The schema and supplied primitive contracts bound admission; the
[transport boundary](research/closure-persistence.md#process-and-transport-boundary)
retains external IO assumptions and makes no crash-atomicity or machine-speed claim.

[#810](https://github.com/VladimirMarko/conaled/issues/810) delivered the score-only
fold boundary; [#812](https://github.com/VladimirMarko/conaled/issues/812) delivered
the compatible singleton-fast route and its distinct tariff, as described
[above](#head-only-selection-and-full-sort-reuse).
[#235](https://github.com/VladimirMarko/conaled/issues/235),
[#36](https://github.com/VladimirMarko/conaled/issues/36) and
[#481](https://github.com/VladimirMarko/conaled/issues/481) retain preservation,
author-language and admission work. #795's completed targeted assessment does
not broaden these caller choices or complete its interrupted and unstarted
measurement campaigns.
