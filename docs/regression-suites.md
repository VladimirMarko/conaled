# Choosing regression suites

Run commands from the repository root in the [development shell](development.md#development-environment).
Use `./check.sh --quick` frequently and follow the [acceptance rules](development.md#build-modes)
for the changed inputs. Prefer a checked specialization or application for
a mathematical obligation. Use executable tests for observable process behavior.

## Offline infrastructure

`./check.sh --tooling` runs the quick check and these six suites in order.
They use Python and local tools including Git. Expect seconds rather than
the subsecond feedback targeted by `--quick`. Run an individual suite with
`python3 scripts/test-check-constructions.py`, substituting its filename below.

| Suite | Run when changing |
| --- | --- |
| `test-check-constructions.py` | Index spelling, links, review hints |
| `test-diagnostics.py` | [Log capture](diagnostics.md#capturing-lean-diagnostics), delivery or recovery |
| `test-measurement.py` | Process measurements and evidence |
| `test-model-warning.py` | Optional model configuration warnings |
| `test-warning-summary.py` | [Warning grouping and comparisons](diagnostics.md#warning-summaries) |
| `test-review-snapshot.py` | Review candidate capture, comparison or retention |

## Verification and specialized tests

The remaining scripts run on relevant changes. Python filenames below use
the same invocation unless arguments are shown. For Lean clients, prepare
the imported modules with Lake first. Keep native artifacts in fresh output
directories. Check each driver's instructions for external dependencies.

| Changed behavior | Suites under `scripts/` | Additional requirements |
| --- | --- | --- |
| Verification CLI and isolated acceptance | `test-check.py`, `test-check-candidate.py` | Real Lean fixture projects, cached dependencies and Git. Covers quick mode, incremental reuse and invalidation, clean retention, repeated audits, fresh compilation, concurrency, ordering, stale artifacts, coverage and failure exits. The workspace suite exercises retained compilation, exact receipts, real signal interruption, process-group cleanup, status, refusal and recovery. |
| Proof audit and coverage | `test-proof-audit.py`, `test-proof-audit-roots.py` | Lean fixtures and cached dependencies. Compile the real audit independently of project builds. Check rejection of private forbidden dependencies, admissions and unsafe declarations, acceptance of unused external axioms, and exact roots including private, generated and current-module declarations against an exhaustive scan. See the [anonymous and private proof comparison](research/retained-examples.md) for the boundary of imported declaration coverage. |
| Classification profiling | `test-benchmark-classification-clients.py`, `test-benchmark-classification-complete.py`, `test-benchmark-representable-classification.py` | Real Lean runs and measurement budgets |
| Interpretation assistance | `test-interpretation-assist.py --out DIR` | Lean checker and fresh evidence directory |
| Reactive execution | `test-bounded-fold.py`, `test-frp-driver.py`, `test-reactive-service.py`, `test-static-function-reactive.py` | Lean process clients |
| Migration and regional execution | `test-migration-service.py`, `test-pending-migration.py`, `test-regional-migration.py`, `test-regional-pending.py`, `test-regional-plans.py`, `test-regional-selection.py` | Lean drivers and independent protocol fixtures |
| Persistence | `test-closure-persistence.py EXECUTABLE DIR` | [Built executable and new artifact directory](research/closure-persistence.md) |
| Decision and geometry clients | `test-choice-driver.py`, `test-disk-driver.py`, `test-orthographic-rendering.py`, `test-schreier-diagrams.py` | Lean drivers and rendering fixtures |
| Numerical geometry probe | `test_lorentz_clifford_probe.py` | Python decimal arithmetic |
| Monitor reversal in weak arithmetic, including [bounded until](research/language-programme/until.md), [closed sentences](research/language-programme/sentences.md), [restricted proofs](research/language-programme/restricted.md), [rich sentences](research/language-programme/rich-proofs.md) and [proof files](research/language-programme/proof-file.md) | [replay.sh](../experiments/monitor-rca/replay.sh) | Use the [pinned revmat checkout](research/language-programme/subsystem.md) for the isolated proof and audit after changes to this experiment or its two temporal imports. |
| Contextual packet exchange | [replay.sh](../experiments/contextual-packets/replay.sh) | Run the [pinned Beluga replay](research/language-programme/exchange.md) after changes to the packet LF signature, swap or renderer. Checks both selections and three altered claims. |
| Named packet compiler | `test-language-packet.py` | Run after `lake build Examples.LanguagePacket`. Checks [CLI resolution and evidence replay](research/language-programme/README.md). |
| Named FIFO cursor | `test-named-cursor.py` | Run after `lake build Examples.NamedCursor`. Checks [two compiled layouts, replay and forged positions](research/language-programme/cursor.md). |
| Named occurrence cursor | `test-named-occurrence.py` | Run after `lake build Examples.NamedOccurrence`. Checks [replay and a substituted equal-valued occurrence](research/language-programme/occurrence.md). |
| Named finite choices | `test-named-choices.py` | Run after `lake build Examples.NamedChoices`. Checks [scope, admission and independent execution replay](research/language-programme/named-choices.md). |
| Uniform choices | `test-choice-obligations.py` | Run after `lake build Examples.SharedChoices`. Checks [universal proofs, refutations and tampered obligations](research/language-programme/uniform.md) and [local equation replay](research/language-programme/sharing.md). |
| Relations between finite models | `test-relations.py` | Run after `lake build Examples.RelationReplay`. [Matrix checks, witness failures and exact replay](research/language-programme/relations.md) |
| Selected route witnesses | `test-trace-relation.py` | Run after `lake build Examples.IntermediateControls`. [Specified, searched and unique middle observations](research/language-programme/traces.md) |
| Overlapping labels | `test-overlap.py` | Run after `lake build Examples.OverlapSwitch Examples.ScriptReplay`. [Exceptions and named reasons](research/language-programme/exceptions.md). [Expansion, cell edits, exact claims and replay](research/language-programme/overlap.md) |
| Finite theory files | `test-theory.py` | Run after `lake build Examples.TheoryAdmission`. [Programs, models, observations, composition and independent replay](research/language-programme/theory-files.md), including [stronger admission checks](research/language-programme/admission.md) |
| Realization and sorting | `test-measured-stack-realization.py DIR`, `test-relational-realization.py [DIR]`, `test-sorting-head.py [DIR]`, `test-cached-sorting-head.py [DIR]` | Lean and native compiler. Supply a new directory or omit the optional path to print and retain a fresh temporary directory. |
| Textbook adapters and evidence | `test-adwh-reference-validation.py`, `test-adwh-snapshot-diff.py`, `test-extract-searchtree.py` | Python archive, receipt and command fixtures |
| Wasm serialization | `test-wasm-binary.py FILE` | [Generated JSONL fixtures](research/wasm-binary.md) |
| Wasm host and state | `test-wasm-host.mjs`, `test-wasm-artifacts.mjs`, `test-wasm-word-session.mjs` | Run `node --test scripts/NAME.mjs`. Set `WASM_ARTIFACTS` to the output directory of `scripts/WasmEmit.lean` for artifact and word-session tests. |

For the experimental recovery rules, run
`lake env bash experiments/recovery-search/replay.sh` after
[building the fixtures](research/language-programme/inference.md#replay).
This checks generated proofs and the two deliberately rejected projections.

For [authored interpretations](research/language-programme/translations.md#replay),
build `Examples.InterpretedOperations` and `Examples.InterpretationReplay`,
then run `python3 scripts/test-interpret.py` and
`lake env lean -EhasSorry experiments/interpretations/Turn.lean`.
For [comparing compiled paths](research/language-programme/comparison.md#replay),
build `Examples.PathControls` and `Examples.ScriptReplay` and run
`python3 scripts/test-compare-paths.py`.
For [least comparisons](research/language-programme/forced.md#replay),
build `Examples.ForcedControls` and check the standalone Turn and Forced
modules together as linked.
For [extracting a common program](research/language-programme/extraction.md#replay),
build `Examples.ExplanationControls` and add the standalone ExtractTurn
module to the least comparison replay.
For [disputed pairs](research/language-programme/explanations.md#replay),
build `Examples.ExplanationReplay`, run `python3 scripts/test-explain.py`
and replay the emitted programs, corner and exclusion as linked.
For [shared interpretation paths](research/language-programme/shared.md#replay),
build `Examples.SharedReplay Examples.ReplayText Examples.CharacterSource`, run `python3 scripts/test-shared.py` and
check `lake env lean -EhasSorry experiments/interpretations/sharing/Direct.lean`.
For [simultaneous proof choices](research/language-programme/assignments.md#replay),
also build `Examples.AssignmentPlan` and `Examples.ExpressionLibrary`,
then generate the two inputs to `Clients.lean` and check them together as linked.
For [typed author functions](research/language-programme/expressions.md#replay),
build `Examples.ExpressionLibrary`, run `python3 scripts/test-forms.py`
and replay all four files and both direct controls as linked.
For [changing carriers](research/language-programme/carriers.md#replay),
also replay `abstract.forms` and check `Carriers.lean` as linked.
For [constructing a model](research/language-programme/tables.md#replay),
also build `Examples.InterpretationReplay` and replay both author formats
and the `Cycle.lean` control as linked.
For [binding after elaboration](research/language-programme/binding.md#replay),
build `Examples.SelectorSource` and run
`lake env python3 experiments/expressions/binding/trial.py`.
For [ordered histories](research/language-programme/observation.md#limits-and-replay),
build `Examples.ExpressionLibrary`, regenerate the author declarations and
check the scoped control and its proofs in the same temporary directory.
For [executable representatives](research/language-programme/readback.md#replay),
recheck both normal forms, the expansion counts and the failure of
pointwise generation to imply uniformity.
For [the splice trial](research/language-programme/splice.md#replay),
check the two submissions together with the independent reference,
syntax recovery and stack comparisons.

For the [signature extension](research/language-programme/extend.md#replay), run
`bash experiments/expressions/documents/extend/replay.sh`.

Replay the [constructor evidence experiment](research/language-programme/once.md#replay)
with `bash experiments/expressions/documents/once/replay.sh`. Run the quick CLI
controls alone with `python3 experiments/expressions/documents/once/test-intro.py`.

For [style restoration](research/language-programme/styles.md#replay), replay
the author file, the observation criteria and both compiled runs.

For the [author project](research/language-programme/edit-language.md#run-it),
run `bash experiments/expressions/documents/author/replay.sh` and
`bash experiments/expressions/documents/author/test-copy.sh` for the shared fault.

For [two-field edits](research/language-programme/document-rows.md#replay),
build `Applications.Stack.WordCode`, then check the six standalone modules
and their stack outputs.

For the [document control](research/language-programme/workflow-trial/pilot.md#replay),
build `Applications.Stack.Comparison` and check the three standalone modules
in the order given there.

For [selectors at arbitrary depth](research/language-programme/probes.md#replay),
build `Examples.SelectorSource` and run the variation driver with the
original binding directory on `PYTHONPATH`.

For [authored assignments](research/language-programme/five.md#replay),
build `Examples.ExpressionLibrary`, run `python3 scripts/test-forms.py` and
check the generated, direct and comparison modules together.

For [native table sharing](research/lookup-sharing.md), run
`python3 experiments/finite-sharing/check_lookup.py` in the development shell
after changing the Lean compiler or any of the three lookup modules.
This exercises separate compilation, the standalone audit and both native links.

For [nested tuple selection](research/tuple-cases.md), build
`Examples.TupleCases` and run `python3 experiments/finite-sharing/check_cases.py`
in the development shell. Recheck the selector ABI, ordered traces and
source definitions after compiler or dependency changes.

For [retained slots](research/tuple-cases.md#retained-slots), build
`Examples.SlotVisits` and run
`lake env python3 -B experiments/finite-sharing/check_slots.py` on Linux
from the repository root. Recheck generated entry points and the native
cache dependencies when the compiler or storage modules change.

For [finite table lookup](research/language-programme/lookup.md#replay),
build `Examples.AssignmentControls` to exercise both reader stages, table
round trips and the duplicate and sparse controls.

For [recovering answer laws](research/language-programme/answers.md#replay),
add the four answer modules to the executable representative replay.
These check the list and count criteria and their independent counterexamples.
For [sharing and first errors](research/language-programme/diagnostics.md#replay),
run `bash experiments/expressions/bindings/shared.sh`. This includes the local slot replay.
For [local slot requirements](research/language-programme/slots.md#replay),
run `bash experiments/expressions/bindings/slots.sh`.
For [authored binding signatures](research/language-programme/bindings.md#replay),
run `bash experiments/expressions/bindings/replay.sh` and the scoped replay below.
For [independent binding languages](research/language-programme/fresh/README.md#replay),
run the starter check and both stages after changes to binding library exports,
project imports, the entry inspector or these standalone clients.
For [induction and valuation support](research/language-programme/lifting.md#replay),
run `bash experiments/expressions/lifting/replay.sh` after changing the recursor,
the binding signatures, these authors' dependencies or the project emitter.
For [project imports and checked entries](research/language-programme/projects/entries.md),
run `bash experiments/expressions/scope/projects.sh` and then
`python3 scripts/test-forms-project.py` when changing the driver, inspector,
shared translator, imported libraries or example sources. Also run the
open compilation suite below for shared translator changes.
For [textual entry contracts](research/command-boundary.md), run
`bash experiments/expressions/command/replay.sh` after changes to entry IO,
provider inspection, word parsing, sensor display or launcher selection.
It includes the project replay and checks the process streams and status.
For [native scoped execution](research/language-programme/runtime/README.md)
after changes to translation, word compilation, the pinned toolchain or
the proof bridge, run `bash experiments/expressions/runtime/replay.sh`
on Linux. The suite builds rejected replacements as controls too.

For [effective supplier choices](research/language-programme/projects/effective.md#replay),
retain the runtime directory and run the effective replay on Linux when
changing the evidence reader, compiler or word supplier contracts. The
pinned scope and backend comparisons deliberately reject unknown inputs.
To check [compiled callers](research/language-programme/projects/closure.md)
after changes to the pinned toolchain or session experiment, run
`bash experiments/expressions/closure/replay.sh` on Linux. The deliberate
generation changes take place only in temporary directories.

Repeat the [ordered importer trial](research/language-programme/projects/importer.md)
on Linux when changing coordinate queries, project loading or Lean header
handling. Run `bash experiments/expressions/importer/replay.sh` from the
repository root. Keep the artificial mixed installation isolated.
For [repeated project requests](research/language-programme/projects/session.md),
run `bash experiments/expressions/session/replay.sh` on Linux after
changes to selection, the project driver or the session. It uses the
baseline draw providers and compares outputs across three modes.
For [resumable parsing](research/language-programme/projects/stream.md),
run both replays in that guide after changing the indexed parser, memory
policies, answer representation or author tools. The challenge replay
takes the baseline evidence directory.
For [authored stream equations](research/language-programme/projects/codata.md),
run `bash experiments/expressions/codata/replay.sh` after changing the
coalgebra bridge, equation views, entries or session protocol.
For [mutual delays](research/language-programme/projects/guarded.md),
run `bash experiments/expressions/guarded/replay.sh` when changing those
equations, the underlying counter projects or the guarded compiler.
For [productive prefix delivery](research/language-programme/projects/delivery.md),
run `bash experiments/expressions/delivery/replay.sh` after changing the
guarded evaluator, cost model, session protocol or counter projects.
For [bounded histories](research/language-programme/projects/windows.md),
pass the directory printed by that replay to
`bash experiments/expressions/windows/replay.sh DIRECTORY` after changing
the wiring, lag analysis, feedback bodies or source tariffs.
For [selected imports and shared prefix laws](research/language-programme/projects/groups.md),
run `bash experiments/expressions/groups/replay.sh GUARDED DRAW` on evidence
directories from the guarded and draw replays after changing library
selection, the providers or the prefix consumers.
For [affected lexical lookups](research/lexical.md#replay), run
`lake build Examples.LexicalWork` and
`lake env python3 experiments/expressions/lexical/test_lookup.py`
after changing those catalogs or selectors, the Cross or TapeExample
fixtures, resolution policy, read masks or occurrence reporting.
For [nested binding lookup](research/nested-lookup.md#replay),
run the two source checks, tests, diagnostics and counts there after
changing frame projection, the pinned open proofs or binding search.
Also replay [moves and subsequent writes](research/moving-lookup.md#discovery-relocation-and-table-probes)
after changing binding search, occurrence relocation or the selected spans.
For [stream transport](research/language-programme/projects/transport.md),
run `bash experiments/expressions/transport/replay.sh` when changing
the product comparison, Cantor example or authored bit stream.
For [instance selection](research/language-programme/projects/aliases.md),
run `bash experiments/expressions/aliases/replay.sh` after changing
type emission, the counter, selected operations or the Lean version.
For the [filtered zip](research/language-programme/projects/held.md),
run `bash experiments/expressions/held/replay.sh` after changing the
counter clock, progress semantics or interruption policy.

For [open sequence pipelines](research/language-programme/projects/fusion.md),
run `bash experiments/expressions/fusion/replay.sh` after changing the
demand order, progress contracts or installed counter comparison. This
includes the filtered zip replay.

Run `bash experiments/expressions/emitted/replay.sh` for changes to
the [emitted zip bodies](research/language-programme/projects/emitted.md),
selected branch compiler or typed stack instructions. This includes
the open sequence pipeline replay.
For [Agda and Lean finite transitions](research/finite-surfaces.md), run
`bash experiments/existing-language-frontends/finite/replay.sh Agda-v2.8.0.2-linux.tar.xz v2.3.tar.gz`
with the linked archives after changes to graph export or sum compilation.

For [imported realizations](research/library-choice.md), run
`bash experiments/expressions/providers/replay.sh` after changes to loop
reductions, circuit work or provider installation and selection.

For [separate installation](research/installed-pull.md), run
`bash experiments/expressions/install/replay.sh` after changing pull images,
lookup order, module receipts or observation permissions. It includes the
typed pull replay. Expect six releases compared with clean and combined
builds, rejection of stale evidence and three standalone audits.

For [derived pull code](research/language-programme/projects/typedpull.md#replay),
run `bash experiments/expressions/typedpull/replay.sh` after changing typed
loops, observation selection, transition lowering or replay. This includes
the direct replay and the two new independent source checks.
For [clock interpretations](research/stream-settings.md), run
`bash experiments/expressions/streamsettings/replay.sh` after changes to
the two models, provider requests, gates or typed pull simulation. It
includes the typed pull replay, compares thin requests against a fresh
build and audits the six new modules.
For [bounded and whole clock observations](research/clock-observations.md),
run `bash experiments/expressions/observeclock/replay.sh` after changes to
the finite loop, response type, observation rules, guard or projection.
Expect rejection of both an unavailable observation and a mismatched rule.
For the [resumable driver](research/pull-driver.md), run
`bash experiments/expressions/pulldriver/replay.sh` after changes to the
stack listing, pull steps, driver table, process entry or storage tariff.
Expect a rejected executable caller and matching checkpoint histories.
For [bounded staging](research/bounded-staging.md), run
`bash experiments/expressions/staging/replay.sh` after changes to the pull
compiler, search or staging experiment. This includes the derived pull replay
and audits the four staging modules.
For [finite policy comparisons](research/language-programme/projects/visibility.md#replay-and-work),
pass both stream output directories to the visibility replay after changes
to those policies, finite generation, explanations or continuation answers.
For [minimum tagger state](research/language-programme/tagmemory.md#replay),
pass the stream, challenge and visibility directories to the tagmemory replay
after changes to monitor verification, finite search or these grammar examples.
For [single evaluation and finite draws](research/language-programme/projects/draw.md),
run both replays in that guide after changing the open fold, sequencing,
compiler bridge or author project tools. The challenge replay takes the
printed evidence directory from the baseline replay.
For [scoped extensions](research/language-programme/projects/extension.md#replay),
keep both draw output directories. Run the extension replay after changing
the sum construction, the tape actions, the interpretation theorem or
the project interface.

For [maintenance across word library releases](research/rotating-maintainers.md#replay),
run `bash experiments/expressions/relay/replay.sh` after changing factor
projection, summary operations, the project emitter or scope laws. Expect
a deprecation warning, rejected old matches and a partial proof suggestion.

For [authoring a Draw operation](research/language-programme/projects/scoped-operation.md#replay),
run `bash experiments/expressions/author/replay.sh` after changing the
project translator, goal display, extension kit or Draw bindings.

For [scoped reindexing](research/language-programme/projects/alignment.md#replay),
keep all three directories above. Replay after changes to substitution,
child or slot layout, handler restriction or the selected project bindings.
For [open compilation](research/language-programme/scopes.md#replay), run
`bash experiments/expressions/scope/replay.sh`,
`bash experiments/expressions/scope/challenge/replay.sh` and `python3 scripts/test-forms.py`.
For [semigroup identities](research/language-programme/semigroups.md#replay),
run `bash experiments/expressions/semigroups/replay.sh` both with and without `--mirror`.
For [finite countermodels](research/language-programme/finite.md#replay),
run `bash experiments/expressions/finite/replay.sh` after changes to the factors,
the semigroup author project or their comparison with Lean.
This also checks [positive separation](research/language-programme/positive.md#replay),
the stream examples and the selected proof dependencies.
For the [internal separation](research/language-programme/projects/future-views.md#replay),
pass the printed finite evidence directory to
`bash experiments/expressions/branching/replay.sh "$finite"` after changing
the assignment codes, transported observations or logical clauses.
For [resumable stream search](research/language-programme/clues.md#replay-and-accounting),
pass the absolute evidence directory from `finite/replay.sh` as `base` to
`bash experiments/expressions/clues/replay.sh "$base"` after changing
the stream observations, budget rules or finite witness checker.

The `reuse`, `omit`, `capability`, `relative` and `rules` replays
build their own project imports, including the graph equality library
used by the standalone source reader. Run each script directly from
the root. When changing those imports, try the affected command in
an isolated checkout with dependencies prepared and no project build.
A prior full build can hide a missing target.

For [fold uniqueness and proof arguments](research/language-programme/reuse/README.md),
run `bash experiments/expressions/reuse/replay.sh` after changes to the reader,
semigroup and finite proofs, or the optional reconstruction experiment.
For [author-defined omissions](research/language-programme/omit/README.md#replay),
run `bash experiments/expressions/omit/replay.sh` after changing those proofs,
argument assistance or the pattern language.
For [selected local proof arguments](research/language-programme/choices/README.md#replay),
run `bash experiments/expressions/choices/replay.sh` after changes to those selections,
the omission or correspondence readers, auxiliary paths or explicit universe choices.

For [selection histories](research/language-programme/history/README.md#replay),
pass the absolute evidence directory printed by the preceding choices suite
as `base`. Run `bash experiments/expressions/history/replay.sh "$base"`
after changes to edit replay, selected arguments or omitted applications.

For [dependent proof slots](research/language-programme/contextual.md#replay),
run `bash experiments/expressions/contextual/replay.sh` after changes to
the draft probe, Forms translation, expansion or witness review.

For [bounded premise search](research/language-programme/chains.md#replay),
use `bash experiments/expressions/chains/replay.sh "$base"` with the
contextual replay directory after changes to branch rollback,
provider selection or application checking.

For [data and proof applications](research/language-programme/outline.md#replay),
also run `bash experiments/expressions/outline/replay.sh "$chains"` with
the chains replay directory after changes to the pool, application
checks or the surrounding Forms probes.

For [joint proof proposals](research/language-programme/batch.md#replay),
pass the same contextual directory to
`bash experiments/expressions/batch/replay.sh "$base"` after changes to
grouped fills, placement of locals or expansion of quantified types.

For [partial assignments](research/language-programme/conditional.md#replay),
pass the contextual replay directory to
`bash experiments/expressions/conditional/replay.sh "$base"` after changes to
conditional inspection, module selection or dual readback.

For [source diagnostics](research/language-programme/focused.md#replay),
run `bash experiments/expressions/focused/replay.sh` after building
Examples.BindingLibrary, Examples.ProjectEntry and Examples.ExpressionLibrary.
Use this when changing the generated project bodies, captured diagnostics
or handling of a protected argument.

For [nearby library signatures](research/language-programme/signature.md#replay),
run `bash experiments/expressions/signature/replay.sh` with the same prerequisites
after changing application mapping, signature retrieval or the fold comparison.

For [argument order in finite summaries](research/language-programme/roles.md#replay),
run `bash experiments/expressions/roles/replay.sh` after changing the factor
model, root library bindings, query or independent meaning checks.

For [calculated word programs](research/language-programme/projects/words.md#replay),
run `bash experiments/expressions/words/replay.sh` after changes to the
provider equations, order calculation, installation or stack compiler.

For [independent specification checks](research/specification-checks.md#replay-and-limits),
run `bash experiments/expressions/adequacy/replay.sh` after changing
window observations, delivery, or the independent reader and clock tests.

For [intermediate implementations](research/intermediate-search.md#replay),
run `bash experiments/expressions/realize/replay.sh` after changes to the
packet reader, size routes, discovery or replay evidence.

For [composition explanations](research/checked-explanations.md#replay),
run `bash experiments/expressions/explanation/replay.sh` after changing
word labels, checkpoint plans, observation permissions or the CLI.

For [discovery by goal](research/language-programme/discovery.md#replay),
pass the contextual replay directory to
`bash experiments/expressions/discovery/replay.sh "$base"` after changes
to search, selected declarations, context or inferred arguments.

For [contextual substitution and projection](research/language-programme/graft.md#replay),
run `bash experiments/expressions/graft/replay.sh` after changes to the
packet reader, typed environment lifting or projection proof translation.

For the [identity proof surfaces](research/language-programme/dialects.md#replay-and-caller-effort),
run `lake build SquareKit.Internal.DependentJudgments.ReferencePath` then
`bash experiments/expressions/dialects/replay.sh` after changing the
reader, comparison corpus or reference rules.

For [the matched transport edits](research/language-programme/matched.md#replay),
use the same build, then run `bash experiments/expressions/matched/replay.sh`
after changing the trial corpus, reader or grading controls.

For [ordered transport](research/language-programme/orderedtransport.md#replay),
run `bash experiments/expressions/orderedtransport/replay.sh` after
the same build when changing the route checker, trial assignments
or two-step calls in the matched scripts.

For [unknown indices](research/language-programme/unknown.md#replay),
run `bash experiments/expressions/unknown/replay.sh` after changes to
packet choices, the projection template or the staged stack program.

For [joint reconstruction](research/language-programme/jointindex.md#replay),
run `bash experiments/expressions/jointindex/replay.sh` after changes to
unary inversion, substitution collisions or uniform payload classification.

For [source correspondence](research/language-programme/correspondence.md#faults-and-costs),
run `bash experiments/expressions/correspondence/replay.sh`.
For [kernel acceptance](research/language-programme/materialize.md#replay), run
`bash experiments/expressions/materialize/replay.sh`, then run its
`controls.sh` with the printed directory.
For [compositional reading](research/language-programme/family.md#replay), run
`bash experiments/expressions/family/replay.sh` and the separate frozen trial linked there.
Also run `bash experiments/expressions/law/replay.sh` for changes to that reader,
its installed clients, the [handler law](research/language-programme/law/README.md)
or its cost and expressibility controls. This includes the frozen family trial.
For the [named reader](research/language-programme/named/README.md#replay), run
`bash experiments/expressions/named/replay.sh` after changing the resolved
program rows, the selected links or the length interpretation.
For [named selection evidence](research/language-programme/plan.md),
run `bash experiments/expressions/plan/replay.sh "$named"` after changes
to capture, application indices or realization. Set `named` to the evidence
directory printed by the named reader. Append `trial0` for the smallest
project with all replacement controls.
For [ordered queries](research/language-programme/ordered/README.md#design-and-replay),
run `bash experiments/expressions/ordered/replay.sh` after changes to the
shared picker, ordered network construction or its indexing laws.
For changes to recovery, the iteration count, sharing or stack tariffs,
run `bash experiments/expressions/sharing/replay.sh` and the independent
[counter](research/language-programme/sharing/README.md#reproduce).
For [sharing an argument](research/language-programme/tariff/README.md#design-and-replay),
run `bash experiments/expressions/tariff/replay.sh` when changing the ordinary
handler interpretation, fork policies or their cost predictions.
For changes to [associative iteration](research/language-programme/addition.md#replay),
run `bash experiments/expressions/addition/replay.sh`. It includes the sharing replay.
For [binary schedules on weaker laws](research/language-programme/projects/powers.md),
run `bash experiments/expressions/powers/replay.sh` after changes to the
power criteria, emitted schedules or their accounting. It includes addition.
For [compressed word queries](research/language-programme/compressed/README.md#replay),
run `bash experiments/expressions/compressed/replay.sh` after changes to the
stateful stack interpreter, network index, word lookup, either grouping,
[repair after input changes](research/word-refresh.md#replay) or
[sparse propagation](research/sparse-words.md#replay).
This separate route exercises a large count without direct expansion.
For [balanced chunk indexing](research/language-programme/projects/indexed.md#replay),
run `bash experiments/expressions/indexed/replay.sh` after changes to that
index or its stack adapter. This includes the compressed replay.
For [scoped substitution](research/language-programme/scoped.md#replay),
also build `Examples.ValuePositions` and `SquareKit.DependentContextualSemantics`.
Replay the expression and tree comparisons together as linked.
For a change to [supplier evidence](research/language-programme/frontier/README.md#replay),
run the materialized replay, then the frontier replay and proof control in order.
Keep fresh directories for the independently captured reference and changed imports.
For [joint source and execution evidence](research/language-programme/joint/README.md#replay),
use both fresh directories in the joint replay after changes to record capture,
projection, graph checking or the selected programs. Run the resource comparison
separately when measuring costs.
For [repair across logical edits](research/language-programme/projects/repair.md),
pass the three completed evidence directories to the repair replay when
changing transfer, captured record equality or the alarm and word controls.
For [proof extraction](research/language-programme/auxiliary/README.md#replay),
run `bash experiments/expressions/auxiliary/replay.sh` for changes to permitted
expansion, source capture or the installed proof comparisons.
For changes to [proof origin diagnostics](research/language-programme/projects/provenance.md#replay),
pass the directory printed by that auxiliary replay to
`bash experiments/expressions/provenance/replay.sh "$aux"`.

For [operation requirements](research/language-programme/capability/README.md#replay),
run `bash experiments/expressions/capability/replay.sh` after changing
first-order recovery, the arity adapter or the scoped author installation.
For [equational recovery](research/language-programme/relative/README.md#replay),
run that trial and `bash experiments/expressions/relative/replay.sh` for
changes to the shared action, representative selection or scoped agreement.
For [inversion](research/language-programme/inverse.md#replay), run
`bash experiments/expressions/inverse/replay.sh` after changes to recovery
on expansions or the power implementation of the unary handler. This
includes the missing operations replay.
For [bounded probes](research/language-programme/bounded/README.md#replay),
run `bash experiments/expressions/bounded/replay.sh` after changes to
the capped word model, term discovery or its scoped installation.
For [author recovery](research/language-programme/rules.md#replay), run
`bash experiments/expressions/rules/replay.sh` after changes to the rule
parameters, empty elimination or recovery by adjoining a unit.
For [universe arguments](research/language-programme/universe/README.md#replay),
run `bash experiments/expressions/universe/replay.sh` after changing level
selection, core symbol substitution or the shared term reader.
For [extension and restoration](research/language-programme/restore/README.md#replay),
run `bash experiments/expressions/restore/replay.sh` after changing the
flag, pair or combined unit and involution construction, the rule library
or scoped lowering.
For [equation completeness and selected proofs](research/language-programme/projects/derivation.md),
run `bash experiments/expressions/derivation/replay.sh` after changes to
the completion or its certificate clients. It includes the relative and
restoration replays.
For [positive equation proof search](research/language-programme/enumerate.md),
run `bash experiments/expressions/enumerate/replay.sh` after changes to the
search, its signature enumeration or selected proof clients. It includes
the derivation replay.
For [missing operations](research/language-programme/partial.md#replay), run
`bash experiments/expressions/partial/replay.sh` after changes to availability,
reification or the unary target. It includes the capability replay.
For [shared bindings](research/language-programme/compact.md#replay), run
`bash experiments/expressions/compact/replay.sh` after changing the translation,
stack budget or partial client. It includes the missing operations replay.
For [dead bindings and product demand](research/language-programme/projects/dedup.md),
run `bash experiments/expressions/dedup/replay.sh` after changes to layouts,
the demand compiler or its prices. It includes the compact replay.
For [stack assembly](research/language-programme/assembly.md#replay), run
`bash experiments/expressions/assembly/replay.sh` after changing the stack
builder, the assembly cost model or the compilation order.
For [binary frames](research/language-programme/frames/README.md#replay), run
`bash experiments/expressions/frames/replay.sh` after changing the encoding,
frame laws, relational transport or length estimates. It includes the capability replay.
Check rejection of both source and host proof substitutions.

For [sharing and dynamic calls](research/language-programme/continuations.md#replay),
run `bash experiments/expressions/histories/compiler/reuse.sh`, including the earlier comparison.
For [typed blocks](research/language-programme/blocks.md#replay), run
`bash experiments/expressions/histories/blocks/replay.sh`. This includes the sharing replay.
For [pruning](research/language-programme/pruning.md#replay), run
`bash experiments/expressions/histories/pruning/replay.sh`. This includes the block replay.
For [correlated guards](research/language-programme/correlation.md#replay) or changes to
open slot compilation, run `bash experiments/expressions/histories/correlation/replay.sh`.
This includes pruning and the previous compiler controls.
For [branching program compilation](research/language-programme/lowering.md#replay),
check the two compiler routes and the counterexamples in a fresh directory
using the linked build and replay commands.
For [head-dependent updates](research/language-programme/front.md#replay),
run `bash experiments/expressions/front/probe.sh` and `python3 scripts/test-forms.py`.
For the [held-out observation change](research/language-programme/change.md#replay),
replay both versions of each submission against the frozen contract
and the separate update comparisons in isolated output directories.
For [equations and proof transport](research/language-programme/equations.md#replay),
build `Examples.InterpretationLaws`, run `python3 scripts/test-check-law.py`
and check the standalone proofs with the linked commands.
For [named proof scripts](research/language-programme/proof-scripts.md#replay),
build `Examples.ScriptReplay Examples.ReplayText`, then run `python3 scripts/test-derive.py`.
The suite recompiles emitted proofs against edited files and can take several minutes.
For [binary proof scripts](research/language-programme/structural.md#replay),
use the same build and run `python3 scripts/test-structural.py`. The linked
standalone comparison also needs `Examples.InterpretationLaws`.
For [proposing image proofs](research/language-programme/proposals.md#replay),
build `Examples.ScriptReplay Examples.ProofProposals Examples.ReplayText`, run `python3 scripts/test-suggest.py` and
replay the saved selections and two missing-law controls as linked.
For [local repair](research/language-programme/repair.md#replay), build
`Examples.ProofProposals Examples.SharedReplay Examples.CharacterSource Examples.ReplayText`, run `python3 scripts/test-repair.py`
and `bash experiments/interpretations/repair/replay.sh`.
For [prepared inputs](research/language-programme/prepared.md#replay),
build `Examples.CharacterSource Examples.CheckedSource Examples.SharedReplay Examples.ReplayText`. Run
`python3 scripts/test-prepared.py` and, on Linux,
`lake env python3 scripts/benchmark-prepared.py` for the independent
finite theory client and checking costs. For the
[character comparison](research/language-programme/characters.md#replay)
pass `--edits` to the same benchmark. For [input proof selection](research/language-programme/input-cost.md)
run `lake env python3 scripts/benchmark-text.py` on Linux. It compares
new and reused inputs, including expected depth and heartbeat failures of line proofs.

For [checked source reuse](research/language-programme/reuse.md#replay),
build `Examples.CheckedSource` and follow the linked temporary module
replay. This covers both file readers, invalidation and refreshed answers.

For the [finite label comparison](research/language-programme/factoring.md#replay),
build `Examples.FactoredQuery`, then run
`lake env lean -EhasSorry experiments/theory-files/Factored.lean` for the
source cases and `lake env bash experiments/theory-files/benchmark.sh`
for isolated operation checks. These are slower research checks.

For [exact recipe replay](research/language-programme/recipe-replay.md#replay),
run `lake build Examples.CursorLayouts` and then
`lake env bash experiments/recipe-replay/replay.sh`. This checks the
selected rule, witness edits and the independent cursor observation.

For the [held-out weaving trial](research/language-programme/held-out.md#replay),
run `lake env bash experiments/held-out-language/replay.sh` after building
the imports. It checks the original clients and compiler comparison,
a rejected result type and agreement of the generated and replayed terms.

The [push and pull request workflow](../.github/workflows/review-snapshot.yml)
runs the snapshot suite. The [weekly fresh workflow](../.github/workflows/fresh-verification.yml)
also runs `test-check.py` and `test-proof-audit-roots.py` alongside fresh
verification. Other suites require local selection. Update this list when
adding or retiring a suite or changing those triggers.

## When examples and process checks overlap

[Bounded fold](../Examples/BoundedFoldReactive.lean) already proves the
four-output fixture, admission cases and continuation behavior. Keep the
independent batch parity calculation and serialized continuation checks in
the process test. A proof about the machine cannot detect a dropped output
in the driver.

[Sorting head](../Examples/SortingHead.lean) proves agreement for general
inputs and checks duplicate keys and comparison costs. Keep interpreter and
native observations of payloads, ties and counters. Future purely mathematical
tie cases belong alongside the checked examples unless they expose a distinct
runtime failure.

## Recovery rehearsal

Run the [source-only bootstrap drill](research/bootstrap.md) after changes to
its controller, compiler, dependency pins or fallback. It needs upstream
library builds and uses disposable project directories. It checks the
reconstructed controller and compiler against independent observations.

```sh
python3 -I experiments/bootstrap/test.py "$(lean --print-prefix)/bin/lean" .lake/packages
```

Run the [offline package rebuild](research/offline-recovery.md#repeating-the-drill)
when changing the fallback archive, dependency discovery or isolated
recovery boundary. It starts with archived source trees and a working
Lean distribution. It requires a disposable Linux root with networking
disabled. The ordinary bootstrap test above starts after upstream
packages have been built.

Use the [full offline comparison](research/offline-audit.md#reproduce-the-comparison)
to test a recovery point for the entire default library. Retain an
independent source inventory. Check the recovered roots with and
without one source while keeping its compiled output available.
The report gives the archived inputs, graph and expected counts
for the pinned revision.
