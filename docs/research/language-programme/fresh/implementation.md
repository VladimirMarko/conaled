# What the project author actually gets

For #1149 at `65c1540a99a5fcbc5be92d637ebc8910363404c4`, keep the project command unchanged. Start both authors with explicit imports of `Examples.BindingLibrary`, `Examples.ProjectEntry` and a small shared Lean file for bits, basic type names and equality. Offer the full expression library and the general context-changing fold as **separate** later requests. Record which obstacle each request addresses before disclosure.

## Evidence for the boundary

The import premise needs one correction. In `scripts/forms-project.py`, `build.visit` adds `Examples.ExpressionLibrary` on **use**, `Examples.ProjectEntry` on **entry**, and the specified providers on **library** and **from**. Only the single-file `scripts/forms.py:translate` imports the expression library unconditionally. The project driver calls `declarations` instead. Even the unrelated `scripts/test-forms-project.py:Projects.echo` uses `(use Equal same Truth)`.

I followed import lines recursively through tracked Lean sources at the pin. Counts include each root once and exclude external packages and implicit imports.

| Root | Local modules | Available support |
|---|---:|---|
| `Examples.BindingLibrary` | 15 | `bindingSignature`, `Raw`, `beneath`, `replaceable`, `meaningOf`, `substitution`. Also `SquareKit/DependentTheoryMaps.lean` already gives `OperationMap.act_rename` and `act_subst` for suitable maps. |
| `Examples.ProjectEntry` | 1 | `AuthorProject.Entry` and `run`. Correctness applies after parsing. Neither conversion is certified. |
| `Examples.ProjectWords` | 37 | `ScopedWords.parseWord`, `display`, `parsePair` import `Examples.WordLibrary`, bringing queue simulations, `execution` for literal suffix code and `Applications.Stack.Machine` with `compile_correct`. |
| `Examples.ExpressionLibrary` | 153 | Includes BindingLibrary and WordLibrary, plus `Examples.ScopeLibrary` with `Compatible`, `transfer` and `executes`, slot checking, front inspection and other clients. |

The union is 155. For the smaller start, copy the bit conversions over `List Bool`, omit stack-specific `displayResult`, and expose `Small`, `Truth`, `Equal`, `same` directly in the shared file. Charge preparation and replay the adapted echo first. Keep requests for existing stack support distinct from requests for new proof principles.

`ScopeLibrary.transfer` compares fixed carriers under all related fresh assignments. In `experiments/expressions/draw/World.lean`, `OpenFold.lower` also moves old slots along a target change, even for zero new source slots. `OpenFold.transfer` already proves the induction given stability, lookup and local laws. Offering World alone later preserves that distinction. Withhold draw’s `Interface.lean:SingleDraw.execute` and stream’s `Adapter.lean:PrefixTrial.Author.sound`. Both discharge substantial work before the earlier project entries specialize them.

## Avoid measuring an artificial blockage

`forms.py:term` offers names, application and binders. Closed `compute` uses kernel decision. Authors can apply imported eliminators. Permit author-written Lean providers from the outset and report their proofs and adapters separately. Require the project to assemble identifiable choices and apply evidence. An entry can import all five fields unchanged. Also, `Raw` lives in `Type 1` while entry inputs and outputs must be small. Keep syntax behind a named execution function when appropriate.

Freeze allowed source and compiled closures, search paths, toolchain and supplied examples. Keep generated module names disjoint. Record per-file imports, selected names and actual dependencies of elaborated types and bodies, including instances. `check_providers` checks availability through imports. `scripts/InspectEntry.lean` checks five direct constants. Neither establishes provenance through wrappers. Replay direct Lean independently and test parsing and display separately.

**Falsification test.** In a disposable copy add an unused `library` binding selecting `SquareKit.Author.transfer` through `Examples.ExpressionLibrary`. The smaller boundary should reject it even if echo’s five names and output stay identical. Then allow the full library and check that the provider resolves. Reject any claim of isolation if the first case passes.

**Strongest objection.** Removing familiar `use` conveniences may measure packaging friction and penalize project authors. Retain the full library as an unchanged comparison and distinguish missing names from missing laws. A single assisted retry cannot separate prior learning from tooling effects.

Source inspection only. I inherited coordination history including a prior operation request. I saw no other assessments or new trial materials. Prior exposure, participant reuse and tool-builder familiarity limit conclusions about discovery by newcomers.
