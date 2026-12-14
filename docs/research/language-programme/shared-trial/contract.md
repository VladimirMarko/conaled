# Contract investigation

Keep the structured reader as an experimental author aid when the identity of a shared arrow matters. Keep composition, proof transport and compilation in the library. The strongest reason for `via` is that a spelling like `G M T` gives two callers a common, checked boundary for operations and proof selections. A bare list of fragment names provides a weaker promise.

## What survives selection

At snapshot `ddf903ca`, `Examples/SharedPaths.lean` (40–47, 69–110) gives all sections one namespace. It resolves just the selected route, program, source proof and model. The model must name the final section in either format. Only `via` checks that the first destination names the second source, keeps destination operations in theories and excludes operations from arrows. Row assembly concatenates two adjacent fragments at each destination before parsing. The resulting typed maps still need all their images.

`Script.certifyAll` (in `Examples/EquationScript.lean`, 137–164) checks a proof of every axiom image. `ScriptReplay.lean` (49–82, 103–106) transports the chosen source derivation and proves compiled agreement of its two translated sides for every satisfying model at the job's carrier size. The leaf lists traverse that derivation in order, with repetitions (`SquareKit/FirstOrderEquations.lean`, 138–145). They omit unused image checks and names of intermediate proof steps. Separately, `Run.Guarantee` (138–146) connects the selected program's entire grid to compiled execution in the chosen model. No premise identifies that program with a side of the chosen equation.

`SharedReplay.lean` (17–21, 46–64) ties each guarantee to the given files and query. `Evidence.compare` uses deterministic reading to recover one book and reduces equality of output numbers to equality of valid cells for any pair of input pairs. Even the original grids differ at (1,0). A common source, common suffix, input correspondence or preservation of a chosen relation would need separate evidence. The emitter generates individual proofs. The comparison follows by applying the lemma to both.

## Adversarial checks

Use the brief's four files in order and the following claims together with `expect`. Reset between edits.

```text
forward move goal test flipBack:stopped 0:0:0:2:2:2:1:1:1
reverse move goal test fixedBack:stopped 0:0:0:1:1:1:2:2:2
```

* In paths, `show forward move goal test` accepted a missing final arrow named only by reverse. Appending an empty `part G` failed with `duplicate name G`. Changing F's destination to N failed with `cannot follow N by M`.
* Changing the model's T to M failed with `expected model of T` in both formats. Moving `op zero 0` from T to the beginning of G passed both row requests unchanged. Paths rejected it with `operation in arrow`. Thus rows can attribute part of the model's vocabulary to G even though the model names T.
* Replacing `send spinBack flipped` with `send spinBack fixedBack` failed even for reverse alone in both formats. The checker expected a flip term and received a fixed term. Reverse uses `twiceBack resting`, yet the shared map must still transport `spinBack`.
* Renaming both occurrences of `flipped` to `also` passed in both formats. Replacing the program's `return step:x` with three rows `let y step:x`, `let z step:y`, `return step:z` also passed, despite a different displayed term. The CLI checks only target leaves and flattened outputs against user expectations. It generates fuller claims from current inputs (`scripts/Shared.lean`, 16–60).
* Original paths `emit` for both claims took 2.9 s. Its Lean replay passed in 17.4 s. After the above rename, rerunning that same generated file failed at the target file's line equality in 15.4 s. File evidence binds the original text even where reported leaves agree. This is whole-input invalidation.

## Smallest next step

Direct use of one named suffix and its certified axiom images suffices for mathematical composition. See `experiments/interpretations/TurnProof.lean` (98–100) and `TurnEvidence.lean` (38–46). File identity and inspectable choices remain separate services. Try a direct two-client version and a thin structured reader with a generated list of cited proof names per arrow. Ask both to detect a changed citation with identical leaves, distinguish a changed term with identical outputs, and recover both compiled grids after one suffix edit. Measure caller work and evidence regeneration separately. Keep names out of the semantic laws.

I inspected the snapshot and prior examples independently, with inherited coordination context and the shared brief. No other trial reports or prior authorship. CLI probes used existing Lean 4.35.0 builds. Only original paths and its stale variant underwent kernel replay here. Timings are single runs under concurrent load. No new Lean code or budget changes. An initial shell run was interrupted when direnv reset the output variable. I moved the temporary files back and reran with the directory set inside the shell.
