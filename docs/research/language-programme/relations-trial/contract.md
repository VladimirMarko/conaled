# Contract assessment for #928

Retain matrices and the two named edges for this finite experiment. Keep the stronger edge checks. Label their scope explicitly and expose the computed middle witness if clients want to rely on the printed trace. Defer a core representation decision. I found no false theorem.

## What survives composition

In Examples/FiniteTheory.lean, Link.Laws.preserves lifts related primitive arguments through eval_related and stack correctness to every typed two-input program. Link.Preserves.via uses two possibly different middle values, runs the same program there and witnesses related outputs. This is unrestricted by limits. The shared labels in theory-files.md instead identify values by equality of one observation. The blur matrix in paths.relations cannot even be implemented by equality of two separate label maps. Both bits link to tone 1, forcing equal labels, but only bit 0 links to tone 0.

Examples/TheoryRelations.lean lines 43–136 distinguish this unrestricted relation from admission. For a through route, Admission amounts to composition on **legal pairs** of state and choice. It requires a joint witness with the choice below that state's limit. Path.results retains the witness state and runs the program on the middle choice, using all three closure checks. Its statement guarantees existence again. It hides which bridge was used. The proof body works for each supplied bridge, so one can factor out that stronger lemma without another law. Exact source and admission evidence remain available via Verified.checked even when Query.Meaning forgets details (Examples/RelationReplay.lean lines 30–97). A counter needs legal endpoint outputs and admitted inputs, but no legal middle output. It refutes unrestricted preservation. A blocked claim instead has unrestricted input witnesses.

## Separating controls

Use this file, called hidden.relations here.

```
op step 1
models
model left 2
limit 2 2
step 0 1
model middle 2
limit 2 2
step 1 0
model right 2
limit 2 2
step 0 1
relate first left middle 1 0 0 1
relate second middle right 1 0 0 1
via path first second
relate flat left right 1 0 0 1
relate partial left right 1 0 0 0
program go
return step:v
```

After building Examples.RelationReplay, run in the project shell from the repository root, replacing FILE and ARGS. Replay each successful emission separately.

```sh
lake env lean --run scripts/Relations.lean FILE ARGS > Proof.lean
lake env lean -EhasSorry Proof.lean
```

* For hidden, check, refute and missing each reject `path go 0 0 0 0`. Both transports, every range and admission pass. Both step laws fail. The only middle input gives 1 while both endpoints give 0. The composite relation is equality, so the endpoint output pair is admitted again with middle value 0. That witness differs from the actual middle run. `emit flat go 0 0 0 0` replays. Stronger still, I checked in Lean on the parsed path query q that `q.Meaning (.success 0 0) ∧ ¬ q.Checks (.success 0 0)`. To reproduce, use the conjunction in Query.Meaning with its first conjunct replaced by Link.Laws on q.path.relates. This finite predicate implies Meaning by Link.Laws.preserves. Decide it and the failed Checks by kernel reduction. This is intentional one-way soundness. Flattening would silently discard a failed implementation.
* `emit partial go 0 0 0 0` replays and reports transport ok. Legal left input (1,0) has no right mate since row 1 is empty. Transports is conditional on both input relations. It supplies no totality, choice function or reflection.
* For narrow, change only the middle limit to 1 2 and middle step to 0 1. `emit path go 0 0 0 0` replays despite failed first transport. `missing path go 0 1 0 1` replays blocked, while `emit flat go 0 1 0 1` replays success. Even universal endpoint transport along the flattened matrix cannot certify legal passage. Keeping the intermediate limit matters independently of the operation laws.

Also checked generically in Lean that for a through route both edge Transports together, a legal left input and unrestricted relatedness of both coordinates imply Path.Admits. Unpack witnesses z and u, apply first transport to get middle legality, second to get right legality, and reuse z,u. This needs no operations or closure. First transport alone rules out blocked when endpoints are known legal.

## Smallest change and limits

Clarify in relations.md that the report tests transport **per direct edge**. Rename the printed diagnostic in scripts/Relations.lean lines 7–13 to “all related targets legal for legal sources”. Transport and the selected middle triple occur in diagnostic comments only. Keep the existing admission contract. For inspectable trace claims, add an optional replay check of the chosen Bridge and middle run equation, test a changed witness and a changed result, and preserve the current proof when no trace is requested. No need to demand totality from every author. If a consumer needs a right continuation for each legal left pair, test that separate existential on partial first. A further discriminator for a trace is two legal bridges giving distinct middle results. I did not test witness selection stability or arbitrary chains.

I compared the target files to frozen 2eacccae, ran quick checks and used prebuilt modules in the project shell. Five generated proofs replayed. Private run.sh, out and Scope.lean retain the checks. First.lean and Second.lean hit recursion depth during direct specialization at default depth and at 1024. Factoring the general implication as above passed without overrides. No full build or audit. Prior exposure includes the shared brief, repository guidance and inherited session context. No participation in this design or access to other assessments. This tests contracts only, with no productivity or model-diversity inference.
