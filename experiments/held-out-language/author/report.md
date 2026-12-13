# Assisted author report

I chose triangular weaving drafts after reading the brief and the start of the display library. See the unchanged intent. I used the supplied local sources at 06b9e5a77744e060b62ce7291767a5477e8460bb and pinned Lean 4.35.0. The model version, effort setting and numerical agent budget were unavailable to me. No external help or budget changes. I did not see another author's draft.

## Observations

* `Trial.lean` uses `SquareKit/FirstOrderDisplay.lean` for arithmetic syntax, admissible parameters, two lifted binder maps and parity sections. I defined the arithmetic primitives and denotation, interpreted a crossing by its parity, and used addition to double. `probes/Whole.lean` fails because the section observation returns one bounded choice. This rules out direct use of that observation for the entire draft. It leaves encodings open.
* I defined `Wedge` as a height term and a body term in the twice extended context. The display restricts legal points. The Lean result pairs a height with a family of strips indexed by row, each accepting exactly the legal columns. `cells_reindex` checks section substitution under both binders. `reindex_ident` and `reindex_comp` prove syntax equality by first-order laws. `read_run` gives the actual body calculation. `run_reindex` checks equality of the entire result under every admitted map by comparing heights and all legal cells, using the substitution theorem and two lift equations. This includes the empty height.
* Thread, lift and hole readings share count evaluation and row structure. They differ only on the two crossing values. I gave each meaning independently, supplied the two pointwise laws and proved composition, preservation and compatibility with reindexing. The conclusion covers arbitrary output types at this universe. This trial does not vary the arithmetic model or the binding discipline. I proved no efficiency or materialization property.
* The first order gives height 3, warp, lift and a hole at the repair position. Reverse order gives 4, weft, no lift and no hole. The heights differ for every input. Because the sum itself is symmetric, `distinct_slots` additionally tests reading the two bound slots separately. `size_preserved` still transports a complete family of widths. `no_repair` rules out even a decoder just for this fixed cell at input 1 by comparing two height-three drafts with opposite decisions.
* In `Search.lean` I supplied the six goals, rule templates, depth four, intended propositions and rule-validity proof. The frozen `experiments/recovery-search/Discovery.lean` assembled the proof suggestion and tracked residuals. Withholding the punch rule leaves exactly that request. With the rule, `solved` follows from `Answer.closed`. Lean inferred contexts, types, models and intermediate comparisons at ordinary applications. I chose the proof route and supplied the mathematics, including the rule-to-proposition correspondence. Discovery did not infer those ingredients. Lean reduction, rewriting, simplification and arithmetic tactics handled routine proof steps.
* `Replay.lean` imports only `Trial`. The printed application appears verbatim in `generated`. I reversed the proof order in `edited` and replaced the whole application by one call to the shared law in `direct`. The two card results use the generated and edited proofs respectively. The local direct control shares all model setup. It costs one expression per use. Discovery adds 58 lines including semantic validity and controls, plus manual copying and separate checking. Renaming an ambiguous goal and giving a closed type for the column bound resolved two incidental errors. An attempted chained bound proof also used an unavailable field. The three retained negative probes and their diagnostics are separate from passing sources.

## Replay and decision

From the repository root, set `a` to the directory containing these three Lean sources. The following uses fresh standalone outputs and a prebuilt display library. For search-free replay omit the Discovery, Search and grep lines.

```sh
a=$(realpath "$a")
out=$(mktemp -d)
cp "$a"/{Trial,Search,Replay}.lean "$out/"
cp experiments/recovery-search/Discovery.lean "$out/"
direnv exec . lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -EhasSorry Trial.lean -o Trial.olean
  lean -EhasSorry Discovery.lean -o Discovery.olean
  lean -EhasSorry Search.lean > search.log
  grep -Fx "  $(cat search.log)" Replay.lean
  lean -EhasSorry Replay.lean
' bash "$out"
```

One warm dependency run with standalone Lean processes took 0.484 s for Trial (210 lines), 0.248 s for Search (58 lines, Discovery already built) and 0.269 s for Replay (48 lines). These wall times exclude environment setup and the coordinator's acceptance audit. All three negative probes failed for their expected reasons. No existing client, library, elaborator or core edits.

Retain display lifting for this fragment. Two dependent bounds reused the existing substitution calculus without extending the checker. Prefer the direct comparison law for ordinary use. Search exposed a missing leaf but required me to design the same derivation and justify its rules. The first-order syntax expresses the counts and crossings. The varying family, rule evaluator, equality reasoning and substitution traversal still rely on Lean. No new primitive is justified. Next test a different arithmetic representation and a separately stored row layout to see which comparisons still compose.
