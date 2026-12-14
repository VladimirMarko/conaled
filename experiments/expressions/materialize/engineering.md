# Engineering assessment for #1024

At 455e9549af677441cb30d77261788f10cef1dd31, try a direct character scan to a **materialized list of entries**. Keep the independent ordinary compilation, the grouping stack, the explicit syntax of each authored proof and the declaration checks. The scanner would be a change to the validator. I did not establish equivalence with its original tokenizer. If retaining exactly that function is essential, the next task is an extensional lemma about tokenization or a proof for each concrete file.

## What fits

I copied the pinned `experiments/expressions/correspondence/{Source,Reader}.lean` and `scope/words.forms` into a private directory. The source has 6,486 ASCII bytes, 2,119 tokens including 508 pairs of parentheses, 57 imports and 53 declarations. A Python generator proposed an ordered list of all 110 `Entry` values, including every type and proof body. A private Lean probe proved an equality from the independent current file to exactly that list through the following pipeline.

1. Check the `include_str` result against the quoted string, then against `String.ofList chars` as in #970. I copied the tactic from `Examples/CharacterSource.lean` with its unrelated ScriptReplay import removed. For valid UTF-8 represented as `s.toUTF8`, prove `String.fromUTF8? s.toUTF8 = some s` once by unfolding the decoder and rewriting with `dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)`, then reflexivity. Prove the analogous reader equation on a variable string before instantiating it. Unfolding the bind at the large literal hit the depth limit.
2. Rewrite using `String.toList_ofList`. Scan characters with a reversed word buffer. Flush a nonempty word at space, TAB, CR, LF, either parenthesis and EOF. Emit parentheses individually. Keep the original identifier test in grouping. Pass the tokens through a private copy of `Reader.lean` lines 14–68 covering groups, terms, parameter wrapping, entries and the nonempty declaration guard. The copy exposes private functions under another namespace.
3. With `by decide +kernel` prove `readTokens (scan chars []) = some entries` on the proposed data. Compose the equations. Lean accepted `readProbe current.toUTF8 = some entries` with only propext, Classical.choice and Quot.sound reported. An extra final newline broke agreement. Changing a proposed `.ref "reads"` to `.ref "chain"` failed kernel checking of the structural equality. The latter is a change to evidence, with no assertion about well-typed translation.

This checks a representation of the captured UTF-8 bytes. Host file selection and interpretation by `include_str` remain assumptions. A binary capture should independently establish a round trip before quoting valid UTF-8 this way. The probe supplies no evidence about invalid inputs or files changed after capture.

## Where the original route stops

On the original reader, `(readFile text.toUTF8).isSome = true` by reflexivity hit the default recursion depth and also a local 1,024. More decisively, the following minimal example failed on Lean 4.35.0 with `import Reader`.

```lean
example : "x".replace "(" " ( " = "x" := by decide +kernel
```

Reduction stalled inside the slice searcher's iterator relation. The copied original `tokenize "x" = ["x"]` also stalled. The grouping stack accepted a hand-supplied short token list and the entire real list by kernel decision. Replacing the tokenizer only in the outer reader would leave the same problem inside `Variant.recognizes` at lines 123–126. Prepare the shared patterns through the same checked interface.

## One-run costs

Lean 4.35.0, one worker, default limits, prebuilt imports. Each row is a separate process with `lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0 -o ...`. Wall includes startup, elaboration and object writing. Kernel is the profiler's type checking total. Peak RSS is per invocation from wait4, rounded to MiB. Objects exclude imports. The table excludes support modules and the quoted string module. These figures compare the additional evidence for a single reading.

| Private probe | Source bytes | Object bytes | Wall s | Kernel ms | Peak MiB |
|---|---:|---:|---:|---:|---:|
| Full characters and string equality | 26,248 | 202,472 | 0.877 | 10.5 | 1,624 |
| Scan and read to exact entries | 22,817 | 118,848 | 1.872 | 1,320 | 1,969 |
| Scan to proposed token list | 13,839 | 105,176 | 1.013 | 432 | 1,728 |
| Supplied tokens to exact entries | 22,810 | 118,536 | 1.529 | 1,010 | 1,888 |

Composing the direct result with the independent current file took a further 0.467 s and a 28,712-byte object without profiling. Rendering the entry list from already extracted tokens took about 0.74 ms in Python, excluding startup, tokenization and file IO. No measurement here covers object capture or full client execution. The two-stage token path costs an extra module startup in this arrangement. Its two equalities were checked separately. Even excluding startup, their summed type checking time showed no advantage here. A genuine derivation checking boundaries and groups without rescanning was not timed. Retain that option for search or profitable reuse. In a separate grouping-only probe, marking the generated token list `noncomputable` reduced its module from 2,947,600 to 105,744 object bytes. Use proof-only data definitions for large witnesses when possible.

## Next experiment

Retain `Source.testEntry_sound` and `firstError_sound`. Test per-entry equations against shared named prefix contexts and finite snapshots, then compose the actual `firstError = none` by the recursive equation. Measure the longest binding and the proof at `reads` first. Compare one whole equality with sharing closed equations. Preserve fresh checks, all requested imports and lookup against both independently captured environments. `GraphArtifactEquality.constantEq_sound` applies to supported imported definitions, while imported theorem interfaces use `valEq_sound`. Quoting two equal records once can save space only if capture still checks both inputs. An unchanged wrapper can pass with a changed helper. Pin the dependency closure separately or make that limitation explicit.

Use the resulting literal entries for membership in the actual patterns and establish the selected variant and count before specializing `Client.correspondence`. Test wrong slot, well-typed proof redirection, changed import, changed helper behind an unchanged wrapper, adjacent accepted bytes and crossed choice. The measured proof ends before those obligations. #481 should distinguish this reader guarantee from artifact installation, the selected runtime and its IO. Neither the #489 fragment nor the #907 emitter needs to change to perform this experiment.

I inherited thread coordination history and the common brief. I had no prior role in this assessment and did not inspect the other assessments or #1025 drafts. I ran isolated scratch checks only. These measurements establish feasibility for one changed reader, with no claim of a cost bound, full audit or transfer to a second project.
