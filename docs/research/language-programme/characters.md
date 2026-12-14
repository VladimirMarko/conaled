# Checking the current text after an edit

[Issue #950](https://github.com/VladimirMarko/conaled/issues/950)
changes how the author can establish the [prepared input](prepared.md)
equation. For the 793-byte proof file, checking the new preparation took
102 ms after an edit, down from 7,498 ms with the line proof. The
prepared object grew by 26,744 bytes. Use the character option for
experiments with frequent edits. The [full comparison](input-cost.md) now recommends inline evidence
for a fresh batch. Starting a fresh process for each step is now
expensive relative to the proof.

## Replay

From the project shell on Linux run

```bash
lake build Examples.CharacterSource Examples.CheckedSource Examples.SharedReplay Examples.ReplayText
python3 scripts/test-prepared.py
lake env python3 scripts/benchmark-prepared.py --edits
```

In the [two-request example](prepared.md#replay), substitute
`derive prepare-characters proofs "$base.proofs" >"$out/PreparedProofs.lean"`
for the script preparation. Either form works independently for
`maps`, `proofs` and `theory`. Regenerate and check the module
whenever that file changes. A successful check concerns the contents
read by Lean at that time.

## What Lean checks

The [emitter](../../../scripts/Derive.lean) proposes both the character
list and the rows. Lean includes the current file independently. The
[scoped tactic](../../../Examples/CharacterSource.lean) checks conversion
to give a diagnostic, then supplies reflexivity for
`input = String.ofList characters`. Declaration checking still has
to accept that proof. The generator could lie about either list.
Rewriting with this equation and `String.toList_ofList` leaves the
usual tokenizer running on characters. Kernel decision checks its
result against the proposed rows. The proof-only character definition
needs no executable code.

The consumer still reads the whole file and proves exact string
agreement with the prepared input, even when whitespace would lead
to identical rows. A change to either input still invalidates its
old agreement proof. There is no dependence on an external split or
a digest, and no reuse of an unchanged prefix inside one edited file.
The tests change tabs, repeated lines, line order, separators, the
last line and the final newline. They also change the proposed rows,
substitute a false proof leaf and falsify a counterexample.

## Cost of changing one line

The [benchmark](../../../scripts/benchmark-prepared.py) changes
`flipped` to `alternate` for the send of `spinBack`. The smaller
script drops unrelated declarations. Both sizes verify `goal` in
`test` with the selected leaves. The unchanged map preparation
cost 3,322 ms of checking once and is shared across the comparison.
In the independent theory file, insert one or twenty bindings before
the existing shadowing binding, then change the first right side.
The [client](../../../experiments/theory-files/Prepared.lean) proves
certification of `client` and refutes certification of `prior`.

One local run, separate Lean processes with one worker. Sizes are
UTF-8 bytes before and after. The two preparation columns give the
sum of Lean profiler type checking times in ms. Remaining columns
refer to the edited preparation. Emission and total Lean elapsed
time are separate wall times in seconds. Import is included in Lean
elapsed time. RSS is the Lean process peak in MiB.

| File | Witness | Before | After | Emit | Lean | Import ms | RSS | .olean bytes | Proof nodes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Theory 312→312 | Lines | 1387 | 1359 | 1.22 | 2.55 | 954 | 4209 | 175152 | 1318 |
| | Characters | 55 | 55 | 1.24 | 1.29 | 943 | 3832 | 193560 | 1314 |
| Theory 578→578 | Lines | 3080 | 3056 | 1.24 | 4.24 | 924 | 4883 | 208472 | 2659 |
| | Characters | 61 | 66 | 1.21 | 1.32 | 939 | 3840 | 232112 | 1314 |
| Script 597→599 | Lines | 4211 | 4244 | 1.19 | 5.41 | 897 | 5270 | 229056 | 3091 |
| | Characters | 84 | 80 | 1.25 | 1.32 | 930 | 3852 | 252648 | 1314 |
| Script 791→793 | Lines | 7537 | 7498 | 1.24 | 8.70 | 938 | 6360 | 281176 | 4072 |
| | Characters | 97 | 102 | 1.19 | 1.35 | 915 | 3862 | 307920 | 1314 |

Nodes count the four theorem values in each prepared module, including
auxiliaries, using `Expr.sizeWithoutSharing`. References to definitions
count once per occurrence. The character data lives in a definition,
so even a constant proof count can accompany a growing object. The
emitted Lean text for the last pair grew from 2,868 to 6,092 bytes.
Absolute paths and compiler metadata affect sizes.

Each fresh agreement control imports the prepared module and proves
the rows of a new `include_str` using full text equality. All edited
controls took at most 0.1 ms of reported checking and 1.13–1.18 s
elapsed. The requests below include their own full agreement. Each
repeat checks the same request in another module. Times in ms exclude
request generation. The benchmark also reports per-module imports,
wall time, RSS and sizes.

| Edited bytes | Lines first / repeat | Characters first / repeat |
|---|---:|---:|
| 312 | 207 / 205 | 204 / 206 |
| 578 | 352 / 347 | 343 / 349 |
| 599 | 365 / 395 | 377 / 370 |
| 793 | 432 / 436 | 442 / 460 |

The saving is in renewing the input evidence. The requests still have
to verify the actual proof choices. These observations give no general
file size bound or reliable ranking of small request time differences.

## Larger control

The benchmark also reconstructs the original 1,575-byte
[shared example](shared.md#replay) from its sections. A local byte
comparison matched the earlier single file. Keep both emitted cases
and replace their common input proof with the prepared version.
Checking the preparation took 196 ms and the two cases together
1,163 ms. Both now pass within the existing limits. The
[earlier timeout](../dependent-elaboration-cases.md#one-large-source-equation-in-a-shared-proof-957)
used a different declaration structure. This comparison does not
identify a unique cause for that timeout.
