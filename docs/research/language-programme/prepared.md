# Replaying proofs over the same text

[Issue #945](https://github.com/VladimirMarko/conaled/issues/945)
keeps the [single-file replay](proof-scripts.md#replay) for a one-off
request. For two separate requests on the same pair of files, it was
cheaper here to prepare each input once. Editing just the script
leaves the evidence about the map file usable. The [new comparison](input-cost.md)
includes inline character proofs and the cost of starting each process.

## Replay

From the project shell, build the imports. Use a private output
directory to avoid mixing different runs of the same module names.

```bash
lake build Examples.CharacterSource Examples.CheckedSource Examples.ReplayText Examples.SharedReplay
lake env bash <<'SH'
set -eu
out=$(mktemp -d)
echo "$out"
export LEAN_PATH="$out:$LEAN_PATH"
base=experiments/interpretations/spin
derive() { lean --run scripts/Derive.lean "$@"; }
check_module() {
  lean -EhasSorry -j1 -R "$out" -o "$out/$1.olean" "$out/$1.lean"
}
derive prepare maps "$base.maps" >"$out/PreparedMaps.lean"
derive prepare proofs "$base.proofs" >"$out/PreparedProofs.lean"
check_module PreparedMaps
check_module PreparedProofs
derive "$base.maps" "$base.proofs" reuse goal test >"$out/Goal.lean"
derive "$base.maps" "$base.proofs" reuse exchanged simple >"$out/Other.lean"
check_module Goal
check_module Other
SH
```

For a counterexample request use `reuse-counter` with the same arguments
as `counter`. Run `python3 scripts/test-prepared.py` for the proof,
refutation, edits and stale inputs. The [benchmark](../../../scripts/benchmark-prepared.py)
also prepares the file `rows.theory` with `prepare theory`.
The [independent client](../../../experiments/theory-files/Prepared.lean)
proves the `client` comparison and refutes the `prior` comparison with
[the earlier checked-row interface](reuse.md).

## What is checked

The [emitter](../../../scripts/Derive.lean) proposes lines and token rows.
Each prepared module embeds the input with `include_str`, checks the
lines against the **entire string** and proves row equality by
[`from_lines`](../../../Examples/ScriptReplay.lean). A fresh request
embeds both files again. Its `Verified` statement refers to these
current strings. Each application of `current` passes the new string
explicitly and supplies `rfl` for its equality with the prepared input.
The equality is transported through `rows` before using the row theorem.
Checking only the expected row type would allow Lean to reduce both
`a b` and `a  b` to the same tokens. The [short spacing control](../../../scripts/test-prepared.py)
exercises exactly this case. Lean then checks the same
typed request as before, including model validity and the proof choices
or counterexample. Parsing the rows and verifying the request still
happen on every replay.

This experiment trusts the same file reading and Lean import environment
as the original. Inspect the generated statement, paths and selections.
Build the input modules from the emitted source in a clean directory.
Recheck a request from source to claim anything about current files.
Loading its old compiled result alone does not check disk contents.

* A change of proof label or model can use the same prepared modules.
  A missing selection or a substituted leaf list fails.
* A token edit near the end, spacing, a tab, CRLF or removal of the
  final newline invalidates reuse of the old text. Rebuild the affected
  input. The reader splits at LF and ASCII space and drops empty tokens
  and rows. Extra spaces allow the same claim after rebuilding. Tabs
  and carriage returns can change tokens.
* A change to the selected derivation can leave the equation unchanged.
  The old leaf sequence then fails even after refreshing both inputs.
  Emit the revised request. Inputs use fixed module names, so compile
  independent requests separately.

## Measurements

Run `lake env python3 scripts/benchmark-prepared.py` on Linux after
building the imports. Each row uses a fresh Lean 4.35.0 process with
one worker, default elaboration limits and profiling. Checking sums
the reported type checking events, rounded by Lean. Elapsed time
includes imports, elaboration and writing the object. Peak memory
includes mapped dependencies. Neither time includes running the
emitter. Other processes ran concurrently. These are local observations.

| Check | Checking ms | Elapsed s | Peak MiB | Lean bytes | Object bytes |
|---|---:|---:|---:|---:|---:|
| Whole-file row witness for the theory | 3750.1 | 4.97 | 5273 | 894 | 162648 |
| Line witness for the theory | 1193.2 | 2.37 | 4170 | 1401 | 168728 |
| Both theory claims with those lines checked | 175.1 | 1.36 | 3835 | 645 | 14520 |
| Prepare maps | 3107.3 | 4.27 | 4904 | 2145 | 234400 |
| Prepare proofs | 7413.4 | 8.60 | 6342 | 2827 | 282528 |
| Direct goal | 11010.4 | 12.21 | 6348 | 4775 | 458408 |
| Reuse for goal | 472.2 | 1.65 | 3947 | 702 | 17752 |
| Direct exchanged | 11055.5 | 12.26 | 6348 | 4717 | 458280 |
| Reuse for exchanged | 391.2 | 1.53 | 3929 | 644 | 17296 |
| Prepare changed proofs | 7412.3 | 8.64 | 6355 | 2856 | 281176 |
| Reuse maps with changed proofs | 467.2 | 1.65 | 3948 | 728 | 17760 |

The theory, maps and proofs are 298, 522 and 791 bytes respectively.
The change selects `alternate` in place of `flipped`. Generated source
sizes include absolute paths. The whole-file control uses the same
literal theory rows with the direct proof of row equality from #940.
The larger pair uses the line witnesses in both modes.

Including preparation, one goal took 14.52 seconds elapsed against
12.21 direct. Two requests took 16.05 against 24.47. The summed
checking times for two were about 11.38 against 22.07 seconds.
The first request alone was close in checking time (10.99 against
11.01 seconds). Preparation still determines the peak memory requirement.
The experiment supports reuse across these two requests. It does
not establish a general threshold or justify a persistent cache.
The [character comparison](characters.md) measures a different
construction of the same prepared evidence on small edits.
