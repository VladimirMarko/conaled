# Lean diagnostics

Run commands from the repository root in the [development shell](development.md#development-environment).

## Managed validation

Run managed validation (`check-candidate.py`, `check.sh`) and tools with
independent sessions directly, without `diagnostics.py`. Redirect both streams
to a unique private file, preserve the exit status, inspect failures and
integrity messages, and use the [warning summary](#warning-summaries). Follow the command's
own recovery procedure after interruption. Log review reads files into memory. For very large outputs
use direct redirection and inspect ranges locally.
See [candidate recovery](candidate-verification.md#interruption-and-recovery)
for the managed workspace.

## Capturing Lean diagnostics

For long, noninteractive development commands such as lean and lake build, use a
private log and a short report. Run inside the development shell.

```sh
logs="$(git rev-parse --git-common-dir)/conaled/logs"
sha="$(git rev-parse HEAD)"
python3 scripts/diagnostics.py run "$logs" --candidate "$sha" -- lake build Examples.MappedAggregate
python3 scripts/diagnostics.py read "$log" --lines 10:30
python3 scripts/diagnostics.py read "$log"
```

Set `log` to the absolute output.log path printed by the first command.
Use an explicit working-copy label for uncommitted development. The label
is supplied by the caller. For acceptance, retain the verifier's actual
candidate and verification record as usual. The report alone cannot establish
candidate identity or verification. Leave machine-consumed stdout such as
snapshot receipts on its existing path.

Each run creates a separate private subdirectory. Share its path with both
reviewers. Keep it through validation, review and handoff, then remove that
run directory when evidence is no longer needed. Treat logs as sensitive.
The JSON report beside the merged stdout and stderr records command wall
seconds, byte count, digest, status, warning counts, selected line numbers,
bounded excerpts around errors and the tail. `no_diagnostic` means no
recognized error header. Rebuild and output mismatch counts and their first
line numbers are independent of the preview limit. Search the saved log for
`Integrity guard:` and follow the [incident procedure](agents/lake-integrity-incidents.md)
for unexpected invalidations even on success. On a failure with unfamiliar output or incomplete
context inspect the full log. `read` checks its digest and returns exact bytes
for the whole log or an inclusive one-based line range. Missing or invalid
evidence requires investigation. A digest cannot authenticate a replaced pair.

The wrapper preserves ordinary exit codes, reports signal exits as 128 plus
the signal number and uses 124 for an optional `--timeout SECONDS` before
`--`. Use finite commands whose children stay in the same process group
and finish with them. Standard input is closed to the command. Interrupt,
termination and timeout signal the group and allow half a second for cleanup
before forced shutdown. A forced kill of the wrapper itself can leave writers.
A wrapper error or absent report supplies no successful check.

## Warning summaries

Summarize a saved Lean or Lake build log, optionally comparing another log:

```sh
python3 scripts/summarize-warnings.py build.log
python3 scripts/summarize-warnings.py build.log --baseline earlier.log
```

The JSON groups warning occurrences by module and category, retaining unrecognized
messages as `other` and unlocated warnings under `<unknown>`. Comparisons report
count changes, not newly identified diagnostics. Compare logs with equivalent
coverage and output format: replayed cached warnings and repeated build attempts
can change counts without changing source warnings. This command is offline and
does not affect acceptance.

## Verification tooling

The process fixtures and structured status observations are reusable boundaries
for the [native tooling work](https://github.com/VladimirMarko/conaled/issues/591).
A verified controller still needs adapter tests: proofs about observations and
actions do not establish that an operating-system adapter implements them.
These helpers add no scheduler or artifact-evidence cache. Composition of verified
per-artifact audit evidence remains owned by
[#43](https://github.com/VladimirMarko/conaled/issues/43) and
[#222](https://github.com/VladimirMarko/conaled/issues/222).
