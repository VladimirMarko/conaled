# Verifying a Lean candidate

Run from the repository root in the [development shell](development.md#development-environment).
For a check already in progress, [inspect its status](#check-status) first.
For a new check, choose the [build mode](development.md#build-modes) and follow
[managed logging](diagnostics.md#managed-validation). Run the commands directly
with both streams redirected to a unique private log per invocation.

## Validate and verify

Replace `SHA` with the same immutable commit ID throughout. Add any build
flags only to the first command. Run the second immediately before acceptance.

```sh
python3 scripts/check-candidate.py SHA
python3 scripts/check-candidate.py SHA --verify
```

The command resolves the revision once and keeps the caller's branch, index and
edits intact. It owns one detached worktree under the repository's common Git
directory, at `conaled/acceptance`, and retains that worktree's private Lake
outputs across commits. An exclusive lock serializes its users. The candidate's
tracked `.envrc` selects the development environment; the caller must already
have the pinned dependency cache in `.lake/packages`. Only that dependency cache
is shared. Keep it stable during checks, as with other isolated worktrees.
The command prints the workspace and resolved candidate for the review record.

`--verify` checks the existing candidate without switching commits. `--clean`
forwards a clean Lake rebuild that retains reusable outputs. `--fresh`
(and optional `--jobs N`) forwards the independent reference mode described in [build modes](development.md#build-modes).
The wrapper delegates validation and receipt handling to the candidate's
`check.sh`; it adds no artifact cache or provenance guarantee. Direct invocation
of `./check.sh --candidate SHA` and `./check.sh --verify-candidate SHA` remains
available in an independently managed, clean isolated checkout.

## Check status

Check on the host and clone that started the run. If the workspace is busy,
coordinate with its owner and [wait](agents/implementation-iteration.md#waiting-and-delegation).

Read the last operational observation without starting a check:

```sh
python3 scripts/check-candidate.py --status
```

The JSON reports the candidate, phase, elapsed seconds and outcome. The workspace
lock distinguishes an active process from an abandoned observation. Outcomes
include `not-started`, `running`, `passed`, `failed`, `interrupted` and `unknown`.
Missing or malformed records and unresolved crashes report uncertainty. A live
observation may change immediately after it is read. `passed` describes the last
reported command result; use `--verify` to check the acceptance receipt.

## Interruption and recovery

The managed worktree is reserved for this command. Edits, an unowned existing
path, or an interrupted run cause refusal rather than automatic cleanup. On
confirmed interruption, inspect `conaled/acceptance-running.json` in the common Git
directory, stop any surviving verifier/compiler processes from that run, and preserve useful
logs or edits. Once no process can write there, remove the marker and rerun
validation. Follow the [integrity incident runbook](agents/lake-integrity-incidents.md) if artifact state is suspect.

On SIGINT or SIGTERM, the wrapper asks its verifier process group to stop, then
escalates to SIGKILL after two seconds. It removes a check's success receipt and
retains the interruption marker for inspection. SIGKILL cannot run cleanup; the
child retains the workspace lock until it exits. Processes that deliberately
leave the owned process group are outside this cleanup contract. Confirm that
all owned processes have stopped before resolving an interruption marker.

## Retire the workspace

To retire the workspace, first resolve any interrupted run and preserve edits,
then use `git worktree remove` on the printed path and remove
`conaled/acceptance-owner.json`. Its next invocation creates a new cold workspace.

## Receipt and checkout requirements

The underlying `./check.sh --candidate` command requires a clean Git checkout, including the index and
nonignored untracked files, and requires all integrated Lean sources to be
tracked. Dependency checkouts must be clean and match the Git revisions in
`lake-manifest.json`. It checks these conditions before compilation and again
after the audit, then atomically writes `.lake/verification.json` with the
resolved commit, dependency revisions, compiler version, mode, and completion
time. The record distinguishes `incremental`, `clean` and `fresh` modes. Combine
`--candidate SHA` with the selected build mode when rebuilding is needed.

`--verify-candidate` checks that the success record still matches the current
candidate, dependencies, and compiler without compiling or rerunning the audit.
Use it immediately before accepting the recorded candidate. It uses the mode
in the record; omit `--clean`, `--fresh` and `--jobs`. Starting any new validation removes
the previous record, and only successful candidate validation writes a new one.
Ordinary `./check.sh` remains available for uncommitted development work and
does not produce a candidate success record. Other required tests and reviews
need their own evidence; this record covers only this verification command.

This is bookkeeping for trusted local checkouts, not a certificate of artifact
integrity or an immutable input snapshot. Before/after checks cannot detect
changes made and restored during the run, ignored external inputs, or hostile
Git metadata. Keep the isolated checkout stable throughout validation and
acceptance. Candidate records currently support Git-pinned Lake dependencies.
