# Development and verification

Start with the [command table](../README.md#build-and-audit) to select checks.
Run commands from the repository root.

## Development environment

For a new checkout, follow the [installation guide](installation.md).

`flake.nix` declares the supporting tools, and `flake.lock` pins their Nixpkgs
revision. The shell provides elan, Python, Node.js, Git, gh, curl, direnv and ripgrep.
Elan selects and downloads Lean (including Lake) from `lean-toolchain` on first
use; Lake resolves library revisions from `lake-manifest.json`. Initial setup
and cache downloads require network access.

For agent commands without an interactive shell, use `direnv exec . <command>`
after allowing the directory, or `nix develop --command <command>`.
Add additional project tools to the shell's `packages` list. Tools from the
existing Nixpkgs input share its lock; update that pin intentionally with
`nix flake update nixpkgs`. Check in `flake.nix` and `flake.lock` together.
Validate tooling changes with `nix flake check` and, for example,
`nix develop --command lean --version`.

## Build and audit

Lean is pinned in [lean-toolchain](../lean-toolchain), the Mathlib requirement in
[lakefile.toml](../lakefile.toml), and resolved dependency revisions in
[lake-manifest.json](../lake-manifest.json).

For long Lean or Lake commands use [diagnostic capture](diagnostics.md#capturing-lean-diagnostics).
For `check.sh` and `check-candidate.py` follow [managed logging](diagnostics.md#managed-validation).

```sh
lake exe cache get
./check.sh
```

The first command obtains the pinned dependencies and their compiled cache.
For a short feedback loop, use `./check.sh --quick` while editing. It checks
the construction routes and declaration spellings with Python alone. Add
`--since REV` for [optional Git review hints](constructions.md#maintenance-and-review).
Run `./check.sh --tooling` for the quick check and the offline infrastructure
suites. Both modes stop at the first failing command, leave verification
records alone and exclude compilation and proof auditing. They take no build
or candidate options. See the [suite inventory](regression-suites.md) for
additional checks to select by affected behavior.

`./check.sh` is the routine acceptance command. Incremental, clean and fresh
builds also run the construction check before compilation. A failed check
invalidates an old receipt just like any failed build after preflight begins.
Receipt verification alone retains its existing behavior.

For focused development, use `lake build Applications.Interaction.Measurement`
(or another module target). A bare `lake build` builds the configured library
and audit, but does not replace `./check.sh`'s source-policy and coverage checks.

Integrated builds cover root Lean modules and `SquareKit/`, `Applications/`, and
`Examples/`; archived sources and isolated `experiments/` require their own
[validation](experiments.md). Generated `.olean`, `.ilean`, `.lake`, and cache files are not source
artifacts. The command reports build, audit, and total elapsed times.

For committed acceptance use [candidate verification](candidate-verification.md).
See [proof audit details](proof-audit.md) for coverage, integrity checks and benchmarking.

## Build modes

Choose the mode by the effective inputs that changed. Apply it during
[candidate verification](candidate-verification.md) and select the relevant
[regression suites](regression-suites.md#verification-and-specialized-tests).

| Change | Acceptance |
|---|---|
| Library definitions or proofs | Guarded incremental build and exhaustive audit. |
| Audit implementation only | Guarded incremental build and exhaustive audit, plus audit rejection and exhaustive-root regression suites. Record that compiler, dependency, scheduling and integrity inputs are unchanged. |
| Diagnostic severity only, using trace-independent Lake arguments | Guarded incremental build and exhaustive audit, plus real compiler tests for the diagnostic and warm-reuse tests. Record that artifact semantics and all other verification inputs are unchanged. |
| Compiler, other Lake configuration or dependency pins | Clean Lake rebuild and exhaustive audit; validate any affected adapters. |
| Retained-build lifecycle only, with compiler commands, dependency scheduling, source-policy and integrity checks unchanged | Clean Lake acceptance followed by incremental reuse, plus public-command regressions covering clean, incremental and reference modes. |
| Scheduler, source-policy or output-integrity implementation; uncertain compilation boundary; suspected stale artifacts | Independent `--fresh` reference check and applicable public-command regressions. |

For auxiliary tooling changes, identify the effective verification inputs: if
compiler, dependency, scheduling, source-policy, integrity and audit inputs are
unchanged, test the changed executable behavior on real fixtures without a
full-library cold rebuild. Record that input comparison with the evidence. If
the boundary is uncertain, use fresh validation. This applies to orchestration
wrappers. For changes to the verifier itself use the corresponding row above.

`--clean` removes only this checkout's `.lake/build` after source, coverage,
configuration and version preflight, then runs the guarded Lake build and audit.
It disables artifact-cache restoration and writes, so prior project outputs
cannot satisfy the build. Lake produces normal outputs and traces for subsequent
incremental reuse. Dependency caches and other `.lake` state remain in place.
Symlinked `.lake` or `.lake/build` roots are refused. Keep the checkout exclusively
owned while cleaning or building. A failed build can leave partial compilation
outputs for recovery, but never a successful candidate receipt.

Use `--fresh` for independent direct Lean compilation
in an empty temporary output directory, followed by the exhaustive audit. It
bypasses Lake's project build decisions and does not create Lake traces. Copying
its outputs into Lake's cache would not establish valid reuse. Use `--clean`
when a rebuild should warm the incremental cache.

The [fresh verification workflow](../.github/workflows/fresh-verification.yml)
also runs weekly on the default branch and supports manual dispatch once pushed
to GitHub with Actions enabled. Fresh mode recompiles every project module into
a private temporary directory, audits those outputs, and removes the directory.
It reuses external dependency caches but neither reuses project artifacts nor
populates Lake's incremental cache. By default, `--fresh` allows one compiler per
available logical CPU. Use `--fresh --jobs N` to limit memory use or
`--fresh --jobs 1` for serial compilation. The weekly workflow sets `--jobs 4`.

All modes discard caller `LEAN_PATH` and verify the compiler version against
`lean-toolchain`. Incremental and clean modes use Lake's configured import paths and
compiler. Fresh mode uses only its new project outputs and dependency paths resolved by Lake;
it also supports `LEAN=/absolute/path/to/lean`. `--jobs` and `LEAN` overrides are
rejected outside fresh mode rather than silently ignored. Clean and incremental
builds use Lake's scheduler; `--clean` and `--fresh` are mutually exclusive.

Keep sources, dependencies, and configuration stable during a check. Use an
isolated checkout when other agents may edit them, and do not share writable
project build directories across active checkouts. Routine acceptance trusts
Lake's input tracking and local artifacts; it is not a certificate against
artifact tampering or undeclared external inputs. Periodic fresh builds provide
an independent check of project cache state. Future verified reuse is tracked
in [#222](https://github.com/VladimirMarko/conaled/issues/222).

For guard diagnostics, automatic recovery, and failures requiring investigation,
follow the [Lake integrity incident runbook](agents/lake-integrity-incidents.md).
While the temporary tracker is open, record unexpected incidents in [#272](https://github.com/VladimirMarko/conaled/issues/272);
normal cold-build invalidations need no report. The tracker defines how to alert
the owner when an already investigated failure recurs, including sub-agent relay.

## Foundation only

The original dependency-free foundation remains available:

```sh
./check-foundation.sh
```

It checks the six original root modules using Lean alone. That smaller command
does not validate the rest of the monorepo.
