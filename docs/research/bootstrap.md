# Recovering the first checked tool

Suppose every conaled executable, verifier installation, generated file,
project build, cache and acceptance receipt disappears. Keep a way to
reach a checked tool **without asking that tool to authorize its own
construction**. Preserve the independent observations and the means of
obtaining them through every change of implementation.

The [recovery command](../../experiments/bootstrap/recover.py) starts
with Python, a standalone Lean installation, upstream libraries and
retained source. It reconstructs the [measurement controller](../../Applications/Interaction/Measurement.lean)
and the [scoped stamp compiler](style-repair.md). The two are separate
clients. Passing the measurement cases does not authorize a compiler build.

## What has to survive?

The arrows describe prerequisites. The two branches after the tools
become available can be run independently.

```text
authenticated source revision and build instructions
  + host OS, filesystem, process and clock services
  + independently obtained Python and Lean installation
  + compatible builds of the upstream libraries
    ├─ conventional driver → new project objects → reference axiom scan
    │    ├─ controller + adapter → compare with direct child observations
    │    └─ compiler + editor → compare with literal and direct semantics
    └─ full checkout + Git, shell and Lake
         → conventional source checks and inventory → fresh project build
         → project audit → candidate evidence → eligible initial deployment
```

The lower branch describes today's repository verification path.
The upper branch is the smaller rehearsal. Neither branch needs a previous
conaled receipt. Both assume trustworthy upstream artifacts. An artifact
with a matching name or version can still be wrong.

The current installation route adds the following dependencies.

* Recover the exact revision, including [toolchain](../../lean-toolchain),
  [Lake configuration](../../lakefile.toml), [dependency lock](../../lake-manifest.json),
  experiments, adapters and reference cases. Archive a signed or otherwise
  independently identified copy and retain the means of verifying that
  identity. A Git object ID needs a trusted expected value.
* The [development shell](../../flake.nix) uses Nix and the
  [locked Nixpkgs revision](../../flake.lock) for elan, Python and other
  tools. Elan obtains Lean and Lake. Provisioning from scratch can require
  Git hosting, release downloads, Nix substitutes and Mathlib cache service.
  The drill used Lean 4.35.0 and Python 3.13.15 on x86-64 Linux.
* Lake resolves Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`
  and eight transitive packages. Keep sources at every manifest revision,
  package configuration and any build-time downloads. Reconstruct matching
  library objects and runtime support with the upstream toolchain if the
  cache vanishes. The drill reads prebuilt package directories. It does
  not test rebuilding the libraries from source or authenticate their bytes.
* With no network, retain a restorable platform-specific toolchain and
  dependency closure or an independently tested source build chain. Include
  Python's standard library, shared libraries and the executables used by
  build hooks. Losing Lean itself requires an upstream distribution or
  a separate bootstrap including its stage-zero sources, native build
  tools and trust review. A version pin alone cannot supply those bytes.

## Replay without project outputs

After [provisioning upstream dependencies](../installation.md), run from
the checkout in the development shell.

```sh
python3 -I experiments/bootstrap/test.py "$(lean --print-prefix)/bin/lean" .lake/packages
```

The shell lookup locates the actual compiler once. On a recovery host
supply the absolute path to the standalone Lean binary and a directory of
upstream package builds. The [test](../../experiments/bootstrap/test.py)
copies only enumerated sources and instructions into temporary storage.
To keep the results, run the driver directly from a trusted source tree
with an unused destination under a private directory.

```sh
parent=$(mktemp -d)
python3 -I experiments/bootstrap/recover.py "$(lean --print-prefix)/bin/lean" \
  .lake/packages "$parent/rebuilt"
```

Both commands use [the ordered module list](../../experiments/bootstrap/modules.txt).
The first three modules suffice for the controller. The remainder supply
the compiler, editor and their libraries. The Python driver invokes Lean
directly with the new directory and manifest package library directories
on its search path. It discards inherited Lean paths, checks the release
string and runs each compilation with `-EhasSorry`. No Lake project
outputs, generated project sources, verifier or receipts are staged.
Only the Python binary directory is on the child command search path.
Use a Python installation that provides `python3` there.

The driver prepends imports to the [reference scan](../../experiments/bootstrap/Reference.lean).
It checks module presence and walks the entire declaration table by module
origin, asking Lean for transitive axioms at every selected declaration.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
This small closure rejects any unsafe root. The scan found 2,218
declarations in 29 modules. It relies on Lean's module and axiom metadata.
It uses neither the optimized root enumeration nor a previously accepted
root list. The retained inventory sets the scope of the observation.

After this check the driver runs a fresh copy of the
[controlled child](../../experiments/measurement-attempt/child.py)
directly for each case. The child copies known bytes. Its expected
exit status is specified in advance. The driver then executes the
[actual adapter](../../experiments/measurement-attempt/Main.lean) with a
separate work directory. It compares the observed exit, bytes, completed
output, cleanup, publication, decision, process status and single launch
marker. Both direct runs wrote the whole output. The controller accepted
exit zero and rejected exit seven. The [pilot's limits](measurement-attempt-pilot.md)
still apply, including trusted OS observations and a controlled process.

The [compiler check](../../experiments/bootstrap/Stamps.lean) starts with
no saved rows. It compares literal observations with direct interpretation,
then compares fresh and repaired code and their executions. The scoped
blue trial yields blue then plain. Removing the binding for `x` fails.
Repairing the scope with a shadowing plain binding yields five plain marks.
The existing `repaired_execution` proof covers all histories and both styles.
These executions exercise the runtime on selected inputs.

The test withholds a source, changes the release pin, omits a required
import while offering an inherited project search path, and injects an
unused forbidden axiom into a copy. Each must fail at the corresponding
check. This is isolation of inputs for trusted code, without OS sandboxing.
An adversarial initializer, compromised dependency, concurrent mutation
or lying compiler is outside the threat model. The driver, reference
scan, test programs and IO adapters themselves are trusted experimental
sources outside the project proof audit.

## Which fallback should we keep?

Keep the conventional route while Lean is the independently obtainable
checker. The usual pinned Lean/Lake path can rebuild many more modules
with less manual ordering. This smaller direct invocation avoids a project
scheduler dependency and makes missing inputs visible. Its price is
maintaining the module list and restricting the first tool to sources
that the independent compiler can consume. Keep that restriction on the
recovery subset. Other components can depend on a bootstrapped compiler
or generator.

For a future self-hosted language, one alternative is a retained translation
of the smallest controller into a simple first-order instruction set with
an independent interpreter. For example, compile the four observation
tests into tag and integer comparisons, branches and a Boolean return.
Keep the observation encoding, target semantics, translation evidence,
interpreter sources and a conventional way to build and test the
interpreter. The process adapter must still supply the right observations.
This would constrain the bootstrap subset and its data layout. It could
remove Lean from emergency execution only if the recovery host has an
independent means of checking the translation or explicitly trusts an
authenticated prior check. A Boolean evaluator alone cannot recheck
new proofs.

While both routes work, regenerate the translation from an identified
source tree, compare with the retained bytes, and independently check a
source-to-target correctness certificate for those bytes. Exercise both
decisions with the real adapter. Publish a matched source, translation
and evidence bundle only after cold recovery succeeds. Require a fresh
bundle on any relevant change, including ABI and interpreter changes.
Keep the last recoverable generation until the new one passes. This
alternative is a proposal. No generated controller is needed by the
present rehearsal.

Two cycles deserve explicit checks. A generator built by the new compiler
cannot supply the sole input needed to build that compiler. Preserve a
reviewed translation or conventional source for the first stage. A cache
controller cannot justify importing its own unchecked executable by
approving its own receipt. Use the independent build and reference check
before switching to its decisions.

## Beyond the rehearsal

[`./check.sh --fresh`](../../scripts/check.py) runs the repository's
Python verifier and source inventory, Lean source inspection, coverage,
layout and version checks. Lake supplies the dependency environment.
The verifier substitutes empty temporary project output, schedules
direct Lean compilation of every inventoried module and runs the
[project audit](../../ProofAudit.lean). It exercises reconstruction
without prior project objects and bypasses incremental scheduling. It
still depends on the verifier, its inventory and audit implementation,
upstream outputs and working host tooling. The
[weekly workflow](../../.github/workflows/fresh-verification.yml)
provisions package caches first.

Run this smaller rehearsal alongside the weekly job and on changes to
the retained modules, pins, adapter or fallback. On this host it took
under a minute with dependencies available. For an upgrade, repeat on
both revisions from separate empty roots. Review any changed inventory,
proof roots, expected observations or ABI against the source contracts
before accepting a new reference. Preserve commands, revisions, package
and toolchain identities, outputs and failing controls independently of
the controller's receipts.

A full exercise needs a clean host, restoration from independently
identified archives with network access disabled, loss of dependency
objects, regeneration of all required sources, the complete verifier
and a useful end-to-end candidate build. Compare every required root and
decision to an independent reference before deploying a replacement.
Include a broken release and restoration of the previous working bundle.
Track full tooling recovery under [#591](https://github.com/VladimirMarko/conaled/issues/591),
verification refinement under [#43](https://github.com/VladimirMarko/conaled/issues/43)
and artifact provenance under [#222](https://github.com/VladimirMarko/conaled/issues/222).
