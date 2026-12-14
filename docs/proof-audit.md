# Proof audit details

The full check ends with a transitive axiom audit of integrated local kernel
declarations, including private definitions and generated proof auxiliaries.
Coverage, candidate checks and audit ownership share the filesystem inventory in
`scripts/project_sources.py`, including newly added root modules. Standalone audit
commands run from the project root and require Python to obtain that inventory;
an inventory failure stops the audit. `ProofAudit` itself is infrastructure.
The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Admissions, application-specific axioms, and native-evaluation axiom shortcuts
are rejected. See [ProofAudit.lean](../ProofAudit.lean) for the precise treatment
of logical declarations and compiler-generated runtime declarations.

The verification driver itself has no connected formal interaction semantics yet.
The [verification architecture plan](research/verification-architecture-plan.md)
describes the proposed use of library contracts, fallible external observations,
and an explicit bootstrap path.

## Compilation and coverage

The integrated command checks the source policy and
public-entrypoint coverage, builds every integrated module with stock Lake's
incremental dependency tracking, then executes `ProofAudit.lean`. The exhaustive
audit runs on every invocation, including when compilation is entirely cached.
Import discovery uses the pinned Lean header parser; the source-policy guard
uses Lean's lexer, literal and comment parsers. The preflight also rejects
imports after initial module documentation before compiling project modules.
Compilation remains the authority for complete syntax, including local syntax
extensions. Python retains scheduling, coverage graph checks and candidate
receipts, but does not parse Lean source. See the
[native-source implementation record](research/native-verification-source.md).

Project compilation and audit execution use `-EhasSorry` to reject emitted
admission diagnostics early. Lake receives this diagnostic policy through
`weakLeanArgs`, which does not invalidate existing compilation traces. Ordinary
linter warnings remain nonfatal. Source code can suppress a diagnostic, and
cached artifacts need not have been compiled with this flag; the exhaustive
transitive axiom audit remains the acceptance rule in both cases.

`set_option trace.ProofAudit.roots true in #audit_project_axioms` prints the
logical roots. The normal audit uses project module metadata to avoid scanning
unrelated dependency declarations, and Lean's cached transitive axiom summaries.
Formal refinement proofs for these checks are tracked separately in
[#43](https://github.com/VladimirMarko/conaled/issues/43).

## Output integrity

Successful builds remain in Lake's normal output directories for later reuse.
Lake owns incremental scheduling; this wrapper adds no persistent cache. Before
and after the incremental build, an output-integrity guard compares project
artifacts with the output hashes in their saved Lake traces. Missing or
inconsistent evidence causes invalidation before the build; a mismatch after
the build fails verification before the audit. Guarded builds disable Lake
artifact-cache restoration/writes and rehash inputs, while reusing existing
dependency build outputs. The guard uses the pinned Lake hash implementation.

The local output-integrity guard is a temporary mitigation for mixed project
artifacts, not the verified-reuse contract in #222. Agreement with a trace does
not prove that artifacts were compiled from the claimed inputs. Lake's hashes
are noncryptographic; this is not authentication against hostile substitution.
The guard does not prevent changes between checking and consumption or establish
external dependency-cache integrity. Direct `lake build` invocations and editor
consumers bypass it. Keep the stable-checkout discipline, exhaustive audit, and
periodic fresh verification; see the
[mitigation scope and limitations](research/lake-output-cache-mismatch.md#local-mitigation).

The guard supports the repository's standard TOML build layout and pinned trace
schema. Custom project build/source directories, a `lakefile.lean`, or explicitly
enabling the project's artifact cache are rejected. Unknown trace evidence
triggers rebuilding; if a new build still produces unsupported evidence,
verification fails. Toolchain or layout changes must update and test the adapter.

For unexpected results follow the [incident runbook](agents/lake-integrity-incidents.md).

## Audit performance

The audit reports milliseconds spent on inventory acquisition, root enumeration
and ownership, declaration sorting/counting, axiom collection, and summary
construction. `total` covers those phases. It excludes import/startup time,
elaboration of the audit implementation, delivery of queued diagnostic messages,
and any subsequent forbidden-axiom attribution on failure. The outer
`Proof audit: ...s` measurement covers the whole Lean subprocess.

Module membership uses a name set and per-module counters use an index, so
ownership and bookkeeping do not scan the module array for every declaration.
The audit still submits every logical root to Lean's public axiom collector.
The root regression suite compares both exact roots and per-module counts with
an independent exhaustive environment scan, including a scaled fixture.

Compare two audit implementations against the same existing project artifacts:

```sh
git show BASE_COMMIT:ProofAudit.lean > /tmp/ProofAudit-baseline.lean
python3 scripts/benchmark-proof-audit.py \
  --baseline /tmp/ProofAudit-baseline.lean \
  --repetitions 3 --output /tmp/audit-comparison.json
```

Run in the development shell after building the project. Keep the checkout and
dependency caches stable and serialize this benchmark with other heavy work.
The command compiles neither project imports nor a new artifact cache. It copies
both audit sources into temporary directories, alternates their execution order,
retains raw logs, compares complete semantic reports, and checks project artifact,
inventory and configuration fingerprints before and after. Each repetition also
measures an import-only process for the audit's current four imports. That probe
is a separate workload, not an exact subtraction of import cost from another run.
Phase timings are retained when the supplied implementation reports them.
The default refuses an import closure that does not cover the inventoried modules.
For a deliberately partial cached workload, pass `--allow-partial`; the console
and JSON identify incomplete coverage and the JSON lists missing modules. Such
results must be reported as partial-workload measurements.

These measurements do not establish artifact provenance or candidate acceptance.
Dependency-cache stability and absence of transient edits remain assumptions.
Use the normal acceptance checks for the candidate being delivered. Compositional
reuse of audit evidence is part of the
[verification plan](research/verification-architecture-plan.md#compositional-audit-evidence)
and [#591](https://github.com/VladimirMarko/conaled/issues/591).
