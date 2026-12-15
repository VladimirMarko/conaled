# Keeping examples in the proof audit

Use a named private theorem for a case whose dependencies should
remain visible to the [project axiom audit](../../ProofAudit.lean).
The proof is checked during the build and the declaration remains
available for the transitive audit. No public theorem name is needed.

## What changed

At [the measured revision](https://github.com/VladimirMarko/conaled/commit/e295adbf5828076154df92c0bf4e3645a6139e93)
the [diagnostic cases](../../Examples/StyleNameCases.lean) contributed
one theorem, `parsed`. The [restart cases](../../Examples/StyleRestartCases.lean)
contributed none. Both modules had compiled. We gave private names to
four diagnostic proofs and eight restart proofs, keeping their
statements and proof bodies unchanged. The resulting theorem counts
are five and eight.

In the diagnostic module these cases connect arbitrary edit histories
to the byte reference and check selection, shadowing and the collision
between two identical reach summaries. The restart module covers
arbitrary command histories, duplicate precedence, interruption,
stale directories, a same-stamp fork, dropping and rebuilding,
a mixed handoff and one short workload. The new names let a reader
distinguish these obligations from definitions in the audit inventory.

## Isolated control

From the repository root in the development shell, use the
[existing fixture runner](../../scripts/test-proof-audit.py). Each
call creates a temporary project with the real audit command and an
external module that declares `foreignClaim : True` as an axiom.
The production project never imports the fixture.

```sh
python3 - <<'PY'
from runpy import run_path

check = run_path("scripts/test-proof-audit.py")["check_case"]
check("kept-direct", "private theorem kept : True := True.intro\n", None)
check("anonymous-dependency", "example : True := foreignClaim\n", None)
check("kept-dependency", "private theorem kept : True := foreignClaim\n",
      "Forbidden transitive axioms in '_private.Applications.AuditProbe")
PY
```

All three fixture checks print `PASS`. In the first the direct proof
is accepted. In the second Lean elaborates the anonymous example,
but importing the module leaves no theorem for that example in the
audit inventory. The external axiom is outside the project inventory.
The audit follows dependencies from project declarations. In the third the fixture runner **expects rejection** of
the private theorem because the auditor follows its dependency into
the external module. This isolates the effect of retaining the proof.
It says nothing adverse about the actual proofs of the earlier cases.

The build checks the example at its source and imports. The audit
starts from the kernel-safe declarations in the chosen project
modules and collects their transitive axioms. Counts give an
inventory check. The `trace.ProofAudit.roots` diagnostic can confirm
individual names, as exercised by the
[root comparison](../../scripts/test-proof-audit-roots.py). Neither
operation decides whether the statement is the intended one. The
check still trusts the inventory, compiler and kernel, collector,
loaded artifacts and driver. An executable replay separately checks
specific outputs of the compiled workload. It cannot replace the
quantified history theorem.

## Where to look next

Prioritize controls that distinguish otherwise plausible claims.
At the measured revision the following counts come from lines
starting with `example ` and from the per-module audit totals.
The line count is a triage aid. It does not parse declarations or
determine which source cases own auxiliary declarations.

| Module | Example lines | Theorems in inventory | High-value check |
|---|---:|---:|---|
| [Handoff](../../Examples/StyleHandoffCases.lean) | 14 | 0 | The same interruption report can hide an append. The prepared job can finish in both cases, but only the unchanged journal can reuse its flags as they are. |
| [Bank](../../Examples/StyleBankCases.lean) | 12 | 1 | Restoring an earlier coherent image loses a later admission. |
| [Evolution](../../Examples/StyleEvolutionCases.lean) | 11 | 2 | One extra append invalidates an earlier compatibility check. |

Renaming all cases costs another statement review and adds roots
even for redundant reductions. First check which high-risk claims
already have an audited general theorem, then retain the controls
showing why its hypotheses matter. The same assessment applies when
a standalone experiment imports its own audit roots. This study
changes no verifier, acceptance threshold or allowed axiom.
