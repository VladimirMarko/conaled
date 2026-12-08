# Independent caller replay

These ten Lean files are the independent author's original final sources,
incorporated byte-for-byte. `check.py` pins their SHA-256 hashes and replays them
against the current frontend:

```sh
direnv exec . python3 experiments/observation-frontend/independent-caller/check.py NEW_ARTIFACT_DIR
```

The two `*Stronger.lean` files intentionally fail. The remaining files check
whole-function equalities and execute the baseline and candidate observations.
The audit checks 116 trial declarations and their transitive axiom dependencies.
The replay records the current and frozen frontend hashes and whether they are
byte-identical. The source-policy correction switches partial-definition
detection to Lean's existing `ConstantInfo.isPartial` API; it changes the
implementation bytes while preserving the public declaration contract.
The subsequent STA-001 correction also inspects available opaque dependencies
for admission and reports unavailable dependency metadata; normalization still
respects opaque bodies. Original caller sources and trial attempts are unchanged.

## Original trial, 2026-12-08

The author used frozen interface snapshot
`6c4915ba60ab3de2b8ee1fdf9ad2bcbed8c0237c`, OpenCode and the requested GPT-6 Astra
medium/OpenAI API configuration. The author reported no implementer assistance,
human help, subagents or interface changes. Effort and transport were not
independently inspected.

The shared mathematical provider, consumer and composition modules were written
before the author read the frontend instructions. Both routes used those same
unchanged contracts.

| Held-out contract | Baseline | Frozen candidate |
|---|---|---|
| Nested record projection and captured closure | Direct and staged realizations | First attempt: `27`, `9` |
| Dependent payload value and tag | Direct and staged realizations | First attempt: `(0,16)` |
| Cross-module named composition | Retained direct program and staged composition | First attempt: `27`, `11` |
| Demand the unavailable dependent index | Rejected | Missing capability; rejected |

The baseline needed explicit `Realization` fields, a local `macro_inline` stage,
manually repeated arithmetic bodies, erased recovery proofs, and two indexed
realizations. Direct `Indexed.horizontal` did not compile with the mathematical
square; the author supplied a retained executable composition and its equality.
The baseline's six final realizations had six correctness fields, six recovery
theorems and six complete-source connection theorems.

The candidate needed one typed `observation` declaration per positive task.
No provider rule, unfolding list, extraction proof or duplicate executable body
guided lowering. Each candidate also states the two mathematical connection
theorems requested by the trial; they do not guide extraction.

Original attempts 003–004 failed on baseline compilation/recovery proofs; 005
passed. Attempt 006's stronger baseline had both proof and compiler failures;
007 isolated the compiler rejection. Candidate attempts 009–011 each passed
first time; 012 rejected the stronger observer. Audit attempt 013 needed a
counter type annotation; 014 audited 116 declarations. These failures are
retained in the original evidence, not silently counted as successful attempts.

Root retains the original report, evidence index, timestamped source snapshots,
commands and logs under
`/tmp/conaled-opencode-remainder-20261208/793/caller/`.
The replay adds evidence; it does not replace that author record. Partial
wall-clock intervals in the original report exclude initial reads and reporting.
Baseline-first ordering also gave the author knowledge before the candidate
phase. This small ordered trial establishes neither a general productivity
ranking nor independent Standards/Spec acceptance.

Original retained report SHA-256:
`a258bb0541bf24a609df640595d7abb0b72300412419841822bddb4b91f4ba2e`.
Original evidence-index SHA-256:
`ec908d6eab627fdee031f4e3e3e91c0f0efbd74a6cfc71ac8386bda5608db62f`.
These identify the received record; the portable replay does not require its
machine-specific directory.
