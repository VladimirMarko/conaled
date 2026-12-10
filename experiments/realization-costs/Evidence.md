# Evidence and reproduction index

[Decision.md](Decision.md) is the current decision report.
[Results.md](Results.md) is the retained pre-v2 preparation/short-run account.
Protocol v1, Protocol v2 and Compile-profile.md are frozen historical protocols;
the owner-approved amended #795 limits current completion requirements.

The task record is `/tmp/conaled-opencode-remainder-20261208/795`. Root owns
durable retention and preserves that path as a symlink when moving the record.
Large native artifacts/raw samples are external evidence, not source commits.

| Evidence | Record paths |
|---|---|
| Current full issue and original requirements | `requirements.md`, `requirements-wrapup-receipt.json`, `issue-wrapup-20261208.json`; retained `requirements-original.md`, `issue.json`, `issue-revised-20261208.json` |
| Final incorporation and receipt lineage | `scope-wrapup.json`, `wrapup-scope-baseline.json`, `wrapup-incorporated-baseline.json`, `wrapup-candidate-capture-812.json`, `wrapup-input-check-812.json`; prior `wrapup-candidate-capture.json` and `final-candidate-capture.json` retained |
| Focused guarded validation | `wrapup-focused-validation.py`, `wrapup-focused-guard.json`, `wrapup-focused-guard.log`; original preflight refusal retained in `final-focused-guard.json` |
| Successful baselines and measured candidate | `baseline.json`, `incorporated-baseline-v2.json`, `expanded-baseline.json`, `runtime-v2-candidate.json`, `runtime-v2-identity-check.json` |
| Frozen v2 executable/input manifests | `prepared-v4/`, including source/artifact manifests, native commands and harness binding |
| Original short samples | `prepared-v3/`, `short-results.md`, `short-summary.json` |
| Completed representation segment | `runtime-v2-representations/`, `representation-results-v2.{md,json}` |
| Selection results and failures | `runtime-v2-selection-small/`, `runtime-v2-selection-large/`, their result reports and logs |
| Partial full-sort reuse, all attempts preserved | `runtime-v2-reuse/`, `reuse-partial-results.md`, `reuse-partial-analysis.json`; STOP.json records the interrupted window |
| Formal/execution preparation | `resumed-proof-2/` (132 safe declarations), `native-v4-checks.log` (164 checks), `resumed-replays/`, `modeled-counts-v4/` |
| Checked compile fixtures and artifact sizes | `compile-probes-v3/`, especially `fixtures.json`, `audits.json`, `native-checks.json`; earlier failed attempts in v1/v2 fixture directories |
| Actual emitted/native paths | `resumed-codegen-inputs.json`, `resumed-codegen-bodies.txt`, `resumed-codegen-notes.md`, `native-inspection-v4/`; earlier composition/codegen records |
| Supplemental maintenance proof | [Packaged source](MaintenanceBudget.lean), byte-identical to record `MaintenanceBudget.lean`; `maintenance-budget-check-6/` (17 safe declarations), attempts 1–5 and `794-maintenance-assessment.md` |
| Independent accepted author evidence | Root's #794 published commit `8a4db0a8ed79e5021c9dc9d628b83729fd300698`; retained handoff/evaluation/paired reports under the sibling `794` record |
| Thermal chronology and disposition | `thermal-recovery-20261208/{Recovery.md,Plan.md,recovery.json,guard-sample-summary.json}`; root's `thermal-recovery/` includes current-boot hardware evidence |
| Original uncompleted schedule | `ready-commands.md`, `remaining-segments.md`; historical commands are not a current grant |

## Identity boundaries

Original v1 short measurements used candidate
`5ba2e9566f055472101fb3857945bbb29b92886d`; subsequent maintenance snapshot
`4a5d0de926446c052824f3b3b1fbce7e00b7b455` retained identical emitted Trial C.
The original short binary SHA256 is
`753da24ef429b076d2e269a18e63e9ce82a0928a98c0e8d4e3759a2d775fc6b9`.

All v2 timing used candidate `4ebd924230f67427b6380e44e60e746c958c02ad`,
based on `0801dd2d44cca226a67ffd3d84098dc719f13364`. Native binary SHA256:
`f9d6dc893ef6722bac132237e6073d8eada5db8c6cca1fe1fe6135cfad8c9fd6`.
Accepted #808 is included in that base. Later #793/#794 publication is not
retroactively the timing identity. Final integration must document correspondence.

The final documentation incorporation base is
`270f675815e17c5aabcc2f9e543ae9ef67848b88`, including #811's accepted guidance.
Its seven documentation changes do not change measured inputs. The wrap-up
receipt extends the previous 17-file task scope with seven status/link updates;
the prior candidate and all measured identities remain in the receipt lineage.

To reproduce historical runs, use the exact measured snapshot and its frozen
protocol/receipt, not the final report checkout relabeled as that snapshot.
`run.py prepare` creates private native artifacts; `check.py` checks complete
outputs without collecting application timing. `probes.py` and `compile.py
prepare` produce/check separate fixtures. Preserve their commands/manifests.
Preparation is not application runtime.

`secondary.py run` requires an explicit window identifier and exact candidate
receipt. It records actual clocks/process context and supports bounded resume.
Do not resume the interrupted reuse directory: its STOP record and revoked
grant require explicit reconciliation. Under revised acceptance, completing the
abandoned broad matrix is unnecessary. No timing command is currently authorized.

## Validation boundary

Existing receipts retain the earlier exact isolated formal/execution checks.
[#795's publication receipt](https://github.com/VladimirMarko/conaled/issues/795#issuecomment-7527640944)
records final exact-candidate validation, the integrated build/exhaustive axiom
audit, both passing independent reviews and source/artifact correspondence.
Publication at `251b0bab` closed the owner-approved narrowed scope; interrupted
and unstarted measurements remain incomplete.
