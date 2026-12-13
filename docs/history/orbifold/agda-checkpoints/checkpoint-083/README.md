# Myers checkpoint 083 consumer update

For current mathematical work use the [curated reference](../../../myers/README.md).
For the exact historical input below, run this from a checkout with the
recorded commit in its history, then verify the original hash.

```sh
git show 67c12c1985cb32fdac410eca7bbb0ac9068f0b40:docs/history/orbifold/agda-checkpoints/checkpoint-083/myers-orbifolds-agda-checkpoint-083.tar.gz > /tmp/myers-orbifolds-agda-checkpoint-083.tar.gz
```

The owner supplied this checkpoint on 2026-11-08. The archive and accompanying
[chat response](myers-orbifolds-agda-checkpoint-083-chat-response.md) are preserved
byte-for-byte. The [archive](https://github.com/VladimirMarko/conaled/blob/67c12c1985cb32fdac410eca7bbb0ac9068f0b40/docs/history/orbifold/agda-checkpoints/checkpoint-083/myers-orbifolds-agda-checkpoint-083.tar.gz) contains
`myers-agda-checkpoint/`; its paths and continuation instructions describe the
external Agda project, not instructions for conaled agents.

[inspection.json](inspection.json) records the supplied file hashes and local
archive checks. All 2,343 payload hashes match the manifest, with no extra payload
files. Members are regular files or directories, without traversal, duplicate
names, or links. We did not replay the Agda compiler for checkpoint 083. Its
retained checking receipts are external evidence, distinct from the independent
ordinary replay performed for checkpoint 080.

After extraction, begin with `formalization/CHECKPOINT-083.md`. The source review
of conaled remains `formalization/research/semantics/CONALED-REUSE-080.md`, inspecting
revision `5867d02ecfc290b7a3b7505cc94acbb98f4f49ff`. New sheaf constructions and their
boundaries are recorded in `SHEAF-ADJUNCTION-083.md`, `SHEAF-OBSTRUCTION-083.md`,
and `SHEAF-TRANSFER-083.json` in that same semantics directory.

The [current conaled assessment](../../../../research/myers-checkpoint-083-assessment.md)
compares the recommendations with merged revision
`3c24a1cea327036be137313a6beb326a27354ec5`. The external project owns its Myers
model investigation. This archive is outside the integrated Lean build and does
not establish a joint smooth/higher model, a translation to Lean, or compliance
with conaled's library standards.
