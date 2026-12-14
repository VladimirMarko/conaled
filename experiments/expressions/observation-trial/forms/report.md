# Expression author assessment for #974

Keep the existing expressions for changes expressible by the available queue operations. Keep Lean for the independent specification, all-input check and exact history theorem. I found no need for a new export or new syntax here. I would defer migration and any larger library decision.

## What carried over

On baseline b4266afd026bb4c645407ed81a58d3c2d68d940c the entire change was to select the existing `pop` and replace two update bodies. Both witnesses and all 17 lines of `respect` stayed byte-identical. No helper declarations. In practice I adapted `Expanded.forms`'s `allGenerated`, `hide` and `visible` to arbitrary relations. Return applies continuation agreement, each event applies it after its own closure premise, failure uses reflexivity at z, choice uses `branch` and sequencing uses `compose`. The proof never inspects either update.

I inspected the printed definitions and theorem. The checker accepted the exact quantifier order in `Contract.lean` including arbitrary answer type, failure, join, generated program, relation and both closure assumptions. `Submitted.lean` checks the specialization via `exact_runs` as well as both witness properties. The two histories from the exposed demo can both return red. Hiding maps [red, blue] and [blue] to [blue]. Practice maps them to [blue, red] and [red]. The change maps them to [red, red, blue] and [red, blue].

The command order matters. `Examples/QueueLibrary.lean` defines `reference` by the list instance. `Applications/Sequences/AbstractFIFO.lean`'s `run` executes the head first, so the first edit list computes tail followed by appending red, even on empty. The second appends red then blue. Practice follows from `Bridge.push_eq`. This source inspection is separate from the coordinator's reference checks and audit, which I have not seen. The witnesses alone would also pass with private append alone since their only private event starts from empty.

## Limits and next test

The held-out operations already fit a fixed list of commands. The generic proof pattern, demo, reader, checker and exact observation bridge were supplied. This demonstrates editing an observation under that scaffolding. It tells us little about inventing new proof structures or encoding observations that inspect a bit. Lean can independently express list operations and discharge the semantic bridge even when expression vocabulary is limited. The reader remains trusted for source interpretation. Its generated one-line proof produced two unused-binder diagnostics at columns 1249 and 1385. I have no comparative evidence about Lean author effort.

A small proposed test would keep the same contract and public update, changing private to append a copy of the oldest bit, defaulting to red on empty. Ask fresh authors to implement it under the frozen interfaces. Include incoming [blue] and [red] in the independent controls and retain the all-input check. This probes value dependence beyond fixed edits. I have not established whether the full reader library can express it.

## Record

UTC on 2026-12-14. Each suffix passed the supplied check once on its first attempt. No repairs or help. The two warnings concerned the unused agreement and relation witnesses in failure. The printed proof reported no axiom dependencies.

| Suffix | Lines / bytes | Setup and inspection | Editing | Combined check | Attempt |
| --- | --- | --- | --- | --- | --- |
| practice.forms | 22 / 1464 | 11:27:10–11:27:23 | until 11:27:37.409 | until 11:27:44.390 | attempt-rBuOgDFw |
| change.forms | 23 / 1522 | 11:28:59.193–11:29:02.361 | until 11:29:08.050 | until 11:29:15.144 | attempt-tk7dZFdX |

Initial reading of the brief and authority predates the first sample. Practice setup included guidance, baseline forms, contract, reader, checker and queue definitions. Change setup covered the released statement and pinned queue and FIFO code. Output review followed each check, through approximately 11:27:51 and 11:29:17. Separate translation, Lean and cold timings, model configuration, and resource telemetry unavailable to me. Normal checker limits. Shared examples and unrelated inherited coordination messages were visible. No other trial solutions, reference answer or prior change specification seen.
