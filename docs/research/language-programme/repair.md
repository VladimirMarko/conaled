# Repair one proof choice and replay two clients

[Issue #981](https://github.com/VladimirMarko/conaled/issues/981)
asks what happens when an author edits a previously accepted
[shared book](assignments.md). Rename the target law `fixedBack` to
`fixedAgain`. Both interpretations still need a proof for `twiceBack`.
In the same map, the author deliberately used `flipped`, a reversal
of `flipBack`, to establish `spinBack`. The independent law
`alternate` has the desired orientation already.

| Action | Assignment rows replaced after the rename | Forward assumptions | Reverse assumptions |
|---|---:|---|---|
| Check the manual edit | 1 by hand | flipBack, stopped | fixedAgain, stopped |
| Repair | 1 by search | flipBack, stopped | fixedAgain, stopped |
| Regenerate both maps of forward | 2 by search | alternate, stopped | fixedAgain, stopped |

All three give the same execution grids. Regenerating the five
assignments in the focused path silently changes a dependency if the
author accepts just the resulting text. The [command](../../../scripts/Repair.lean)
prints a comparison on standard error. Use it before accepting a change.
The first client needs `twiceBack` certified even though its selected
goal uses only `spinBack` and `resting`. A third client uses a separate
assignment section. Add that client and the proposed repair fails
until the author updates that section too.

## Replay

From the repository root in the project shell run

```bash
lake build Examples.ProofProposals Examples.SharedReplay Examples.CharacterSource Examples.ReplayText
python3 scripts/test-repair.py
bash experiments/interpretations/repair/replay.sh
```

The [example](../../../experiments/interpretations/repair/replay.sh)
prints its temporary directory. Set `out` to that path. To inspect the
proposal and then ask about the other assignment, run

```bash
lake env lean --run scripts/Repair.lean repair "$out/base" "$out/draft" 8 \
  forward move goal test reverse move goal test > "$out/proposal"
lake env lean --run scripts/Repair.lean check "$out/base" "$out/proposal" 8 \
  forward move goal test third move goal test reverse move goal test
```

The second command should report two successes and an unknown
`fixedBack` in `third`. It exits with failure and prints no book.
Use fresh output paths. Shell redirection can truncate a file before
the command reads it.

## What is preserved

* The two inputs are complete files. Every named request must succeed
  on the baseline and result. Only requested paths undergo semantic
  checking. An unselected section can contain stale references.
* `check` makes no proposal. For `repair` and `regenerate` the first
  requested path must be an assembly with separate middle and target
  proof sections and two separate assignment sections. Either command
  can append helper steps and update assignments in these four parts.
  Existing derivation steps stay in place. Other clients can share parts.
* Repair keeps every assignment that checks in the edited book,
  including a valid choice deliberately changed by the author. Malformed
  proof steps or duplicate references can prevent search. Each missing
  or failing assignment gets the first [bounded proposal](proposals.md).
  The number bounds structural alignment. Search also tries reversals and
  a single join. A miss or rejection leaves existence open. Regeneration
  starts with empty assignments in the focus. Neither mode optimizes
  globally or searches for combinations that rescue other clients.
* The comparison numbers parsed rows from one on each side, skipping
  blank lines. It prints the selected source, middle and target leaves
  in order and the immediate premise names for every assignment. A
  change to the statement under an unchanged name requires reading the
  input diff. Identical names alone do not imply identical assumptions.
  Every token starting with `auto` in either input is reserved before
  regeneration, even in an unselected section. This prevents a fresh
  helper from making another client's stale reference work by accident.
  A duplicate name in a selected stage is an error. The two stages
  retain their separate namespaces.
* A successful output preserves the spelling of rows matched by the
  diff and reparses to the checked rows. Review the whole file when
  moving repeated rows. The comparison is advisory. For acceptance,
  the example includes the manual and repaired files separately,
  proves equality of the current strings, shares one [inline
  proof](input-cost.md) of the rows and checks both complete
  `Shared.Evidence` claims. This binds the accepted input, including
  unused sections. It certifies neither the edit history nor the
  search algorithm. An extra final newline breaks the agreement.

## What else changed

The [regressions](../../../scripts/test-repair.py) change the image
of `step` from `spin` to `back`. Repair changes the first map and
keeps the reversal even when neither selected goal uses it. A shared
image edit instead changes the proof of `spinBack` itself. Renaming
`stopped` affects both selected goals. Renaming the unused alternative
leaves both intact. When `auto0` is taken and the ready-made alternative
is absent, search introduces `reverse auto1 flipBack`. Reusing
`auto0` for that step fails.

## Costs

One local run after building imports, fresh processes including
startup, with a 163-line input (1,880 bytes before editing, 1,882
after repair) took 1.62 s for manual check, 1.63 s for repair and
1.63 s for regeneration. These include both baseline and resulting
requests. In the earlier two-generator replay, emitting the two claims took 1.47 s, emitting the character
witness took 1.53 s and checking the combined 15,401-byte Lean module
with one worker took 3.06 s. This sample supports a smaller edit.
It cannot resolve a search speed advantage.

[The line witness and inferred application](../dependent-elaboration-cases.md#supplying-the-token-list-to-shared-replay-981)
hit different recursion limits in the earlier replay. In a trial comparing the modified
file directly against the character list, I stopped a stale replay
after 40 s. With the explicit manual reference, Lean can compare
two included strings first. The [new comparison](input-cost.md)
times stale input rejection. The current replay uses one generator,
retains the independent manual file and checks `manual_eq_file0`.
