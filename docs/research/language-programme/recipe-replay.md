# Which proof did the author select?

For [#920](https://github.com/VladimirMarko/conaled/issues/920), keep
`transport rotation l sample` for ordinary use. It already proves what
the author needs. Retain explicit choice data when the route matters.
Checking an exact implementation costs an additional independent
description of that implementation. This example gives no reason to
add a language primitive.

## Replay

From the repository root with the pinned toolchain, run

```sh
lake build Examples.CursorLayouts
lake env bash experiments/recipe-replay/replay.sh
```

The [driver](../../../experiments/recipe-replay/replay.sh) prints its
temporary directory. Inspect `Submitted.lean` for the editable suggestions
and `Check.log` for the elaborated original with implicit arguments.
Only the generation subprocess has the search directory on its Lean path.
The checker expects specific failures, so a successful run includes
diagnostics from rejected edits.

## Three kinds of evidence

[Request](../../../experiments/recipe-replay/Request.lean) fixes the
observation before search. After rotation of `[3,7,8,7]`, cast the
compiled cursor into the reference result's finite index type using
the size law. Recover the reference position in both physical layouts.
The input selects 2. Changing it to 0 gives the same list `[7,8,7,3]`
and the same value 7 under the cursor. The theorem `ambiguous` separates
the positions. The proof `computed` checks both layouts by reduction,
independently of the inventory. [Direct](../../../experiments/recipe-replay/Direct.lean)
uses the existing general [cursor theorem](cursor.md).

[Typed](../../../experiments/recipe-replay/Typed.lean) checks both
rules universally for the stated simulation, size, input and loading
premises. One applies `execute_selected`. The other uses `Fin.ext` on the
ordinal equality from `execute_related`. Both convert the simulation and
size proofs by proof irrelevance. A ticket stores the route and actual
semantic input. Changing either gives a different ticket. The resulting
proofs for the two routes at the same input are equal by reflexivity.
Proof equality alone therefore cannot certify the choice. The partial
application `pending original` still asks for `SizeLaw`. The typed caller
supplies `admissible`.

[Generate](../../../experiments/recipe-replay/Generate.lean) uses the
[earlier search](inference.md) at depth two. Both orders report
`position, simulation, size, loaded` and no missing evidence. Removing
the size rule leaves one visible hole in this inventory. The earlier
expanded cursor recipe used that law twice. Here both alternatives
consume it once. The selected text introduces `d := sample`, then uses
`execute_selected` with the inferred symmetric operations,
`symmetric_correct Nat`, `admissible`, `rotation` and `load_related l d`.
The typed and text routes share the observation. We make no claim that
a printer preserves arbitrary typed tickets.

[Check](../../../experiments/recipe-replay/Check.lean) compares the
stored theorem's universe parameters, type and body with the separately
written `pinned` theorem. Lean's `Expr.equal` includes binder names and
annotations. This deliberately strict test can reject harmless edits.

| Change | Elaboration | Exact comparison or independent law |
|---|---|---|
| Original | passes | matches |
| Reverse equal-cost rules | passes | body changed |
| Shadow `d` with `id d` | passes | body changed |
| Select 0 in proof alone | fails | expected `AtLayout sample l` |
| Also change the statement to `Position other` | passes | statement changed |
| Replace the original size witness by `id admissible` | passes | unchanged checker exits with error |
| Use `Nat.succ` for the projection | fails | wrong map type |
| Use `Prod.snd` | map passes | first-coordinate law fails at 0 and 1 |
| Use `Prod.fst` | passes | law holds universally |

The [old boundary proof](../../../experiments/recovery-search/boundary/Trial.lean)
also runs. Its existence guarantee survives every projection edit.

## Cost and trust

One Lean 4.35.0 run with built imports took 11.35 seconds including
processes, imports, printing, expected failures and the altered batch in the
driver. Generation with `--run` took 0.279 seconds including startup,
elaboration, rendering and file output. These are individual observations.
Profiler categories below can overlap and omit import time.

| Module | Elaboration (ms) | Type checking (ms) |
|---|---:|---:|
| Request including computation and exact pin | 7.17 | 13.7 |
| Direct | 1.04 | 0.087 |
| Typed inventory, use and controls | 23.7 | 5.2 |
| Existing search / boundary | 57.2 / 14.7 | 31.7 / 3.56 |
| Suggestion inventory and emitter | 71.6 | 22.0 |
| Four submitted proofs / altered batch | 19.4 / 18.2 | 5.38 / 4.94 |
| Comparison and printing module | 1.45 | 0.719 |

Conversions are included in elaboration and checking. The counters
do not isolate kernel time, running the comparison or pretty-printing.
The direct proof takes one line. The typed file takes 47 lines including
controls. The text route adds 52 lines for inventory and rendering and
21 for checking, plus the driver, existing search and a hand-written
duplicate of the desired expression. Repairing the altered batch requires
removing one wrapper and replaying. Reordering requires restoring priority
or explicitly accepting a different pin. During development the direct
control needed a namespace, typed rules needed an explicit namespace
opening and theorem declaration, and diagnostics needed interpolated
messages. We measured no human repair times.

The requester owns the goal and pin. The mathematical claims rely on the
kernel and fixed imports. Reading source as intended relies on elaboration.
Exact identity additionally trusts the environment lookup, expression
comparison and test harness. Log extraction helps inspection and cannot
establish identity. The generator receives no authority to revise the
request. These are controlled Lean fixtures. Running arbitrary supplied
Lean code would require a separate security boundary. Stored expressions
can change with imports or the elaborator, and an edit erased before
storage can escape detection. Keep the exact check local to reproducible
replay with fixed inputs.
