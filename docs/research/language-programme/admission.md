# Legal inputs, legal results and legal routes

In [a theory file](theory-files.md), choosing a comparison already
chooses the models and the observation. [Experiment #926](https://github.com/VladimirMarko/conaled/issues/926)
adds two independent requests. Select the one matching your claim.

| Request | What Lean checks |
|---|---|
| `emit EDGE PROGRAM` | Every primitive respects the observation on each leg. The program returns legal values at the two endpoints. |
| `pipeline EDGE PROGRAM` | All of the above, with legal results at every middle model too. |
| `map EDGE SUBST` | The two expressions in a named substitution map every legal input to a legal input, in each model on the route. This uses only the model list. The program's outputs and primitive comparison are separate questions. |

The original `run`, `compare` and `refute` commands remain available.
For a route with one edge, `emit` and `pipeline` ask equivalent questions.
For a longer route, one pipeline check replaces checking every adjacent
pair. [The equivalence](../../../Examples/TheoryMaps.lean) identifies
exactly the additional range conditions. The route names must still
match at each junction and all legs use the same observation.

## Replay the distinction

In the project shell at the root, run

```bash
lake build Examples.TheoryAdmission
theory() { lake env lean --run scripts/Theory.lean "$@"; }
out=$(mktemp -d)
route=experiments/theory-files/route.theory
theory "$route" pipeline ac old > "$out/Legal.lean"
theory "$route" refute-pipeline ac pick > "$out/Middle.lean"
lake env lean -EhasSorry "$out/Legal.lean"
lake env lean -EhasSorry "$out/Middle.lean"
```

In [this file](../../../experiments/theory-files/route.theory) the
first program picks 0, 1, 0 along A, B, C. Those answers have the same
coarse label. At the legal input (0,0) the answer 1 violates the bound 1.
`emit ac pick` succeeds. `pipeline ac pick` exits with a diagnostic
identifying B. The negative proof records index 1 (zero-based), name B,
input (0,0), output environment (0,1) and bound 1. The other program,
old, simply retains the supplied choice in every model. Its pipeline
certificate yields the original endpoint certificate by
`Admitted.endpoint`.

Try a change under a binder in the [loan file](../../../experiments/theory-files/extension.theory).

```bash
file=experiments/theory-files/extension.theory
theory "$file" pipeline supply swapped > "$out/Selection.lean"
theory "$file" refute-map supply swapped > "$out/Input.lean"
lake env lean -EhasSorry "$out/Selection.lean"
lake env lean -EhasSorry "$out/Input.lean"
```

The swapped selection is legal everywhere required. Yet the swap
sends legal (1,0) to (0,1), where only 0 is allowed in the second slot.
The [tests](../../../scripts/test-theory.py) replace the limits
1,3,3 with 3,3,3. Then the map succeeds. Restoring the old file breaks
replay. Changing the model index or the request also fails the checks.
Each negative command emits one independently named witness and
rejection for **each failing model occurrence**. The search takes the
first failing legal input in increasing state and choice order. A failed
primitive law alone supplies no range failure. Use the original refutation for two legal answers with
different labels.

### Refute just the endpoint claim

For an endpoint range failure use `refute-endpoints EDGE PROGRAM`.
It indexes only the two endpoints, 0 and 1, and proves that the original
`Certified` claim fails. For `refute-pipeline` and `refute-map` indices
count the entire route from zero. Neither a middle range failure nor an
invalid substitution alone refutes endpoint certification.

```bash
sed 's/limit 1 3 3/limit 1 2 3/' "$file" > "$out/narrow.theory"
theory "$out/narrow.theory" refute-endpoints supply loan > "$out/Both.lean"
lake env lean -EhasSorry "$out/Both.lean"
```

Both policies return 2 at (1,0) under the narrowed bound 2. The file
contains two counterexamples. In contrast, `refute-endpoints ac pick`
on the first example finds no failing endpoint even though the middle
answer is illegal.

## Why the result can need a different bound

Write k for the limit table. At each model and every x,v in the carrier
with v < k(x), a change computes y,w. The map condition is w < k(y).
If an original program always selects legally, its substituted answer
at x,v therefore lies below k(y). To recover the old bound it suffices
to establish k(y) ≤ k(x) on legal inputs. Alternatively, recheck the
new answer directly. The bound comparison can fail even for a valid map.

In [admission.theory](../../../experiments/theory-files/admission.theory)
`map all grow` succeeds. At dawn, (0,0) becomes (1,1) and the new bound
is 2. Keeping the second value returns 1. That answer fails against
the old bound 1, as `refute-pipeline all grow` certifies. Lower resets
the choice without moving the state. The [direct client](../../../Examples/AdmissionClients.lean)
uses bound comparison to recover its original range. It also checks both
orders of composition on (1,1). Grow then lower gives (2,0). Lower then
grow gives (2,2). The all-zero limit admits every change vacuously.

The [display adapter](../../../Examples/TheoryDisplay.lean) interprets
each whole program as one primitive with its original stack execution.
It extends the bound by zero outside the finite state carrier. When each
limit is at most the carrier size, as the reader checks, every legal
display point comes from a legal finite input. Map validity is equivalent
to preserving those points. Composition agrees on their action, and
section reindexing preserves the new bound and the exact chosen value.
This is a semantic adapter. It makes no claim of syntactic identity
between composition of display substitutions and embedding their
composite as a new primitive.

The [source checker](../../../Examples/TheoryAdmission.lean) retains
the two named substitution expressions in addition to their application.
A map certificate concerns that change. It does not require rechecking
every program using it. A pipeline certificate concerns just one program.
An author who wants both can issue both commands without re-entering
the terms or supplying per-model proofs. Negative replay recomputes the
reported bad result under the typed interpretation. Stack correctness
identifies that value with the command's execution. The existence of
legal inputs, search order and printed commentary are separate from
the proved claims. No general solver or new binding semantics is needed.
