# Building a four-point model and operation images

A user can construct a total step table and two operation images in
[typed expressions](../../../experiments/expressions/cycle.forms).
The [translator](../../../scripts/forms.py) needed no change.
The [row format](../../../experiments/expressions/cycle.maps) remains
a useful way to supply finite data.

## Which facts does the library supply?

The [library](../../../Examples/ExpressionLibrary.lean) adds 31 lines
in the finite section. The author supplies a seed, a function from points
to points and two terms that interpret start and step.

* A point needs a number and evidence that it is below four. The
  baseline constructs 0 through 3 by successor, proves four bounds with
  `compute`, then pairs each number with its proof. Direct Lean
  can use numeric literals at type `Fin 4`.
* `choose` takes one value per possible input. `table` enumerates
  the resulting function. The underlying evaluator has a default for
  failed lookups. The theorem `entry` proves the seed and **every**
  supplied step value are recovered. The guarantee concerns tables
  built this way. The underlying list type still admits malformed tables.
* The start image has a unit input and the step image a point input.
  `root` and `up` form terms under either input. Only the latter
  context admits `arg`. A unary image can ignore its argument.
  The interface fixes the two symbols, their arities, the destination
  vocabulary and the four-point carrier for evaluation.
* The host handles binding, type checking, proof search by decision,
  application of operation images and the theorem relating composition
  to staged translation. The author selects the images and the order.
  This experiment has no axiom requiring a model or image to preserve
  an equation.

The baseline maps start to one step from start and step to one step
on the argument. It composes that arrow with itself and uses the
two-step suffix from [the earlier client](../../../experiments/expressions/new.forms).
The [direct control](../../../experiments/expressions/Cycle.lean)
proves the reconstructed arrow equals the old `shift` on every operation.
It also checks the exact two-step translation. On the first cycle,
zero, two and three steps give 0, 2 and 3. On the identity table with
seed 0 all three give 0.

## Changing the model and comparing orders

The [brief](tables-trial/brief.md) records the frozen inputs. Two fresh
authors changed their respective files independently. A third participant
challenged the contract. Their reports predate the combined checks.
Each worked from a successful example. These are single trials with
different assignments and a shared toolchain.
All three agents started with fresh conversation contexts, the same
repository guidance and the brief. They used Lean 4.35.0, one job per
Lean replay check, existing imports and unchanged elaboration limits.
The row CLI itself ran with the default job setting.
No per-author time or token cap was assigned for the trial. Actual
model versions, reasoning settings, host allocation and token use
were unavailable. Independence here concerns the work, and gives no
evidence of model diversity.

From the revised start 1, the successive points are 2, 0, 3, 1, 2.
F maps start to one step and doubles each step. G maps start to two
steps and preserves each step. F followed by G therefore takes three
steps. Reversing the order takes five. Both authors predicted **3 and
2** before executing. The direct control proves both translated trees
for its own definitions and both results. Its `agrees_iff` relates
the comparison on each actual row file to successful selection and the
compiled result. These comparisons concern `begin cycle 0 0` only.
The row programs use lets, so equality of displayed syntax across
interfaces would be too strong.

| Route | Author input after the change | What the author had to repeat |
|---|---|---|
| [Typed](tables-trial/typed.md) | [24 lines, 979 bytes](../../../experiments/expressions/change/new.forms), emitted 116 lines, 6,780 bytes | One definition per map and one claim per order. Naming and proving the four points took 12 inherited lines. |
| [Rows](tables-trial/rows.md) | [FG](../../../experiments/expressions/change/fg.maps) and [GF](../../../experiments/expressions/change/gf.maps), each 29 lines, 335 bytes, emitted 34 lines each | Both models and the images occur in both files. The author compared blocks and checked predicted results externally. |
| [Direct Lean](../../../experiments/expressions/Cycle.lean) | The changed model, F and two claims occupy lines 35–45. G reuses the earlier double shift. | The two orders occur in both syntax and result claims. The file also includes separate controls and comparisons. |

The earlier [typed file](../../../experiments/expressions/cycle.forms)
used 31 lines, 1,519 bytes and emitted 151 lines, 9,660 bytes.
The original row file used 27 lines, 309 bytes. These sizes cover
different claims. The typed author removed several older tests.
Both authors used existing builds and wrote no host code. The direct
control was written by the implementer and uses the same library.

## What the observations miss

The [contract investigation](tables-trial/contract.md) changed the
last cell of the original table from 0 to 1. Both readers accepted it.
Every original prediction held. Only the fourth step uses that cell.
A new CLI test shows the four-step claim passes on the original and
fails on the changed table. Even the two revised predictions can hold
on a different orbit. The direct theorem `insufficient` checks the
orbit 1 → 0 → 2 → 3 → 0 → 2 and separates it at one step.

**Keep both interfaces for now.** Rows support compact data and
different signatures. Typed expressions let authors share named
operations and state independent expectations. Neither provides a
general guarantee that accepted data describe the intended model.
The row replay checks the selected computation against the included
source. The typed replay reuses the translator and checks Lean's
elaboration. A mistaken choice in that translator can survive replay.
For example, `checked a h` can elaborate by silently extracting the
numeric value of `a`. The [earlier trial](expressions.md) discusses
the trust boundary.

Next try a binary operation on five points, including one wrong
unvisited cell. Compare a typed assignment to every declared symbol
with reading rows into that same assignment. Require exact lookup
recovery and separate evidence for the chosen images. Naming four
prechecked constants would save work here while leaving that test open.

## Replay

Run from the project shell. Keep each emitted module separate, since
the files reuse declaration names.

```bash
set -eu
lake build Examples.ExpressionLibrary Examples.InterpretationReplay
python3 scripts/test-forms.py
d=experiments/expressions
out=$(mktemp -d)
for n in new cycle change/new; do
  python3 scripts/forms.py emit "$d/$n.forms" > "$out/Author.lean"
  python3 scripts/forms.py replay "$d/$n.forms" "$out/Author.lean" --explicit
done
for n in cycle change/fg change/gf; do
  file="$d/$n.maps"
  lake env lean --run scripts/Interpret.lean "$file" run begin cycle 0 0
  lake env lean --run scripts/Interpret.lean "$file" emit begin cycle 0 0 > "$out/Rows.lean"
  lake env lean -EhasSorry -j1 "$out/Rows.lean"
done
lake env lean -EhasSorry -j1 "$d/Cycle.lean"
```

The [CLI tests](../../../scripts/test-forms.py) check distinct failure
stages. The translator emits all five changed files. Omitting the final
cell leaves a partially applied function. Giving the unary image a term
under the constant input also fails type checking. Replacing 3 with 4
fails the bound proof. A complete but changed table and a false
prediction both reach the equality check and fail there.
