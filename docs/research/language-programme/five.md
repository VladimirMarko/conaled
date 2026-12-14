# What did the author choose?

The [five-point file](../../../experiments/expressions/assignment/five.forms)
defines a binary operation by subtraction modulo five. An interpretation
sends the source operation to the target operation with exchanged
arguments. For inputs `x` and `y` the compiled result must be `y - x`.

The author sets the carrier size via its predecessor, chooses the
operation tags and arities, defines the assignment, constructs the
image and supplies the source call. The
[library](../../../Examples/AssignmentLibrary.lean) converts natural tags
to names such as `p1`. It supplies modular arithmetic, the binary call
on two variables, projection and application in a binary image, and
access to the existing translation and stack compiler. The residue
constructor reduces modulo the size. It would be inappropriate for
rejecting out-of-range file input.

## Which claim catches which error?

* `diagonal` checks (1,1). Reversing subtraction or using the arguments
  in source order passes this check. The prediction at (0,1) rejects
  each change on its own.
* `every` specifies each cell by its arguments. The author applies
  `recover` to transfer the [lookup theorem](lookup.md).
  `exactImage` fixes the open term by reflexivity. The two checks
  separate an assignment error from an image error. The CLI tests
  remove the distinguishing sample before testing these obligations.
* The [row file](../../../experiments/expressions/assignment/five.maps)
  includes a second model differing only at (4,4). Both predictions
  pass. The compiled result at (4,4) changes from zero to one.
  Both models are complete.
* A [second signature](../../../experiments/expressions/assignment/two.forms)
  has a constant and a unary operation on two points. Leaving out the
  constant gives a function on the wrong signature. Giving both symbols
  the same tag defeats the required uniqueness proof even with distinct
  arities. The proof belongs at tabulation. The underlying sparse
  evaluator and the mapping constructors still permit shadowing.

The [direct Lean definition](../../../experiments/expressions/assignment/Direct.lean)
does not import the authored expression exports. Its all-input proof
uses compiler correctness and lookup. The
[comparison](../../../experiments/expressions/assignment/Contrast.lean)
checks the emitted assignment, whole table, interpretation and translated
term against this definition. It also identifies the entire parsed job
from the row file. Its intermediate image pairs the two projections,
adding syntax absent from the direct call. Its second image agrees
exactly with the authored exchange. Both compiled runs return the
specified difference for all 25 pairs. These checks share the Lean
library, finite representation and compiler. File inclusion, expression
emission and host replay remain separate from the mathematics.

## Author effort

Physical lines include blank lines. These are constructed comparisons.
They measure file size, with no independent timing trial.

| Input | Lines | Included work |
| --- | ---: | --- |
| Five-point expressions | 40 | One function, signature and mapping, two predictions, exact lookup and image |
| Direct Lean | 28 | Equivalent definitions, one all-input compiled theorem |
| Raw rows | 16 | Two maps and two models with 50 explicit cells, no claims in the file |
| Two-point expressions | 16 | A different signature, assignment and one prediction |

Setup costs another 72 lines of exports, two point constants, an import
and 60 lines of comparison evidence, in addition to the shared lookup
development. The row table grows quadratically in the carrier size.
The subtraction function stays the same. The author still pays for
constructing a numeral, proving membership and repeating indices.

The [short cycle](../../../experiments/expressions/assignment/short.forms)
takes 18 lines against the [original](../../../experiments/expressions/cycle.forms)
31. Two new constants complement the existing low and high points.
This removes all four bounds proofs for this carrier. The fourth
cell can still be wrong, as the original test demonstrates.

Keep raw rows for data entry, use functions for regular tables and
expose exact contracts when intent matters. This trial has no theory
equations. The [shared choices](../../../experiments/interpretations/sharing/choice.forms)
still require their explicit evidence. There is no inferred proof
policy or new expression grammar here.

## Replay

Run in Bash from the repository root with the development environment active.

```bash
set -eu
lake build Examples.ExpressionLibrary
python3 scripts/test-forms.py
d=experiments/expressions/assignment
out=$(mktemp -d)
cp "$d"/{Direct.lean,Contrast.lean,five.maps} "$out"
for n in five short two; do
  python3 scripts/forms.py emit "$d/$n.forms" >"$out/${n^}.lean"
  python3 scripts/forms.py replay "$d/$n.forms" "$out/${n^}.lean" --explicit
done
for m in expected altered; do
  lake env lean --run scripts/Interpret.lean "$d/five.maps" run sample "$m" 4 4
  lake env lean --run scripts/Interpret.lean "$d/five.maps" emit sample "$m" 4 4 >"$out/$m.lean"
done
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Five Direct Contrast Short Two expected altered; do
    lean -EhasSorry -j1 -o "$m.olean" "./$m.lean"
  done
' _ "$out"
```
