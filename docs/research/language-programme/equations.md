# What does a translation have to preserve?

The [turn interpretation](translations.md) sends a binary operation
through two other vocabularies. Both final tables give the same parity
observations. Suppose an author needs the exact equation
`turn start start = start`. Only the table named `changed` works.

## Replay

Use the project shell at the repository root.

```bash
lake build Examples.InterpretationLaws
d=experiments/interpretations
check_law() {
  lake env lean --run scripts/CheckLaw.lean "$d/turn.maps" "$d/$1.laws" "$2" origin "$3"
}
check_law turn check changed
check_law turn check basic
check_law changed check changed
out=$(mktemp -d)
check_law turn emit changed > "$out/Positive.lean"
check_law changed emit changed > "$out/Negative.lean"
cp "$d"/{turn.maps,turn.laws,Turn.lean,TurnProof.lean,TurnEvidence.lean} "$out"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Turn TurnProof TurnEvidence Positive Negative; do
    lean -EhasSorry -j1 -o "$n.olean" "$PWD/$n.lean"
  done
' _ "$out"
python3 scripts/test-check-law.py
```

[The law](../../../experiments/interpretations/turn.laws) has four rows.

```
law origin
let z start
return turn:z:z
return start
```

Write two programs using the source vocabulary of the
[maps file](../../../experiments/interpretations/turn.maps). Each starts
with free variables `x` and `v`. A let on the left is local to that side.
The law can refer to operations independently of the example program
`move`. The maps reader still requires a well-formed program.

| Law file | Model | Answer |
| --- | --- | --- |
| turn | changed | valid on all 16 pairs |
| turn | basic | at (0,0) the left gives 2 and the right gives 0 |
| [changed](../../../experiments/interpretations/changed.laws) | changed | at (0,1) the left gives 1 and the right gives 0 |

The edit asks for `turn x v = x`. Testing only (0,0) would miss it.
The [command](../../../scripts/CheckLaw.lean) exits successfully for
either mathematical answer. Malformed files and missing names are
errors. In `emit` mode it writes Lean source for independent checking.
[Verification](../../../Examples/InterpretationLaws.lean) compares the
parsed rows of **both** files with the saved rows and resolves the law
and model again. Keep the original files at the embedded absolute paths.
Whitespace changes that preserve rows are immaterial. The generated
theorem establishes either the equation for all inputs or the specific
witness and the negation of the equation. `Trial.compiled_answer` connects
each side to execution of the composite on the stack. As with other
generated code, inspect the statement, names and paths before relying
on a replay.

## From two axioms to a consequence

The [proof client](../../../experiments/interpretations/TurnProof.lean)
declares two equations in context `x,v`. The first cancels a pair of
turns with common second input `v`. The second is the authored law above.
Call its left side `z`. Substitute `z` for `x` in cancellation, then use
the second law to obtain `turn (turn z v) v = start`. The syntax includes
lets for the intermediate results. Both the selected source proof and
its transport visit axiom indices `[false,true]` in that order.

The first interpretation reverses arguments. Its target axioms are
`mix v (mix v x) = x` and `mix seed seed = seed`. The certificates remove
lets and projections and use equality under an argument of `mix`.
The second replaces `mix a b` by shifting the difference of its
arguments. The final theory deliberately states the two expanded laws
backwards. Symmetry suffices here. These axioms still mention the
composite operations. No general axiomatization of subtraction is
assumed or derived.

[TurnEvidence](../../../experiments/interpretations/TurnEvidence.lean)
identifies the parsed law and maps with the proof client. Its `result`
holds for **any** final table on four elements satisfying both final
axioms and all input pairs. For `changed`, the compiled result is 0.
Direct evaluation proves the origin law in this model by reflexivity.
This is much cheaper for a single instance. Dropping the second axiom
admits `basic`, which satisfies cancellation and violates both the
required second image and the transported conclusion. Soundness rules
out proofs of either from that weaker theory. A failed search alone
would give no such conclusion.

## What transfers

[Equation](../../../SquareKit/FirstOrderEquations.lean) packs a context,
type and two typed terms. Model validity quantifies over environments
for an arbitrary small carrier and pure total operations. The nine rules
are axiom lookup, reflexivity, symmetry, transitivity, substitution,
replacement in a term with one distinguished variable, let reduction
and two projections. The variable may be used many times. The calculus
has no completeness guarantee.

A [theory map](../../../SquareKit/DependentTheoryMaps.lean) transports a
selected derivation. For this calculus, `lift` builds one from proofs
of the declared images alone. Translation commutes with substitution,
so the remaining steps have uniform certificates. Conversely `recover`
applies any such map to an axiom leaf. This characterizes the **existence**
of a map, without requiring that rebuilding it preserve the particular
certificates for structural steps.

[FirstOrderEvidence](../../../SquareKit/FirstOrderEvidence.lean) uses
the institution interfaces. A target model pulls back along the
interpretation. Satisfaction in this reduct is equivalent to satisfaction
of the translated sentence. The evidence here lifts a proposition, so
commutation at this level cannot distinguish derivation trees. The
separate `ProofMap` retains the selected trees and supplies composition.

## Author cost and next question

The four rows suffice to check one model. There are 16 assignments to
inspect here and quadratically many in the carrier size. The emission
path rechecks a finite decision in the kernel. It does not infer proofs
from axioms. In Lean the reusable proof needs two declarations per
vocabulary, four axiom image certificates, a substitution and a
transitivity step. The first map also needs explicit work on syntax
under projections. The host supplies binding machinery, indexing,
recursion, proof checking and the connection to model semantics.
The file author currently has to repeat definitions in Lean to obtain
the reusable proof. A useful next test is whether an author can select
proof steps by name in the file, see obligations after changing one
image and reuse an unaffected certificate. Keep both model checks and
direct proofs as controls before deciding on a surface language.
