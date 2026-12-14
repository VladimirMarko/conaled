# Substitution when a choice must happen once

[Issue #972](https://github.com/VladimirMarko/conaled/issues/972)
checks where a value restriction belongs in the
[history experiment](histories.md). **Reuse the existing binding
trees when exact occurrences matter.** The same programs can still
run using author-defined functions. The tree implementation here is
Lean code. An author using the expression reader still needs help
to define a new scoped signature.

## One choice or two

Choose false or true. Emit an event naming the chosen bit and return
that bit. Binding once and reading the slot twice gives two successes.
Substituting the computation into both positions, allowing the test
to run its operand, gives four.

| Method | Ordered pairs of event and result |
|---|---|
| Bind once | (false, false), (true, true) |
| Run both copies | (false, false), (false, true), (true, false), (true, true) |

The [controls](../../../experiments/expressions/histories/SubstControl.lean)
check both lists, acceptance of the first program and rejection of the
second. The second tree is still scoped. Its problem is the choice at
a test position that requires a value.

## What the library supplies

[Expr](../../../SquareKit/DependentTheoryMaps.lean) represents the
variables in a child by a sum of its newly bound slots and the
previous scope. Simultaneous substitution leaves new slots alone and
weakens the images of old ones. Renaming, lifting and composition
already work for every signature.

The added [discipline](../../../SquareKit/DependentValueSubstitution.lean)
marks which operations produce values and which arguments require
them. Every variable counts as a value. `Fits.subst` proves that
replacing each slot by an admissible value preserves every required
position. `Values.lift` and `Values.comp` keep the condition under
binders and composition. This is a syntactic restriction. It gives
no general purity or type soundness theorem.

A [second client](../../../Examples/ValuePositions.lean) uses the
existing raw dependent-pair signature. It permits pairs of values
in value positions and first projection in a computation position.
It tests substitution in a projection of a pair and rules out a
projection as a value. This extra policy imposes no change on the
library's dependent-pair judgments.

## What is specific to experiments

The [signature and algebra](../../../experiments/expressions/histories/Scoped.lean)
give sequencing two arguments with binding counts zero and one.
Tests have three arguments with no new slots. Only the first requires
a value. Literals are the only value-producing operations.

The [admissibility proofs](../../../experiments/expressions/histories/Values.lean)
also give a converse in this grammar. If substitution preserves all
programs, apply it to a test of each free slot. The first argument
must remain a value. The original proof undid weakening by zero slots.
The [general proof](bindings.md) now reflects through any renaming,
so the test also works below binders. Thus variables and literals are exactly
the possible images in a substitution preserving **all** programs.
A particular program may ignore some slots or use them only where
computations are allowed.

The interpreter maps each free bit to one success with an empty
history. It interprets even a raw test by sequencing, so one can
measure the offending tree. The [existing algebra substitution
theorem](../../../SquareKit/DependentContextualSemantics.lean)
applies to arbitrary lists at variables. To stay in Boolean
environments we prove that each admissible replacement produces
exactly one bit with no events. Only raw evaluation is used. The
algebra's type and membership predicates play no role.

For every ambient size, program, bit environment and event mapping
to words, `agrees` relates the embedded tree to the direct grammar.
`embedded` also covers simultaneous value substitution. The
[comparison](../../../experiments/expressions/histories/Comparison.lean)
connects both the original run and the substituted visible run to the
[author functions](observation.md). These results retain ordered
successes, including duplicates and the result of each branch.

The controls exchange two free variables under two nested binders.
They prove equality to the expected tree and distinguish accidental
capture on unequal inputs. Conversely, reading a slot and testing it
to return the corresponding bit are different trees with identical
behavior for all environments and event mappings. A correct function
alone cannot identify the original occurrence.

## Author and implementer work

The author files, reader and exports from the previous experiment
are unchanged. The author already supplied closure, simulation and
example programs. Lean supplies the signature, interpretation,
embedding, admissibility proofs and tree comparison in this trial.
The generic restriction and the pair example are separate from that
work. The raw syntax lives in Type 1, outside the reader's `Small`
carrier. The reader has no direct facility for defining this
inductive syntax or its recursor. The [next experiment](bindings.md)
uses a library presentation with an explicit universe boundary. This trial
does not measure the cost for an independent author or require a new
core construct.

## Replay

From a project shell run

```bash
lake build Examples.ExpressionLibrary Examples.ValuePositions SquareKit.DependentContextualSemantics
set -eu
d=experiments/expressions/histories
out=$(mktemp -d)
echo "$out"
cat "$d/author/trial.forms" "$d/extension.forms" >"$out/Expanded.forms"
python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
cp "$d/alternatives/Branches.lean" "$d"/{Bridge,Correspondence,Scoped,Values,SubstControl,Comparison}.lean "$out/"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Branches Expanded Bridge Correspondence Scoped Values SubstControl Comparison; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
```
