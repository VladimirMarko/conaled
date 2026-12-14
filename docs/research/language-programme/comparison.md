# Comparing two compiled interpretations

In [turn.maps](../../../experiments/interpretations/turn.maps), the same
program on (0,1) gives 3 in `basic` and 1 in `changed`. A caller who
needs exact agreement can replay the difference. A caller who observes
only parity can prove something stronger than this one match. **Every
source program preserves parity across these models**, even when its
two input pairs differ.

## Replay

```bash
lake build Examples.PathControls Examples.ScriptReplay
f=experiments/interpretations/turn.maps
out=$(mktemp -d)
compare_paths() { lake env lean --run scripts/ComparePaths.lean "$@"; }
compare_paths "$f" basic 0:1:0:1 "$f" changed 0:1:0:1 move all > "$out/Parity.lean"
compare_paths "$f" basic 0:1:2:3 "$f" changed 0:1:2:3 move separate 0 1 0 1 3 1 > "$out/Difference.lean"
lake env lean -EhasSorry "$out/Parity.lean"
lake env lean -EhasSorry "$out/Difference.lean"
python3 scripts/test-compare-paths.py
```

Give each side a file, model and one natural number per carrier element
in order. Separate the labels by colons. Two values are related when
their labels agree. The two sides may have different sizes, models,
images and target operations. The [reader](../../../Examples/PathComparison.lean)
requires identical source and program rows up to `middle`. It uses the
left term on both routes and checks the right source vocabulary before
transporting its interpretation. This stricter input convention can
reject programs that differ only by a local name.

After the shared program name give one claim.

* `all` requires at least one related input pair and checks every
  primitive. The conclusion covers all open source terms in every
  context, as well as the two-input programs. A failure reports the
  first offending declaration. The named program need not expose that
  failure.
* `separate X V Y W L R` requires related states X and Y and related
  choices V and W. The program must produce the exact values L and R,
  **and** their labels must differ. In the example, asking for the
  same witness under parity fails.
* `empty` requires disjoint label sets. For example, use `0:0:0:0`
  and `1:1:1:1`. Two-input preservation is then vacuous. Agreement
  in all contexts holds exactly when there is no source constant.

Each success emits a Lean proof. Keep the files at the embedded paths
and recheck with Lean. The token rows, selected model names, labels,
program and claim are part of the replay. Both models in each input
are checked by the existing [interpretation reader](translations.md).
Replacing the shift row with a same-size table under the wrong name
fails there. A Lean caller constructing a raw table still has the old
zero default for missing entries. The [CLI](../../../scripts/ComparePaths.lean)
chooses no proof rule and cannot discharge a failed claim by changing
the observation.

## Which comparison follows

[StackMachine.across_iff](../../../Applications/Stack/Comparison.lean)
pulls both meanings back along their respective interpretations.
Compatibility on primitive arguments is sufficient by the existing
relational compiler theorem. Each run uses its own interpretation
target and restores its own arbitrary stack tail. Necessity follows by
testing the application of each primitive to a variable of exactly its
argument type, with empty tails. Even a nullary operation can be
tested with the unit argument.

[Destination.local_iff](../../../Examples/InterpretedPaths.lean) handles
the smaller class of programs with exactly two free base inputs.
The [finite checks](../../../Examples/FiniteTheory.lean) reuse the same
arity cases for tables and pulled functions. To test a unary operation,
repeat its argument in both slots. For a binary operation use the two
arguments in order. To test a constant we need one related pair to
fill the unused slots. Conversely a constant's local law supplies
such a pair. This is the extra hypothesis in the two-input converse.
No pulled tables need to be stored. Compilation after translation
and running an interpretation directly are related by the existing
[stack laws](../../../Applications/Stack/Interpretation.lean).

## Change a route

Keep both copies of the source identical and return `z` instead of
`x` to observe the previously unused constant. Alter one first image
while sharing the whole second interpretation.

```bash
sed 's/return x/return z/' "$f" > "$out/left.maps"
sed 's/return seed/let z seed\nreturn mix:z:z/' "$out/left.maps" > "$out/right.maps"
compare_paths "$out/left.maps" basic 0:1:2:3 "$out/right.maps" basic 0:1:2:3 \
  move separate 0 0 0 0 0 2 > "$out/Constant.lean"
lake env lean -EhasSorry "$out/Constant.lean"
```

The two images of `start` now compute zero and
`shift(diff(zero,zero))`. In `basic` these give 0 and 2. In `changed`
both give 0, even though the images remain different syntax. In
`basic` parity also passes on all programs. The [tests](../../../scripts/test-compare-paths.py)
replace the right file with the left after emission. The new claim
would still hold, but the old row proof no longer replays.

A second failure uses `basic` twice on the original program with
labels `0:0:1:1`. Inputs (0,0) and (1,0) have pairwise equal labels.
Their outputs are 2 and 1. Equal-input tests alone would never detect
the failure. A size-two model with difference modulo two, identity
shift and zero 0 passes against the size-four model under parity.

## Author cost and limits

In the [direct Lean control](../../../Examples/PathControls.lean) an
author can specify one source operation change, provide one table per
destination and apply the local theorem. The reader needs no new Lean
definitions per example. It still duplicates both jobs in the generated
rows, needs two models per file and recognizes only equality of labels.
Its coverage test needs one related pair. It gives no guarantee that
every input has a partner. The library accepts arbitrary relations.
Neither success nor a separating run establishes a transfer of proofs
of declared equations. [The next author trial](next.md) asks what
can be shared when the evidence itself matters.
