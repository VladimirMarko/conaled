# Repairing a proof after changing an interpretation

An author can edit the meaning of an operation, see which proofs still
apply and change just one reference. A second edit breaks the law itself.
The [maps](../../../experiments/interpretations/spin.maps) and
[proofs](../../../experiments/interpretations/spin.proofs) are the only
author inputs. Both edits preserve the first sample.

## Replay

In the project shell at the repository root, run

```bash
lake build Examples.ScriptReplay Examples.ReplayText Examples.CharacterSource
d=experiments/interpretations
out=$(mktemp -d)
derive_spin() {
  lake env lean --run scripts/Derive.lean "$@"
}
check_spin() {
  lake env lean -EhasSorry -j1 "$out/$1.lean"
}
derive_spin "$d/spin.maps" "$d/spin.proofs" check goal test
derive_spin "$d/spin.maps" "$d/spin.proofs" inline goal test > "$out/Original.lean"
check_spin Original

sed 's/send spinBack flipped/send spinBack alternate/' "$d/spin.proofs" > "$out/other.proofs"
derive_spin "$d/spin.maps" "$out/other.proofs" inline goal test > "$out/Other.lean"
check_spin Other

sed 's/spin:a/back:a/' "$d/spin.maps" > "$out/back.maps"
# Expect a failure on first undo and four successes.
derive_spin "$out/back.maps" "$d/spin.proofs" check goal test || echo 'inspect first undo'
sed 's/send undo spinBack/send undo twiceBack/' "$d/spin.proofs" > "$out/back.proofs"
derive_spin "$out/back.maps" "$out/back.proofs" inline goal test > "$out/Repaired.lean"
check_spin Repaired

sed 's/spin:a/reset:a/' "$d/spin.maps" > "$out/reset.maps"
derive_spin "$out/reset.maps" "$d/spin.proofs" inline-counter undo test 1 0 > "$out/Refuted.lean"
check_spin Refuted

head -5 "$d/spin.proofs" > "$out/undo.laws"
for maps in "$d/spin.maps" "$out/back.maps" "$out/reset.maps"; do
  for x in 0 1; do
    lake env lean --run scripts/Interpret.lean "$maps" run move test "$x" 0
  done
  lake env lean --run scripts/CheckLaw.lean "$maps" "$out/undo.laws" check undo test
done
```

Keep the inputs where they were when emitting. Inspect paths, statement,
names and expected leaves before using a generated file. The CLI returns
a nonzero status on a failed proof request. A successful `counter`
emits evidence for the chosen input and both outputs.

## What changes

The law `undo` says that two steps return the original input. The
law `point` says that pinning the start gives the start. Substitute the
left side of `point` for the original input of `undo`, then chain the
result with `point`. This gives `goal`. Both proofs have open inputs
`x,v`. The extra let at the start of `undo` makes capture observable.
Check `exchanged` to see the free `v` move to index 1 below that let
while the locally bound result still has index 0 in the next body.

| Step image | Final operation | Result at 0 | Result at 1 | Evidence for undo |
| --- | --- | ---: | ---: | --- |
| spin | flip | 0 | 2 | spinBack, then reversed flipBack |
| back | fixed | 0 | 1 | twiceBack, then fixedBack |
| reset | clear | 0 | 0 | impossible in the declared final theory |

* Changing `flipped` to `alternate` selects a forward axiom in place
  of reversing the opposite axiom. Neither the obligation nor the
  conclusion changes. The selected final leaves change from
  `flipBack stopped` to `alternate stopped`.
* Changing `spin:a` to `back:a` changes the first image of `undo`.
  The old left side steps twice with `spin`, while the new one
  requires `back` twice. The image of `point` and all three second
  images still check. Replace one `send` row. The new proof of `goal`
  uses `fixedBack stopped`.
* With `reset:a`, the named model satisfies every final axiom, but at
  `x=1,v=0` the two sides of the composite image of `undo` give 0 and
  1. Soundness rules out **any** proof of this image from those axioms.
  The same assignment gives equal results for `goal`, which only
  needs steps at the pinned start in this model. Refuting one image
  breaks the proposed theory map even when the requested consequence
  still works on that input.

## What is checked

In each stage `law NAME` takes two open programs. `reverse NAME OLD`,
`instantiate NAME OLD` followed by programs for both inputs, and
`chain NAME LEFT RIGHT` cite earlier entries. The two `send` sections
choose one proof per axiom. A reference to a later step fails, including
self reference. Proof selection uses names. Matching uses
[typed syntax](../../../Examples/ScriptSyntax.lean) with binder distances,
symbol arities and the types hidden by projections and lets. Injectivity
justifies positive equality checks. Renaming a binder consistently
preserves this syntax. Rearranging a let may prevent a match even when
the results are equal.

[Each step](../../../Examples/EquationScript.lean) constructs evidence in
the [existing calculus](equations.md). The checker needs a proof of each
image even if the current goal does not use it. The two proof maps
transport the selected derivation. A [replay](../../../Examples/ScriptReplay.lean)
checks the named model against all final axioms and checks the selected
leaf sequences and displayed source equation. It gives a derivation of
the composite image and compiled equality at every input in every
satisfying final table of this size. A leaf list alone need not identify
a proof. The replay also fixes the script rows and request. On the
counterexample route the checker needs a valid source derivation,
target laws and model, but can ignore broken `send` references.

Lean supplies binding, translation, dependent proof types, model
semantics and the stack correctness proof. Replay uses kernel reduction.
The [inline proof](input-cost.md) matches the current file to the saved
string, including separators. For the original line proof use `emit`
or `counter`. The theorem records agreement on rows, so whitespace can
be recertified. Each generated proof requires the original text.
Changing selected names, even to an alternative that works, requires
new evidence. The [CLI tests](../../../scripts/test-derive.py) also try
stale rows, wrong leaves, capture, missing and cyclic references and
an invalid countermodel.

## Author and replay costs

The 60 proof rows include nine law declarations, two substitutions, a
chain, a reversal and five image references. The 46 map rows include
two models. Changing the image and repairing it takes two one-line
edits and no Lean edits. Direct checking with `CheckLaw` needs just the
first five proof rows for one law in one model. A [direct proof of let
reduction](../../../Examples/ScriptControls.lean) also avoids declarations
entirely when that rule suffices.

The earlier [binary client](equations.md#replay) uses 137 lines for
`TurnProof` and 51 for `TurnEvidence` after 120 for `Turn`. A change
to an image there can require updating the duplicated Lean definitions,
the identification with the file and the certificate for that image.
The binary client also does more. Its proof steps under operations,
let reduction and projections have no corresponding commands here.

On one warm run with `lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0`
and olean output, the three host modules took 8.27, 2.48 and 1.60 seconds
in sequence. Original, alternate, repaired and refuted replays each took
12.1–12.8 seconds in separate processes, excluding emission. In the
original, the two text checks took about 2.8 and 6.9 seconds of kernel
checking, the row checks 0.52 and 0.83 seconds and the proof request
0.47 seconds. The earlier whole-file row reduction was stopped after
exceeding 12 GB resident memory. These are local observations with
other tests running. No speedup or incremental checking follows.
The [prepared input comparison](prepared.md) measures how much of this
work can be shared between requests. The [binary client](structural.md) adds
explicit structural steps and a bounded recipe for proposing them. Keep the script syntax experimental.
