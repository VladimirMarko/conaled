# Structural steps in a binary interpretation

An author can now give the proof of both images at each stage of
[turn.maps](../../../experiments/interpretations/turn.maps) in a file.
The [plan](../../../experiments/interpretations/turn.plan) names the
law to use and asks for local reductions. The [expanded proof](../../../experiments/interpretations/turn.proofs)
records the choice of every contraction. Only the latter goes into
the checked request. Neither file changes the program sent to the compiler.

## Replay

```bash
lake build Examples.ScriptReplay Examples.InterpretationLaws Examples.ReplayText
lake env bash <<'SH'
set -eu
out=$(mktemp -d)
echo "$out"
export LEAN_PATH="$out:$LEAN_PATH"
d=experiments/interpretations
derive() { lean --run scripts/Derive.lean "$@"; }
derive expand "$d/turn.maps" "$d/turn.plan" 8 >"$out/expanded"
cmp "$out/expanded" "$d/turn.proofs"
derive "$d/turn.maps" "$d/turn.proofs" check goal changed
derive "$d/turn.maps" "$d/turn.proofs" emit goal changed >"$out/Full.lean"
derive "$d/turn.maps" "$d/weak.proofs" counter goal basic 0 0 >"$out/Weak.lean"
cp "$d"/{Turn,TurnProof,TurnEvidence,BinaryReplay}.lean "$d"/turn.{maps,laws,proofs} "$out"
derive prepare proofs "$out/turn.proofs" >"$out/PreparedProofs.lean"
for file in Turn TurnProof TurnEvidence PreparedProofs BinaryReplay Full Weak; do
  lean -j1 -EhasSorry -R "$out" -o "$out/$file.olean" "$out/$file.lean"
done
SH
python3 scripts/test-structural.py
```

Expansion validates the proof maps. Selecting a consequence and checking
the final model happen separately. Compile each emitted module on its own.
The [prepared route](prepared.md) also works for these requests.

## Reading a proof

The first interpretation reverses the arguments. In the second, the
result of subtracting is bound and shifted. Even in the first image,
eliminating the outer let leaves projections from the argument pairs.

```
align undo back b pls prf prpls prprf / / b /
```

Read the four lists between and around the slashes in order. Reduce the
requested left and right terms, then the cited left and right terms.
Here both right terms already agree. On the requested left, contract a
let (`b`), enter a primitive argument (`p`) and its left component (`l`)
to take the second projection (`s`). The next step takes the first
projection (`f`) on the right (`r`). The last two reach the inner call.
Only a let needs contracting on the cited left.

* [Reduction.run](../../../SquareKit/FirstOrderReduction.lean) constructs
  a proof at each step for any primitive family and axiom table in this
  calculus. When rewriting within a pair it weakens the sibling under
  the replacement variable and proves that substituting restores it.
* [Done.align](../../../Examples/EquationScript.lean) checks that each
  pair of results agrees as typed syntax. Symmetry and transitivity
  connect the original endpoints. The same [proof transport](equations.md)
  applies to every accepted selection. Exact `send` still requires
  literal agreement.
* `derive` tries an outer contraction first, then goes under primitive
  applications and searches pairs left to right. It stops at a projection
  of a non-pair. Its bound applies separately to each endpoint. The four
  lines expand to 6, 4, 10 and 6 contractions. Six steps per endpoint
  miss the third line. Even with eight, naming `recover` in place of
  `undoMix` fails. The equation is available by symmetry and the author
  must supply `reverse`. This search neither selects laws nor decides equality.

## Checking the comparison

[BinaryReplay.comparison](../../../experiments/interpretations/BinaryReplay.lean)
uses the old job and checks the actual proof text. The six laws in the
[host proof](../../../experiments/interpretations/TurnProof.lean) are
reindexed from Boolean labels to file positions. In particular, the file
spells nested expressions using intermediate lets. There are derivations
in both directions for each of the three axiom lists. The source request
itself agrees exactly, including substitution of the open origin expression
into the first law and composition with the second. The [original client](../../../experiments/interpretations/TurnEvidence.lean)
and the emitted replay independently cover compilation.

The [edit controls](../../../scripts/test-structural.py) swap the first
two projections in the proof order. Both proofs check and report identical
axiom leaves. Replaying the first certificate against the edited file
fails. This distinguishes recorded choices without requiring an inequality
theorem for proof objects. Capturing the free input, changing the nesting,
using a wrong projection or dropping the reversal breaks a check.
The full target rejects `basic`. Removing the fixed-point requirement
in [weak.proofs](../../../experiments/interpretations/weak.proofs) leaves
a missing image for `base`. The source consequence actually fails in
`basic` at (0, 0), with values 2 and 0.

For transfer, [the independent author](../../../experiments/held-out-language/author/Trial.lean)
had selected binary addition. The [second client](../../../experiments/interpretations/plus.maps)
takes that operation and a constant into a different two-element example.
Its [right identity](../../../experiments/interpretations/plus.plan)
becomes a left identity under reversal and survives both parity addition
and union. I supplied this instantiation. It tests reuse of the operation
shape and supplies no new independent usability measurement.

## Cost and scope

The [unary script](proof-scripts.md) repaired one image by changing one
reference. Here the author keeps the intermediate equations, the two
reversals, the open substitution and the chain explicit. Expansion changes
four lines in a 42-line file (573 to 688 bytes). Reordering contractions
by hand takes one line. The original 137-line host proof also supplies
reusable lemmas and model facts. Its size measures a different task.

In one local run with other tests running, the host modules Turn,
TurnProof and TurnEvidence took 8.73, 2.57 and 1.81 seconds elapsed.
The standalone full request took 10.93 seconds, the weaker refutation
8.43. Preparing the two inputs took 3.65 and 7.77 seconds and replay
with both available took 2.20. The additional comparison with the
host proof took 2.14 seconds with imports ready. These are separate
Lean processes with one worker, profiling and object output, excluding
emission. The unary replays took 12.1–12.8 seconds in the earlier run
with different files. There is no controlled speed or productivity
comparison here. The useful gain is the ability to request, inspect
and change a proof in the file language.
