# Choosing proofs for an interpretation

[Issue #951](https://github.com/VladimirMarko/conaled/issues/951)
tests a separate [proposal command](../../../scripts/Suggest.lean).
Use it to draft the two proof maps. Keep the expanded file as the
editable record of the decision. Choosing a different proof can
change which assumptions the result uses even when the equation and
all computed outputs stay the same.

## What the author controls

The author writes the maps, models, source derivation and available
proofs. Leave the two sections headed `first` and `second` empty.
The command refuses to replace populated sections. For each axiom
image it tries the following in order.

1. Try each law in declaration order, then other named steps newest
   first. Try the same references in reverse orientation.
2. Try ordered pairs of those references in both orientations. Join
   only at literally matching typed intermediate terms. A previously
   named step may already contain a long derivation.
3. For each candidate above, use an exact match if possible, otherwise
   try the existing [structural alignment](structural.md) with the
   supplied step bound separately on the four endpoints. An earlier
   aligned candidate can precede a later exact one.

The first success goes into the script. The report on standard error
shows all successes with their local axiom leaves. A vertical bar
separates proposed helper rows from each other and from the reference.
Helpers go immediately before the next stage heading. Alternatives
are relative to the current choice of earlier helpers. When editing,
keep names fresh within that stage. Forward references, name conflicts
and unproved images are rejected on replay.

The search considers quadratically many pairs per obligation before
accounting for term sizes, proof traversal or fresh names. It neither
synthesizes instantiations nor closes under newly discovered equations.
It checks the assembled rows again using `Script.read` and `certifyAll`.
The printed file passes separately through the existing
[request checker](../../../scripts/Derive.lean), including model and
goal selection. The emitted kernel proof concerns that file and the
maps. It makes no claim about the search, ordering or the report.
No new equation rule, shared client format or compiler primitive
is required.

## What changed

* **Unary client.** For `spinBack`, the first proposal cites
  `alternate`. Changing it to `flipped` recovers the original
  [explicit script](../../../experiments/interpretations/spin.proofs)
  exactly. The resulting goal uses `alternate stopped` or
  `flipBack stopped`. Both proofs check. Renaming the selected law
  leaves a stale reference. The checker rejects it even though the
  other route still works. As with [simultaneous choices](assignments.md),
  keep individual assignments available to the author.
* **Binary client.** With the original named reversals, proposals
  reproduce [turn.proofs](../../../experiments/interpretations/turn.proofs)
  byte for byte. Removing those two steps still works. The tool inserts
  fresh reversals of `recover` and `fixed`. The earlier plan naming
  `recover` directly in place of `undoMix` misses that orientation.
  Six structural steps still miss `back`, which succeeds with eight.
* **Independent operation.** The [addition client](../../../experiments/interpretations/plus.maps)
  gives exactly the expansion of the prior hand-selected plan. The
  reversed arguments turn a right identity into a left identity.
  This reuses the independent author's operation with a supplied
  interpretation. It adds no independent author timing.

## When two facts are necessary

The [split request](../../../experiments/interpretations/split.ask)
changes the unary target laws. Now `intoFixed` identifies two flips
with one application of `fixed`. The second fact, `outOfFixed`,
states the identity in the other direction. The proposal reverses it
and chains the two steps. The goal uses both and `stopped`. It also
checks the image of `twiceBack`, even though this particular goal
does not use it.

Dropping either fact leaves the search unable to supply `spinBack`.
Here the failure has a mathematical explanation. Keep the same
operation images and use a [four-element carrier](../../../experiments/interpretations/four.maps).
Flip advances around a four-cycle, zero is 0 and stop is constant 0.

| Removed law | Interpretation of fixed | Why the other law holds |
|---|---|---|
| intoFixed | Identity | Every element is fixed |
| outOfFixed | Advance by two | Two flips advance by two |

In both cases fixed is an involution. All remaining target laws hold,
yet the compiled goal gives 2 and 0 on inputs (0, 0). The counterclaims
therefore exclude derivations from the remaining laws. The three-element
test model alone would conceal this distinction. The binary
[weak request](../../../experiments/interpretations/weak.proofs)
also misses an image. Both results agree on (0, 0) in `changed`,
but `basic` separates them at that very input. Neither a failed
search nor an agreement in a selected model settles derivability.

## Author work and cost

In one local run the prepared imports were available. Each proposal
or check used a fresh `lake env lean --run` process. The last column
times a separate Lean process checking the emitted module with one
worker, profiling and object output. It excludes emission. Other
work was running. Inputs include both empty section headings.

| Client | Input bytes | Output bytes | Proposal s | Check s | Kernel replay process s |
|---|---:|---:|---:|---:|---:|
| Unary | 685 | 793 | 1.50 | 1.49 | 12.31 |
| Binary without reversals | 449 | 678 | 1.51 | 1.50 | 9.49 |
| Addition | 179 | 264 | 1.66 | 1.73 | 3.48 |
| Split | 645 | 802 | 1.61 | 1.59 | 12.71 |

The original 791-byte unary and 688-byte binary scripts checked in
1.52 and 1.53 seconds. Kernel replay for the original unary script
took 12.30 seconds. The author saved five reference lines in the
unary case, and four alignments and two reversals in the binary
case. Proposal adds a process and a review decision. Nothing here
shows faster checking or lower overall author time. For a later edit,
preserve accepted rows and repair only disputed choices where possible.

## Replay

Run from the project root in Bash. The [CLI tests](../../../scripts/test-suggest.py)
exercise stale and alternate selections, shortage of steps, fresh
names, addition and both countermodels. The following also checks
the generated certificates independently of the proposal command.

```bash
set -eu
lake build Examples.ScriptReplay Examples.ProofProposals Examples.ReplayText
python3 scripts/test-suggest.py
d=experiments/interpretations
out=$(mktemp -d)
cp "$d"/{spin,turn,plus,four}.maps "$d"/{spin,turn,weak}.proofs "$d/split.ask" "$out/"
sed '/^first$/,$d' "$d/spin.proofs" > "$out/spin.ask"
sed '/^reverse undoMix /,$d' "$d/turn.proofs" > "$out/turn.ask"
sed '/^first$/,$d' "$d/plus.plan" > "$out/plus.ask"
for name in spin turn plus split; do
  m=$name
  if [[ $name == split ]]; then m=spin; else printf 'first\nsecond\n' >> "$out/$name.ask"; fi
  lake env lean --run scripts/Suggest.lean "$out/$m.maps" "$out/$name.ask" 8 >"$out/$name.new"
done
sed '/^law intoFixed$/,/^law outOfFixed$/{ /^law outOfFixed$/!d; }' "$d/split.ask" > "$out/missingInto.ask"
sed '/^law outOfFixed$/,/^law fixedBack$/{ /^law fixedBack$/!d; }' "$d/split.ask" > "$out/missingOut.ask"
derive_cmd() { lake env lean --run scripts/Derive.lean "$@"; }
derive_cmd "$out/spin.maps" "$out/spin.new" emit goal test >"$out/Spin.lean"
derive_cmd "$out/spin.maps" "$out/spin.proofs" emit goal test >"$out/Explicit.lean"
derive_cmd "$out/spin.maps" "$out/split.new" emit goal test >"$out/Split.lean"
derive_cmd "$out/turn.maps" "$out/turn.new" emit goal changed >"$out/Turn.lean"
derive_cmd "$out/plus.maps" "$out/plus.new" emit zeroRight bits >"$out/Plus.lean"
derive_cmd "$out/turn.maps" "$out/weak.proofs" counter goal basic 0 0 >"$out/Weak.lean"
for m in missingInto missingOut; do
  derive_cmd "$out/four.maps" "$out/$m.ask" counter goal "$m" 0 0 >"$out/${m^}.lean"
done
for m in Spin Explicit Split Turn Plus Weak MissingInto MissingOut; do
  lake env lean -EhasSorry -j1 -R "$out" "$out/$m.lean"
done
```
