# One suffix, two proofs and two different outputs

**Keep named endpoints as an experimental reader aid. Let authors
select proofs independently of images in the next library trial.**
The two formats tested here can share an interpretation and show
its consequences. The harder question is whether an author can keep
two competing assignments of proofs for that very interpretation.
Both [independent authors](shared-trial/brief.md) asked for that test
after successfully changing the one shared assignment.

## One program and one equation

Start with [spin.maps](../../../experiments/interpretations/spin.maps)
and [spin.proofs](../../../experiments/interpretations/spin.proofs).
The [source](../../../experiments/interpretations/sharing/source.paths)
contains the program `move` returning `step x`. The separate proof
`goal` uses involutivity and the fixed point law. It concludes that
applying step twice to the pinned start gives the start.
[Two arrows](../../../experiments/interpretations/sharing/routes.paths)
interpret step by spin or back. Both use
[G](../../../experiments/interpretations/sharing/target.paths)
to interpret these by flip and fixed.

| Route | Middle leaves | Selected proof of the involution under G | Target leaves | move at (1,0) in test |
|---|---|---|---|---:|
| forward | spinBack, resting | flipped | flipBack, stopped | 2 |
| reverse | twiceBack, resting | fixedBack | fixedBack, stopped | 1 |

`flipped` reverses `flipBack`. Replacing that citation by `alternate`
changes a leaf without changing a single result of the program. Renaming
the proof of reversal everywhere changes a citation without changing
a leaf. The program and the law are independently selected. A proof
of this law on both paths does not imply equality of their programs.

## What gets checked

* [Book.assemble](../../../Examples/SharedPaths.lean) resolves `via F G`
  by matching the intermediate theory and the final model's theory,
  then looks up the actual operation and proof rows. The alternative
  [assemble](../../../experiments/interpretations/sharing/routes.rows)
  lists five syntax fragments and five proof fragments. It checks the
  final model's target name. Only their assembled contents need typecheck.
  Moving `op zero 0` from the end of T to the beginning of G leaves
  those contents unchanged. The structured interface rejects the move.
* Both use [readSingle](../../../Examples/InterpretationFile.lean) for
  the selected model and the old composition and term checker. All
  named sections must parse at the outer level and have distinct names.
  Unselected routes need not resolve. The selected model must supply
  the right operations, arities and tables and satisfy every target
  axiom. Both maps need a checked image of **every** axiom, including
  `spinBack` on the reverse route where it contributes no leaf.
* `Run.sound` ties the assignments, translated term display and leaves
  to the request. It uses [proof transport](proof-scripts.md) for
  compiled agreement of the two sides of the equation in all satisfying
  models at that carrier size. The program grid concerns the one
  selected model. The grid is computed by evaluation. The theorem
  identifies every valid cell with compiled execution.
* [Evidence.compare](../../../Examples/SharedReplay.lean) takes two
  replays on one list of file contents. It recovers one book and shows
  that equality of the two compiled output numbers is equivalent to
  equality of their reported cells at any valid inputs. It requires
  neither a shared endpoint nor a particular correspondence of inputs.
  The file contents fix the routes in this example. Comparing different
  carriers by numerical equality may have no mathematical significance.
  [Universal comparison](comparison.md) separately checks a relation on
  **all** primitive arguments. On the original spin job and a copy
  replacing `return spin:a` by `return back:a`, exact comparison passes
  for all programs in simple. In test, move separates the paths.

## Replay

From the project environment at the repository root, set the output
directory inside the shell. Use `ext=rows` to repeat with explicit
assembly. Each file is tokenized separately in argument order.

```bash
lake build Examples.SharedReplay Examples.PathControls Examples.ReplayText Examples.CharacterSource
dir=experiments/interpretations/sharing
scratch=$(mktemp -d)
ext=paths
shared_trial() {
  lake env lean --run scripts/Shared.lean "$dir"/{source,target,routes,models}."$ext" -- "$@"
}
shared_trial show forward move goal test
claims=(forward move goal test flipBack:stopped 0:0:0:2:2:2:1:1:1
        reverse move goal test fixedBack:stopped 0:0:0:1:1:1:2:2:2)
shared_trial expect "${claims[@]}"
shared_trial inline "${claims[@]}" > "$scratch/Pair.lean"
cat >> "$scratch/Pair.lean" <<'LEAN'
theorem both : Compared inputs Case0.selected Case1.selected Case0.answer Case1.answer :=
  Case0.replay.compare Case1.replay
theorem unequal : Case0.answer.cell 1 0 ≠ Case1.answer.cell 1 0 := by decide
LEAN
lake env lean -EhasSorry -j1 "$scratch/Pair.lean"
lake env lean -EhasSorry -j1 "$dir/Direct.lean"
python3 scripts/test-shared.py
```

`expect` checks target leaves in order (`-` for none) and row-major
outputs with the second input varying fastest. `inline` makes the same
checks before generating Lean. Neither requests a particular spelling
of the translated term or the cited proofs. The generated theorem
includes these fields. Replay uses `include_str` at the resolved paths
and checks the [inline character proof](input-cost.md) against each
whole file. Use `emit` for the original line proof. Even editing the
unused model can invalidate this witness while both expectations still
pass. Regenerate after moving files. [Separating the inputs](../dependent-elaboration-cases.md#one-large-source-equation-in-a-shared-proof-957)
made this example check at default limits. The CLI can emit larger
examples than Lean can replay under those limits.

For the stronger control use the existing job interface.

```bash
spin=experiments/interpretations/spin.maps
sed 's/return spin:a/return back:a/' "$spin" > "$scratch/back.maps"
for m in simple test; do
  args=(all)
  if test "$m" = test; then args=(separate 1 0 1 0 2 1); fi
  lake env lean --run scripts/ComparePaths.lean "$spin" "$m" 0:1:2 \
    "$scratch/back.maps" "$m" 0:1:2 move "${args[@]}" > "$scratch/Strong.lean"
  lake env lean -EhasSorry -j1 "$scratch/Strong.lean"
done
```

These are separate replays against two old-format jobs. No theorem
identifies their text with the new declarations.

## Independent trial and cost

The [structured author](shared-trial/paths.md) and
[fragment author](shared-trial/rows.md) independently replaced both
tables by one two-element model with flip exchanging 0 and 1 and
fixed acting as identity. Each rechecked both paths together, changed
one shared assignment, rejected the stale leaves and repaired one
expectation. Both replayed both versions without hand-written Lean or
changes to either route. The move outputs now differ even at (0,0).
The trial supplied both routes, so it measures adaptation after setup.

| Input | Original bytes | Single model | New citation | Emitted bytes after edit | Replay after edit |
|---|---:|---:|---:|---:|---:|
| paths | 1,572 | 1,489 | 1,491 | 6,803 | 17.6 s |
| rows | 1,723 | 1,640 | 1,642 | 7,361 | 23.3 s |

The [contract investigation](shared-trial/contract.md) found the
operation-boundary distinction and demonstrated that a changed term
can preserve both grids. The leaf lists alone also hid a renamed
citation. The authors found the failing batch omitted the query.
The three reports describe the frozen local snapshot named in the
brief. The fixtures and assembly are unchanged. Since then the report
and its theorem have gained the two assignment lists. The CLI now
prints the query, source equation and assignments and names the query
on leaf and output errors. It still stops at the first failed request.

A second measurement uses the original three-element model and
the revised interface. Each file replay includes two extra theorems
(205 bytes) as shown above. Emission includes absolute path names.

| Client | Source bytes | Emitted before additions | Emit | Check |
|---|---:|---:|---:|---:|
| [Direct Lean](../../../experiments/interpretations/sharing/Direct.lean) | 4,296 | none | — | 3.1 s |
| paths | 1,572 | 7,427 | 1.8 s | 15.5 s |
| rows | 1,723 | 7,977 | 1.8 s | 19.7 s |

These are single wall times on a busy host with dependencies built,
including Lake startup, checking with `-EhasSorry -j1` and writing an
object for the second measurement. They do not establish a speed ranking
between readers. The direct example uses literal rows for the same
images, proofs and one model, assembled by ordinary functions. Its
168 lines include the statements and proofs. It skips file identity,
route lookup and generated input witnesses. It still uses the shared
report checker. The file experiment added 179 lines in SharedPaths,
66 in SharedReplay and 96 in the CLI, plus a small model reader split.
The file path bought inspectable selection and replay against edits
at a substantial checking cost.

## Next decision

Keep the grouping check for clients that require declaration boundaries.
The row control can keep two proof assignments for G live at once,
but it repeats eight names and their order differs across the two lists.
Test a third caller selecting an alternative proof without copying G's
images. Try an ordinary function fixing the common arguments and
taking proof choices separately. Require both assignments to survive
one image edit or fail at the affected citation. Compare initial setup,
local edits and invalidation separately. The present experiment gives
no reason to privilege either reader in a language core.
