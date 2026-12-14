# Author trial — studio feeds

Retain groups as an experiment for editors who think in named cohorts.
Keep matrices available directly for exceptions. Adding a studio to a
shift took one membership and correctly left an already covered pair
alone. Excluding one pair took a new explanation even in my shorter
repair. For an editor who must preserve the original shift assignments,
neither repair faithfully describes the schedule.

## Intended changes and actual inputs

Before editing I recorded these allowed display indices by studio.
Studios 0 and 1 have day coverage on displays 0 through 3. Studios 1
and 2 have night coverage on displays 3 and 4. Add studio 2 to day,
then exclude just studio 1 on display 3.

| Stage | Studio 0 | Studio 1 | Studio 2 | Observed group diff from preceding intended stage |
|---|---|---|---|---|
| Start | 0123 | 01234 | 34 | |
| Add | 0123 | 01234 | 01234 | + (2,0), (2,1), (2,2) |
| Exclude | 0123 | 0124 | 01234 | − (1,3) |

Here is the starting file. All limits are full. Reset gives a simple
operation whose output pair stays allowed throughout.

```text
op reset 1
models
model studio 3
limit 3 3 3
reset 0 0 0
model display 5
limit 5 5 5 5 5
reset 0 0 0 0 0
groups feed studio display day day:night night / day day day day:night night
program clear
return reset:v
```

I wrote the three matrix versions independently. Substitute one of
these lines for the groups line, in stage order.

```text
relate feed studio display 1 1 1 1 0 1 1 1 1 1 0 0 0 1 1
relate feed studio display 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1
relate feed studio display 1 1 1 1 0 1 1 1 0 1 1 1 1 1 1
```

These are Add, a deliberately mistaken exclusion, then two successful
repairs starting from Add.

```text
groups feed studio display day day:night day:night / day day day day:night night
groups feed studio display day day:night day:night / day day day night night
groups feed studio display day early:late day:night / day:early day:early day:early day:night night:late
groups feed studio display day:shared day:night day:night:shared / day day day shared night
```

The start needs eight endpoint words with ten memberships versus
fifteen bits. Add changes one word versus three bits. Studio 2 already
reached display 3 by night. A matrix editor must account for this by
hand. Groups preserve both reasons here, though the diff prints only
the three newly allowed pairs.

Removing day from display 3 left night covering the intended exclusion.
The only diff was `feed - 0 3`. I also tried that same wrong cell in
the matrix, flipping its fourth bit to zero. The first repair split
studio 1's coverage into early and late (five words changed). The
second assigned display 3 its own group with studios 0 and 2 (three
words changed). Both expanded byte for byte to the intended one-bit
matrix edit. Neither word count is a lower bound. The shorter repair
loses day as the reason for (0,3) and night for (2,3). In
`Examples/OverlapGrid.lean`, `Groups.cell` tests existence of a shared
label. The same grid cannot tell these two repairs apart.

## Checks and recovery

In a project shell, put a stage's group file in `$g`, the independent
matrix in `$m`, and set `$out` to an existing directory. Use separate
outputs per stage. For the exclusion, also run the diff from Add to
each attempted edit by setting `$before` to Add.

```sh
lake env lean --run scripts/Overlap.lean "$before" diff "$g" clear
lake env lean --run scripts/Overlap.lean "$g" expand clear > "$out/grid"
diff -u "$m" "$out/grid"
lake env lean --run scripts/Overlap.lean "$g" emit "$out/grid" feed clear 1 2 3 1 > "$out/G.lean"
lake env lean --run scripts/Relations.lean "$m" "$mode" feed clear 1 2 3 1 > "$out/M.lean"
lake env lean -EhasSorry "$out/G.lean"
lake env lean -EhasSorry "$out/M.lean"
```

I expected absence, success with outputs 0 and 0, then absence for
state pair (1,3) and choice pair (2,1). Matrix modes were `missing`,
`emit`, `missing`. The first absence comes from the choice, the last
from the state. I also tested the first repair with state pair (1,4)
and the same choices, expecting success. For the mistaken edit,
matrix `missing` exited 1 and reported `related inputs via legal route ok`.
Group `emit` chose success automatically. Its proof could pass while
the requested edit failed. The cell diff localized the mistake.

All five expansions matched their independently written matrix files.
All eleven proofs replayed, counting both formats for the three stages,
the mistaken edit with success and the positive control, plus the
shorter group repair with absence. Each matrix proof took emission and
replay. Groups added expansion and a second file to keep available.
`Overlap.Certificate` in `Examples/OverlapSource.lean` connects the
authored rows to the matrix and its `Verified` result. An author must
still inspect the claim chosen by `result` in `scripts/Overlap.lean`.

**Next test.** Let the author specify the expected claim in group
emission. Rerun the mistaken exclusion and both repairs expecting
absence. Require refusal on the mistake and replay on both repairs,
then inspect the changed cells separately. This would catch a wrong
outcome on the selected sample without adding a new proof obligation.
It would still leave collateral changes and preservation of names to
separate checks. Before adopting exception syntax, test an editor who
must later restore the pair with both original reasons intact.

**Scope.** I had no prior role in the pilot. I saw the brief, the
original comparison guide including its earlier trial summaries, the
listed sources and tests, and no other current assessment. I compared
the five source files with local snapshot `d0e6ac7b` and used existing
builds under Lean 4.35.0 with 45 seconds per Lean command. Served model
version, effort and token accounting were unavailable. This was one
guided direct-edge exercise with known expected outcomes. It measures
edits and commands, leaving timing, unassisted discovery and multi-edge
behavior unmeasured.
