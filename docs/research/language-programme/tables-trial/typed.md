# Typed author

Keep the typed route for composing named maps and stating expected
results. Retain raw entry pending a separate comparison. I wrote the
table and both maps once, changed the order in two claims and needed
no new host code. I started with the supplied working example, grammar
and library. I had no prior role in this experiment and saw no peer
results. I tested only this interface.

## Prediction and check

From 1 the successive points are 2, 0, 3, 1, 2. By `stages` in
`Examples/ExpressionLibrary.lean`, `after F G` applies F first.
G keeps F's one step and supplies two at the root, giving **3**.
F doubles G's two steps and supplies one at the root, giving **2**
in reverse order. I recorded these predictions before running.
Both equalities passed as written. Lean printed the selected images,
including implicit binders on the arrows, and reported only `propext`
for each result. These are evaluations of translated start at the two
fixed environment inputs 0, 0. The checks alone cannot identify the
maps. For example, adding four outer steps to F's root would leave both
observations unchanged by periodicity. This last argument is on paper.

## Effort and recovery

At snapshot `cf63d77f9c3cfd51911d869386ebf8267f8becd1`, setup included
a built library (106 lines in ExpressionLibrary), a 146-line translator
and `cycle.forms` (31 lines, 1,519 bytes, 13 definitions and 11 proofs).
The final `new.forms` has 24 lines, 979 bytes, 21 imported names,
12 definitions and six proofs. The diff adds seven lines and drops
14, including removal of unrelated claims. I edited two import lines,
replaced the model and three map helpers with the model and two maps,
kept the result helper and wrote two new claims. The two images
`(up constant (root constant))` and `(up unary arg)` each appear twice.
Each claim spells out its order once. All six proofs take just
`compute` each. Four are inherited bounds proofs in the 12 lines
(388 bytes) naming indices, checking bounds and packaging points.

I omitted the last `b` in `choose d c a b`. Check exited 1, reporting
a two-argument function where a unary one was needed at generated
`<stdin>:89:42` (source line 18), then two failed reductions.
Restoring that one argument passed. I removed an unused `Code` import
and checked again. From the project shell with the final source in
`$work`, all three commands exited 0.

```sh
python3 scripts/forms.py check "$work/new.forms"
python3 scripts/forms.py emit "$work/new.forms" > "$work/Final.lean"
python3 scripts/forms.py replay "$work/new.forms" "$work/Final.lean"
```

Final wall times were 1.66, 0.03 and 1.70 seconds in one warm run
(Lean 4.35.0, single job, unchanged budgets). Replay compared all
6,780 bytes (116 lines, including a source string and 18 translated
declarations), then Lean checked them. The two check logs matched.
This assumes the existing build and translator. No translation proof,
full audit, setup timing or productivity comparison was attempted.

## Next test

The grammar excludes numeric literals. The library fixes four points
and the two operation contexts. Its `entry` theorem supplies lookup
correctness for tables built this way. The mathematics of composition
does not force repeated index declarations. Try exporting the four
checked points as library names, leaving `checked` available. Repeat
on an unseen four-point model, then try five points and count new
host work separately. This would distinguish reduced setup here from
the ability to define a new carrier.
