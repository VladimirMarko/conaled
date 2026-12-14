# Row author

Keep rows for finite table entry and replay. I could change the model and both images with no handwritten Lean or proof terms. I would use a shared library representation for composing named maps. The fixed two-stage job makes the author maintain two copies to compare orders. This trial alone cannot judge the typed surface.

## Reproduction and evidence

At `cf63d77f` I used the supplied `cycle.maps`, `Examples/InterpretationFile.lean` and `translations.md`. Set the cycle rows to `start 1` and `step 3 2 0 1`, leaving the second model intact. Keep the original second image block as G. For F use

```
image start
let a start
return step:a
image step x
let b step:x
return step:b
```

Save as `fg.maps`, then exchange the two six-line blocks for `gf.maps`. I compared the exchanged blocks and common table section byte for byte. Before execution I predicted 3 for FG (one step applied to G's two) and 2 for GF (two doubled steps applied to F's one). From 1 the sequence is 1, 2, 0, 3, 1, 2.

In the project shell, set `work` to the absolute input directory. Run for each order with `expected` fixed to the prediction.

```bash
set -e
for order in fg gf; do
  case "$order" in fg) expected=3;; gf) expected=2;; esac
  lake env lean --run scripts/Interpret.lean "$work/$order.maps" run begin cycle 0 0 >"$work/$order.log"
  grep -Fx "result $expected" "$work/$order.log"
  lake env lean --run scripts/Interpret.lean "$work/$order.maps" emit begin cycle 0 0 >"$work/$order.lean"
  grep -E "^theorem replay : Verified source tokens ⟨\"begin\", \"cycle\", 0, 0⟩ .* $expected :=$" "$work/$order.lean"
  lake env lean -EhasSorry -j1 "$work/$order.lean"
done
```

Both orders passed on the first attempt (exit 0). A deliberate final entry 4 in the FG step row failed before these runs with `4 outside carrier of size 4` (exit 1). Restoring 1 sufficed. The error gives no operation or cell index.

`Verified` in `Examples/InterpretationReplay.lean` checks token rows, selection, staged translation equality, display, the selected result and agreement with pulled-back evaluation for all inputs. The generator supplies the answer itself. Checking the literal against a prediction is an external step. Neither sample proves that these maps realize the intended images on every argument. The exchanged-block comparison is also external.

## Cost and next test

Existing reader, replay and CLI total 82 + 94 + 28 lines excluding dependencies. Setup used built imports. The seed has 27 rows (309 bytes). Each file has 29 rows (335 bytes), six op declarations, one program, four images and two models. Relative to the seed FG adds six lines and removes four, GF adds eight and removes six by Git diff. I edited FG once and rearranged blocks for GF. Each generated file defines source and tokens and proves one replay, 34 lines each, 1,063 and 1,101 bytes including absolute paths. Single wall times for run, emit and check were 1.49/1.45/5.94 s and 1.56/1.55/6.15 s including startup on Lean 4.35.0. These are isolated observations.

`Job` and `read` in `InterpretationFile.lean` fix the stages and two models. A small alternative would keep row entry and let two requests reference one set of named blocks with explicit expected answers. Test a shared table edit and a wrong expectation, requiring both claims to track the same data and the wrong claim to fail. No such facility was tested. I had the shared brief, repository guidance and prior unrelated coordination context, no peer reports or typed author trial. No resource changes or full build.
