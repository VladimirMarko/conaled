# Two passes in forms

I started with the frozen `words.forms` and the released request. My context
included unrelated project coordination. I had no prior solution to this change,
saw no other submission or setter reference, and received no help on the proof.
I read the reader and its exports for equality, bit values, words, scoped
comparison and execution. I used Python to edit the baseline text.

## Change and proof

The blue branch of `action` evaluates the seed without a fresh binding.
It passes the first body result to `emitBoth`, which combines that result
with a second call to the same body, changing only its fresh slot.
This works for both code and words. The red branch stays unchanged.
`lower` still takes just a term. The append target can duplicate code
for the first result, so this establishes no runtime sharing or size bound.

The old local argument supplies agreement of the first results.
`emitBothLaw` takes any such related pair, uses their agreement as the
fresh slot premise of the second body call, and combines both equalities
with `bothWords`. The reader requires both first results and the proof
explicitly in `localLaw`. The existing `transfer` proof in `translated`
and the use of `executes` in `verified` needed no edits. They still cover
all terms, both arbitrary words and, for execution, every typed tail.

For the nested example the seeds are now `x` and the lifted `y`.
At outer value `v`, the inner results are `y ++ v` and `(y ++ v) ++ v`.
Writing their concatenation as `inner v y`, the two outer results are
`inner x y` and `inner (inner x y) y`. This calculation uses only words.
`checked` applies `verified` directly by definitional equality.
`swapped` exchanges just the outer outputs. Two zero bits as inputs give
22 zero bits in either order. At 0 and 1 the first block is `10100`
and the next starts with `11`, exposing the swap at the second bit.
Only `hidden` and `visible` use the reader's closed `compute` proofs.

## Checks

From the repository root with `d` set to the revision directory, using
the existing build of `Examples.ExpressionLibrary`, I ran

```sh
direnv exec . python3 scripts/forms.py emit "$d/after.forms" > "$d/after.lean"
direnv exec . python3 scripts/forms.py replay "$d/after.forms" "$d/after.lean" --explicit
direnv exec . python3 scripts/forms.py check "$d/after.forms"
```

All three passed on the first revision. Shell wall times were 0.101,
1.910 and 1.934 seconds respectively. Roughly one minute elapsed from
handoff through both checks, about a minute and a half including inspection
and reporting. The baseline had 104 lines and 6,486 bytes. The revision has
125 lines and 7,564 bytes, with 29 lines added and 8 removed.
I inspected the explicit statements and proof applications. The reader
printed axiom dependencies for 61 authored declarations. Only `propext`
and `Quot.sound` appeared. Each run through Lean issued eight unused
variable warnings, including the new constant slot proof in `emitBothLaw`.
The reader requires named binders. No failures required repair.

I changed no support files. These checks use the reader's Lean invocation
and existing imports. They leave the independent reference comparison and
any exhaustive audit to the coordinator. Both folds share the action, so
their agreement alone could miss a common error in the choice of semantics.
