# Two passes through a local body

Change the meaning of every local binding. Evaluate its seed in the
surrounding scope. Evaluate the body once with the local set to that
seed, then again with the local set to the first body result. Return the
first body result followed by the second. Both passes retain the same
outer bindings. Variables and concatenation keep their meanings.

Keep the source constructors and the existing append target. Translate
each open term once, independently of the input words. Prove agreement
of the direct interpretation and translation for every term on two
arbitrary input words. Prove that compiled execution returns the direct
result and preserves every typed stack tail.

Use this source program in the revision.

```
local t = x in
  local u = y in
    u ++ t
```

Keep the baseline names and argument order for `lower`, `direct`, `run`,
`verified` and the selected term (`example` in forms, `sample` in Lean).
Define `answer x y` by a word calculation independent of the interpreters.
Derive `checked` for that term, answer, arbitrary inputs and arbitrary
tail through the general execution theorem.

Define `swapped x y` for a mistake in this program. Only the outer local
emits its second result before its first. The flow of values between
passes stays the same. Prove `hidden` equating `answer` and `swapped` on
`x = 0, y = 0` and `visible` distinguishing them on `x = 0, y = 1`.
Each digit denotes a one-bit word, with 0 for false and 1 for true.
