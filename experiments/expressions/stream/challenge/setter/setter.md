# Pulse setter record

The public file is `request.md` only. Keep this report and
`Reference.lean` private until both submissions are saved.
I used the supplied directory for baseline `56403bbbdd1ae95f480c8f0abd7007fd2bb07c02`.
The coordinator provided the frozen setup and protocol. My context
included prior coordination messages for the wider programme. I read
the supplied direct and project baselines, repository guidance, the
project documentation including the earlier alternation proposal,
and relevant tool and library sources. I had no submission, author
contact, delegated assistance or prior solution to this change.
Runtime configuration was not assessed. Approximate elapsed time
was five minutes including reading, checks and the handoff, from
about 13:51 to 13:56 UTC on 2026-12-15. No trial cutoff was supplied.

## Choice and feasibility

The accepted words are precisely strings of zeroes. Each token is
empty or a zero and a star of singleton zeroes followed by the empty
token witnesses every such string. Counting other symbols or
switching only after a one would be invisible. Pulse counting forces
a change in the memory carrier of the exposed two-state policy.
For any deterministic policy of the supplied shape, the empty word,
`0` and `00` require distinct states. The middle case immediately
selects right. The two left cases give opposite answers after another
zero. `PulseReference.distinct` proves this from exact word selection
alone, using `LanguageWitnesses.choose_eq` from `PolicyTest`. No lower bound on all possible
parser representations follows.

In direct Lean the machine accepts any small state type. On the
project route `Examples.WordLibrary` exposes `Product`, `make`,
`left`, `right` and `byBit` through `Examples.ExpressionLibrary`.
Two bits have enough codes, and bit elimination can tabulate the
transition and output on every code. `Adapter.build` and `sound`
are polymorphic in this state and use the existing exact tree.
Neither route needs a new host service. This is a feasibility argument
based on the signatures, with the old programs run on each route.
I did not implement either submission.

## Independent checks

`PulseReference.run` uses `fromStart` with an independent whole-word
calculation. It counts leading zeroes in the reversed word, takes
the remainder modulo three, and applies the tag to the prescribed
parser decision. `phase_snoc` checks both updates. To compare an
installation, prove the three premises of `agreement` for its actual
initial state, transition and observation. Relate a reachable state
to its residue, then rewrite its entry law by this selection equality.
That tests the entire returned residual at arbitrary requests.
The proof includes a reset after a one. Parser outputs alone cannot
verify that transition because every word containing a one rejects.
Check it on the policy directly, including `0010` ending in phase one.

* The public case `3 0 00` goes from right with no factors to left
  with factors `[1, 1]`. Both last tokens have size one. The old
  parity baseline gives right on resumption.
* The private case `4 00 00` goes from left with factors `[1]` to
  right with `[1, 1, 1]`. Both last tokens again have size one.
  The incorrect policy pulses just once per run. It passes the
  public pair and the private prefix but returns left on resumption.
  Starting again on the second chunk alone would also choose left.
  `wrong_machine` realizes this comparator as a deterministic counter.
  `recognition` proves identical Boolean tests on every word since
  both decisions inhabit the same grammar and erasure gives its
  recognizer.
* `memory` asks a further nonempty suffix although the request's
  display suffix is empty. `budget_controls` covers the exact limit,
  exhaustion on prefix or suffix, and rejection within budget.
  Records are checked at fixed words. `PrefixTrial.inspect_injective` from `Recover`
  justifies that observation for this grammar.

## Reproduction

From the repository root, with the supplied oleans in place, run

```sh
W=.git/conaled/tasks/1109-stream/setter-work
direnv exec . lake env bash -c 'cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" && lean -j1 -EhasSorry Reference.lean' _ "$W"
direnv exec . lake env bash -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  {
    cat Reference.lean
    for n in recognition visible_result visible_wrong hidden_result hidden_wrong hidden_separates budget_controls memory phase_snoc reset_control agreement wrong_machine distinct
    do echo "#print axioms PulseReference.$n"
    done
    for w in visibleCase hiddenCase
    do echo "#eval IO.println (PrefixTrial.showResult (PulseReference.run PulseReference.$w))"
    done
  } | lean -j1 -EhasSorry --stdin' _ "$W"
```

Both checks passed. The named theorem reports contain only the
allowed axioms. This was a focused check on the provided dependencies,
without integrated candidate verification. I ran the two public
command patterns with the original `Direct.lean` and `Stream.forms`
entry `stream`, using this directory for temporary files and disabling
Python bytecode writes. Both produced the old parity output.

In developing the checks, simplification alone solved the modular
update, so I removed a redundant arithmetic tactic. I renamed the
case constants after an ambiguous interactive `hidden` reference.
A first lower-bound proof used a missing Boolean disequality name
and manual case splits. I reversed the equality and used the supplied
`choose_eq` to derive all four tags uniformly. No policy changes
were made in response to the checks.
