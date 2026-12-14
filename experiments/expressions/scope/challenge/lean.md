# Direct Lean author report

I first saw the change in the supplied request. My context included repository
guidance and coordination messages for other work. I had no previous exposure
to this exercise, the other solution or the reference. I used the frozen
`Direct.lean`, the protocol, project guidance and the available dependencies.
The baseline and `Examples/ScopeLibrary.lean` were untracked in the shared
checkout. Their SHA-256 hashes matched before and after my checks.

## Change and proof

I edited a copy of the baseline with a Python text replacement. The diff
adds 30 lines and removes 9. The `bind` case in `read` now evaluates the
seed in the original environment, uses it in the first pass and installs
that result for the second. Both extensions start from the same environment.
The operation combines the outputs in order. One change covers both
interpretations. As before, `lower p` produces code without either input word.
The two body calls can expand the code. I measured no cost bound and assumed
no target sharing.

The new local proof `step` in `simulation` uses the induction hypothesis for
the body under any related local assignments. It splits fresh and outer
variables. Applying it to the seed agreement and then to the first result
agreement gives the two premises of append congruence. The statement still
allows every variable type and any pointwise related assignments. The
existing `verified` proof uses `executes` and discharges the initial relation
on both slots. It still covers every source tree on those slots, every pair
of words and every typed tail. No library or compiler change was needed.

In `sample`, the inner seed is `some true` (the input y), and the body uses
`none` (u) and `some none` (t). For fixed t the two inner words are y followed
by t, then that word followed by t. The list calculation `inner` combines
them. Both `answer` and `swapped` feed the first outer result to the second
pass. Only their final append order differs. The proof of `checked` applies
`verified` directly because the independently calculated answer matches by
reduction. `hidden` uses reflexivity and `visible` uses decidable inequality.

## Checks and limits

From the repository root I ran the following command with prebuilt imports
and the cached development shell.

```sh
work=experiments/expressions/scope/challenge
time direnv exec . lake env lean -EhasSorry -j1 "$work/AfterDirect.lean"
```

The first submission passed in 1.613 seconds of wall time including startup.
There were no failed proof attempts or repairs. For a second check I piped
the same source followed by these commands to
`direnv exec . lake env lean -EhasSorry -j1 --stdin` (1.65 seconds).

```lean
open ScopedWords SquareKit.Author
#check simulation
#check verified
#check checked
#print axioms checked
#print axioms hidden
#print axioms visible
#eval run sample singleTail [false] [true] (pushTail [true,false])
#eval swapped [false] [true]
#eval run sample singleTail [false] [false] (pushTail [true,false])
```

The compiled runs preserved the two-bit word on the stack. The first output
began with 10, the swapped one with 11. The last run produced 22 zeros.
The axiom check for `ScopedWords.checked` listed `propext` and `Quot.sound`.
Both controls were axiom-free. These were focused checks against
`Examples.ScopeLibrary` in the live checkout. The coordinator handles
independent comparison, isolated replay and the full audit.

On 14 December 2026 the first recorded request access was at 20:34:25 UTC.
The first Lean pass finished at 20:34:58 and the additional checks at
20:35:07, about 42 seconds from request access. That interval excludes
initial setup before reading the request and writing this report.
