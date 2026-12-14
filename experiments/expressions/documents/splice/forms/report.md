# Splicing documents in the expression reader

**Attempt 1 passed and is my selected submission.** Keep the expression
route available to authors who want to define the operations and supply
their own induction principle. For repeated extensions to this grammar
I would start with direct Lean if it passes the same independent checks.
An inductive grammar already gives a way to build a tree and induct over
it. Here I had to change even the unused parameters of skip, add and
copy, and restate six induction cases separately in each witness. My
assessment is conditional on comparable evidence and the total work of
maintaining the external clients. I have no measurements from another
author.

The strongest case for the reader is that a new operation with two
independent children required **no new library export, reader feature,
import, stack instruction or lowering proof**. The author controls which
operation consumes the two results. One five-line argument extends
preservation. The printed witness shows the choice of every operation
and proof case. Switching to direct Lean would cost a rewrite of
existing authored folds and witnesses, or a maintained encoding and
readback proof to continue serving them.

## What the check establishes

Line numbers refer to the selected `edit.forms`.

* Lines 6–26 append a distinct binary handler after scope. Both children
  receive all six handlers, including the new one. Interpreting this
  slot as a tree constructor keeps the splice visible. Lines 28–54 retain
  the old trial and supply `newTrial` and `newBuilt`. The left sequence
  copies the heading and appends 1 to the heading. The right sequence
  copies the body and appends 0 to the body. The witness uses two
  sequence cases under one splice case.
* Lines 72–88 give both actions the same `combine`. For any incoming
  page it pairs the left projection of the first child's output with
  the right projection of the second child's output, evaluating each
  on that page. This works for words and for origin/suffix rows.
  `spliceRule` at lines 138–141 quantifies over both programs and the
  document, with no generation hypothesis. `newResult` specializes
  this equation and reduces the two children. Every pair (h,b) gives
  (h ++ [1], b ++ [0]), including empty words.
* Lines 93–136 retain `Good` for every intermediate plan and document.
  In `spliced` apply both induction hypotheses to the same plan and
  document, project the first equality on the left and the second on
  the right, then pair the equalities. This is where threading the
  first plan into the second proof would be wrong. `simulation` uses
  the extended generation witness, retaining all five old cases.
  The empty suffix argument, `correct`, projection and pairing proofs,
  `translated` and `verified` carry over unchanged. The stack theorem
  still takes an arbitrary generated edit, tail type, input and tail.
* Lines 185–198 retain `checked` and define `newRun` by calling
  `machine` on the compiled example with ([1,0],[1,0]) and one stack
  word [0,1,1]. `newChecked` uses `verified` and `newBuilt` to prove
  the output is ([1,0,1],[1,0,0]) with that tail. The expected value
  shares `oneZero` and `extra` with the input. Independent literal
  checks of both helpers and execution remain important.

## What could still go wrong

Consider running the second child on the first child's output and
publishing the first child's heading with that second result's body.
This bug gives the required example because the first copy replaces
the incoming body by an equal heading. On ([0],[1]) the correct answer
is ([0,1],[1,0]) and the bug gives ([0,1],[0,0]). This is a hand
calculation. Even the correct equation for every document cannot
distinguish the chosen tree from just sequencing the two appends.
The reviewer should recover the tree separately, compare the rows
((H,[1]),(B,[0])) and their typed term, and check actual stack
execution with an independently constructed tail. For a proof on every
input and tail, compose `verified newTrial newBuilt` with congruence
of attaching that tail over `newResult`. I did not run those external
checks.

The original constructor calls, direct and row actions, compilation,
theorems and worked example remain available. A client instantiating
`Edit` at five handlers now needs a sixth. Each explicit introduction or
elimination of `Generated` also needs a splice case. In the published
`experiments/expressions/documents/author/Recover.lean`, update both encodings, both round trips,
the generation proof and the fold comparison. Recheck the dependent
clients in `Equivalent.lean` and `ExamplesCheck.lean`. Counting attempted
writes needs a case for both children. The old skip versus erased heading
write still prevents recovery of counts from final rows.

The old necessity of `Ordered` in `experiments/expressions/documents/rows/Express.lean` fails.
`splice (copy B) (copy H)` exchanges the fields. For arbitrary rows
((i,u),(j,v)), begin with `splice (copy i) (copy j)`, then append u
to the heading and v to the body. Thus every pair should be realizable.
Retain the old restricted construction for its callers, restrict old
necessity results to the old grammar, and replace the unrestricted
impossibility checks in `Controls.lean` and `ExamplesCheck.lean`.
This construction and migration are proposals outside the submission.

## Evidence and limits

All times are UTC on 2026-12-14. The baseline was
`414c2f899b238a3c910224db5aa8e1f6cad5ba9f`, Lean 4.35.0. Unchanged
practice passed at 13:34:44–13:34:46. I first read the change at
13:38:50, wrote the extension by 13:39:26, renamed the input word
before checking, and froze it after the only submitted check at
13:39:31–13:39:32. That is 42 seconds from first clock reading at
disclosure through check completion, to whole-second precision.
I inspected the saved printed declarations and diagnostics through
13:39:43. No interruptions, rejected attempts or other compilation.
The cap was eight checks and 30 minutes of active authoring. I used
the project shell, the supplied checker, local text edits including
Python string replacements, project guidance, the shared brief and
change, and the permitted baseline sources and documentation. I had
no prior involvement and received no implementation help. I did not read any other submission.
Inherited coordination messages concerned unrelated work.

The checker invocation from the repository root with the assigned
absolute directory in `work` was

```bash
direnv exec . bash -c 'lake env bash "$1/check" forms "$1" 1' _ "$work"
```

The saved input matches the editable file. SHA-256 is
`4fe84c3090f1916ccb67b19912c5e5399bd06e3225c7f34ea7260c0a225f436f`.
Source grew from 155 lines and 8,953 bytes to 198 lines and 11,408
bytes, with 55 added lines and 12 removed. Definitions grew from 54
to 62 and proofs from 16 to 21. The translation grew from 395 to
460 lines. `emit.log` was empty. `Authored.log` showed 19 unused
binder warnings versus 13 in practice. It prints no axiom dependencies
for `newBuilt`, `spliceRule` or `newResult`, and reports `propext` and
`Quot.sound` for `verified` and both concrete stack proofs.

This isolated compilation checks emitted Lean using prepared dependencies.
I did not audit the compiler or reader, measure cold replay or reviewer
time, or test the broader migration. Confidence is high in the checked
extension on this support. The comparative cost remains open. The
smallest next test is to add a second nested use of splice to both
frozen languages with no new operation, require the exact tree and
an independently checked unequal-field result, and count repeated
witness work and review time. This separates the cost per program from
the one-time change to the grammar.

Report frozen at 13:40:35 UTC.
