# Explaining a submitted composition

The [inspection command](../../experiments/expressions/explanation/explain.py)
for [#1346](https://github.com/VladimirMarko/conaled/issues/1346)
has two small input languages. A word builder exposes operand order.
A query plan exposes a checkpoint, the final value and the calls made
to obtain it. The caller selects what matters.

## Replay

Run from the repository root in the development shell.

```bash
d=experiments/expressions/explanation
python3 "$d/explain.py" "$d/word.json"
python3 "$d/explain.py" "$d/calls.json" --view detail
bash "$d/replay.sh"
```

The last command rebuilds the word dependencies, checks both support
files, generates and checks fifteen clients, audits the seventeen modules
and tests a false proof label. Save the first evidence directory as
`out`. To inspect a new input, use a fresh alphabetic Lean file name
and check it in the same environment.

```bash
base=$(sed -n '1s/^Evidence in //p' "$out/words.log")
python3 "$d/explain.py" "$d/word.json" --view detail --emit "$out/MyCase.lean"
lake env bash -c 'cd "$1" && LEAN_PATH="$1:$2:$LEAN_PATH" lean -EhasSorry MyCase.lean' _ "$out" "$base"
```

The command prints JSON. The brief reply is a suggestion. The generated
Lean file shows the reconstructed inputs and the claims being checked.
Compare those inputs with the submitted file. Parsing, path display,
choice of claim and fidelity of the text to the proof remain outside the
kernel. Saved Lean evidence needs no proposal engine. The logs include
axiom reports. The fixture audit covers the original generation, excluding
a later ad hoc inspection.

## Find the disagreement

In [word.json](../../experiments/expressions/explanation/word.json),
the outer roll takes the result of the inner roll and c. It puts c
first. The inner roll puts b before a. The word is cba. With only
`tree` present, inspection stops at the meaning and dependencies.
With claims at the root and at child 1 the first failure is at 1.
The claim there says ab. The supplied inputs a=00, b=01, c=10 give
0100 at that child. The window 0001 admits the required result 0001.
Even a factor reader can distinguish them.

[Meaning](../../experiments/expressions/explanation/Meaning.lean)
interprets each submitted gate and derives a word expression. `law`
composes the gate equations. `faithful` connects the result to the
[existing stack compiler](language-programme/projects/words.md) on
projected inputs. Each emitted child has an equality locating it in the
root. The detailed reply gives both argument words before the local
equation. The check normalizes concatenation for all three binary words.
For unequal orders, distinct fixed-width codes separate the strings.
`separates` uses the required output as the window via `test_exact`.
The generated counterexample is checked for that particular window.

Claims are nonempty words over abc. Empty path means root, then 1 means
left and 2 right. Visit claimed gates in left-to-right postorder, then
check pins in file order. An author can change the inner gate to carry
or keep roll and exchange its children. Both repairs satisfy the same
claims and root pin. If the reader only needs length, the original
mistake disappears for all inputs by `masked`. A different decomposition
can locate a different first dispute. There is no minimality or unique
cause claim.

At a carry site, `carry` uses `Segment.carry_read` and `indirect`
uses the same statement obtained by calling `roll_read` on exchanged
arguments. A pin refers to that source label, which is retained as data.
Lean proof equality cannot recover a selected label. The `Stale` client
has the right order and a different label. `Force.log` records rejection
when the generated inequality is replaced by equality. This extends
[role inspection](language-programme/projects/words.md) to selected
equations for this grammar only.

## Why this checkpoint, and can we eliminate a read?

[Receipts](../../experiments/expressions/explanation/Receipts.lean)
uses the [three joined choices](joint-choices.md) and the
[observation permissions](observation-requirements.md). Each original
request has a five-token limit and one external call available. The
required reader projects from the encoded pair (n+2,n+1). Only `saved`
passes all three tests. The other two return raw numbers. Each emitted size comparison checks
that the selected row has producer `checkpoint` and reader `project`. `only_saved`
carries the same witness through the intermediate equation, relative
code, size and call count. This is feasibility among three rows. There
is no claim of global optimality.

`expansion` expands the selected code into a plan. After projection
`exposed` reduces it to one read. For input 2 the checkpoint encodes
(4,3) and the answer is 4. The following comparisons concern the plan
**after projection**. They do not promise two stored checkpoints or
quote the emitted size of an optimized pair.

* [calls.json](../../experiments/expressions/explanation/calls.json)
  adds two answers at input 2. Copying the number gives eight with one
  read. Repeating the producer gives eight with two. `Runs.repeat_iff`
  permits replacing one by the other exactly when the view equates the
  logs with that answer. The count observer retains the value too.
* For inputs 2 and 3, `swap` preserves nine and two calls.
  `Runs.swap_iff` compares the concatenated logs. Swapping fails for
  the transcript observer. The equality of results relies on feeding
  the continuation the original argument positions.
* Omit `observe` to leave permission open. The size routes require the
  fixed deterministic plus-two oracle and a write-only transcript.
  The separate `force` case uses one input and the value view. Requiring
  a discarded query before delivering successor is safe with `twice`.
  Change `model` to `empty` and the demanded successor still returns
  while the eager plan has no completed result. The missing premise is
  termination at this input, by `Plan.force_iff`.

These are comparisons of successful observations in the indicated
direction. Cost is a logical count. The Python execution view uses
concrete arithmetic and lists. It needs neither proof search nor a
classical choice operation. In this replay the word law and stack
theorem report propositional extensionality and quotient soundness.
The checkpoint and permission proofs also report classical choice in
their transitive closure. This is a dependency report, without any claim
that a classical axiom is necessary for these statements.

## Matched repair trial

The trial used three fresh Codex subagents with the session default
model, no model or effort override and no inherited conversation. Exact
model build, sampling settings, reasoning effort, elapsed times and token
counts were unrecorded. Each had one JSON submission with no feedback,
only the prompt, task authority guide and supplied view allowed. No Lean
execution or library browsing by authors. The harness used Lean 4.35.0,
checkout `f4e48e864012d12b5c7faa8434be759c92ab223c` plus the experimental
files. Replay reconstructs the supplied views, including the earlier
brief wording in `trial-brief`.

Three fresh agent contexts each received the same task and one view,
with no prior attempts or source access beyond the view and task authority.
The [fixture](../../experiments/expressions/explanation/test_explain.py)
uses a larger tree than word.json. Require caabc at the root, ab at
11 and the indirect witness at 1. Change only gate labels. In the same
submission choose between sharing and swapping the two equal requests
while preserving the sum and count. The prompt included the allowed
labels, path convention and meanings of the two proposed edits.

| Supplied view | Extra UTF-8 bytes including newlines | Attempts | Unnecessary submitted edits |
|---|---:|---:|---:|
| First dispute and query decision | 401 | 1 | 0 |
| Component law summaries | 365 | 1 | 0 |
| Ordinary example results | 170 | 1 | 0 |

Each submitted `1 → indirect`, `11 → carry`, and `swap`. All three
changes are forced up to the choice of a forward equation at 11.
There were no failed submissions. We did not observe private reasoning.
The brief view points to the order error but leaves the separate pin
to the caller. The law summaries are a fixed lookup table. Execution
alone cannot distinguish the two carry proofs. The trial brief mislabelled the checkpoint
producer as the reader. This limits the comparison even though the edit
request fixed both. After review the corrected brief is 422 bytes and
the detailed view is 1,679 bytes. Neither corrected view was retried
with authors. These figures exclude the common prompt and
environment. One task per context cannot rank the views.

The library setup reused the factor, compiler and oracle proofs plus 165
lines of new Lean support. A shared checker and presenter used 206 lines
of Python, excluding the tests and driver. The identical submissions
needed one distinct replay. The disputed word and sharing files total
3,207 bytes of Lean, the two repaired files 2,302. Checking all controls
used fifteen generated modules, two support modules and an audit of 239
kernel-safe declarations, then one expected rejection. These are work
and context counts, independent of host speed. Keep the brief and
expanded views available, and ask for a reader or witness pin when the
author needs a decision about intent.
