# Checking a group of proof edits

For three related goals, try one inspection followed by ordinary editing.
Use the [batch command](../../../experiments/expressions/batch/batch.py)
when the author wants a checked expansion or a single comparison with a
reviewed file. Keep it optional. A direct solution can be much cheaper.

## What is shared

The [previous command](contextual.md) accepts one explicit term against a
file digest. Here one template holds that digest and one row per label.
Reorder the rows freely. Each label needs exactly one term with no holes
or inference requests inside it. Insert all terms at disjoint original
spans before checking. A repeated local name has its meaning at that site.

Inspection computes the longest ordered prefix of displayed names and
types common to the goals. This saves text only. Two scopes displaying
the same binders need not share variables. The probe checks local
matches separately, and can fail even on a repairable draft. In
[dependent](../../../experiments/expressions/batch/depends.forms), the
proposition of the first witness is itself missing. The incomplete
probe cannot determine the goal. An author can still submit both the
proposition and the proof against the file's SHA-256. Changing just the
proposition from `P x` to `Both (P x) (P x)` makes Lean reject the
unchanged witness `u : P x` at the new expected type.

The complete proposal goes through the existing argument expansion,
ordinary recheck and inspection. An explicit universally quantified
argument used to block the suggestion collector even with all its
binders supplied. The first under-binder control exposed this, and the
first independently supplied pilot needed the same case. Now the collector
skips fixed quantified arguments after the driver excludes inference
inside them. This repair preceded the second task and all six author runs.

Check the original bytes again before publishing a complete new file
by an exclusive hard link on the destination filesystem. Rejection leaves
no partial output. Existing files are never replaced. This assumes
stable inputs, a local filesystem supporting links and ordinary cleanup.
There is a race between the final read and the link, and no durable
transaction over the inputs. The digest covers the draft alone.
A separate optional `--pin` compares the expanded syntax with a
reviewed reference, reporting any wildcard spans left unprotected.
In the relay control a transported proof can take the place of a local
of the same type, passing the unprotected check but failing exact review.

## Measuring the edits

After fixing the pilot, we froze the commands, instructions, example,
grader and allowed vocabulary. A separate session supplied a new
[exercise](../../../experiments/expressions/batch/choose.forms),
a request, a failed answer and an expected proof, sending hashes only.
Use the function argument for the last step. Transport the second source
witness first and retain the first intermediate witness second. Fill
with bare names and make the inferred proposition explicit.

At 7:38 h is available in addition to r and s. At 8:40 p and q both
fit. At 8:48 only r and s fit. The author needs h, q and r, with
`(P y)` inferred at 8:11. The same spelling on a different revision
does not license reusing these coordinates. The
[rejection](../../../experiments/expressions/batch/rejected.forms)
shows the right h, r and proposition but tries an intermediate witness
where a source witness is required. The ordinary diagnostic gives
the type mismatch and a location in generated Lean.

We requested GPT-6.3 Astra with high reasoning effort for six fresh
authors. Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) checked
the entries. Actual model settings, token counts and elapsed times
are unavailable. Each author had up to fourteen
commands and three submissions, stopping on the first acceptance.
The grader checked ordinary source and compared parsed forms against
the [answer](../../../experiments/expressions/batch/chosen.forms).
Each started from the exercise. Three additionally saw the same rejected
attempt and its real diagnostic (1953 bytes total). That input reveals
several correct choices. It tests the effect of receiving a previous
attempt, without isolating the effect of negative feedback alone.

Every author passed on the first submission, with no rejected edits
of their own. All three given the history said they used it.
Within each row the counts were identical with and without history.

| Route | Input bytes before history | Commands | Lean launches | Output bytes | Full common contexts in open reports |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 2878 | 1 | 1 | 2000 | 0 |
| Per site | 3078 | 5 | 9 | 4486 | 6 |
| Batch | 3122 | 3 | 7 | 2613 | 1 |

Inputs count the supplied instructions, request, provider, example and
exercise. Output counts command feedback including the common 2000
bytes from submission. Commands count trial CLI calls only. File reads,
shell work, explanations and inherited context are separate. Authors
had been exposed to related witness exercises, Lean idioms and file
hashes including the answer digest. This allowed recognition of exact
bytes. None reported having seen the new answer text in advance of the
trial materials. No time, token or model comparison follows.

Ordinary editing replaces four expressions, repeating the proposition.
Per-site edits carry three digests and produce two intermediate files
of 393 and 388 bytes. Batch edits supply three terms in an 88-byte
template, 94 bytes when filled, and keep the generated digest.
Both tools expand the inferred argument. All finish with the same
383-byte source. Both assisted routes start with six support modules
compiled in advance on top of project dependencies. The counts measure
Python launches of Lean, directly or through Lake, after this setup.
Expansion takes five launches for proposal, suggestion, explicit
project and two inspections. This takes most of the work even after
sharing the display. One inspection then ordinary editing would take
two launches and 2413 feedback bytes using the batch display, while
leaving expansion to the author. This is a mechanical comparison only.

## When a proposal fails

Replaying the bad witness adds one Lean launch for ordinary editing,
one for the second per-site edit or one for a batch rejection. With
`--diagnose` the rejection costs four launches instead. On failure to
elaborate the proposal the driver keeps the ordinary error excerpt and
tries reopening each site alone. In this case it identifies the early
site, its original position, proposed term and required type. For
interacting failures these probes need not isolate any single culprit.
Use them on request. The stronger case for joint checking is a complete
solution whose intermediate drafts would fail inspection.

## Replay

In the project shell run the [contextual replay](contextual.md#replay).
Set `base` to its output directory. Run
`bash experiments/expressions/batch/replay.sh "$base"` from the root.
The comparison prints tool, status, launches, feedback bytes and
occurrences of the first context entry, including ordinary signatures.
It omits the nine-byte trial grader acknowledgment. Set `out` to this
new replay directory. In a project `lake env` shell with that directory
prepended to `LEAN_PATH`, change to it and run

```bash
python3 -B batch.py choose.forms --template fills
```

Expect exit 2. Keep the digest and change the rows to `(late h)`,
`(early q)`, `(saved r)`. Then run

```bash
python3 -B batch.py choose.forms fills result.forms --pin chosen.forms
```

For a submission, exit 0 gives ordinary checked source. Exit 1 refuses
the proposal or reports a usage error. Help exits 0. After the trials
we changed malformed command lines from exit 2 to 1 to reserve 2 for
successful open inspection. The recorded trial commands were valid.

After the trials the discovery command also switched to selecting a
label directly in the shared probe. This removes the need to parse
wrapped display text to find a context boundary. The discovery replay
checks the wrapped predicate named `matches` and multi-goal selection.
