# What can a partially filled proof tell us?

Start with [relay](../../../experiments/expressions/conditional/exercise.forms).
In its outer pair, the first proposition and proof are open. The second
pair has an inferred proposition and one open proof. [Ordinary
source](../../../experiments/expressions/conditional/expected.forms) remains
an independent way to solve the problem.

A probe of all three open sites fails because the first proof lacks a
known target. Give just `(prop (P y))`. A single conditional inspection
then displays the targets `P y` and `P z`, with original source locations.
It finds `p` and `q` as direct matches for the former. Neither is the
requested transport. Supplying just a proof in the [smaller
example](../../../experiments/expressions/batch/depends.forms) exposes
the goal `Prop` for the missing proposition. That tells us its type,
leaving the actual proposition to the author.

## Two kinds of misleading success

The [controls](../../../experiments/expressions/conditional/test_probe.py)
check these distinctions using the command itself.

* Put `P x` and `u` in the connected slots, keeping the final transport
  correct. The pair disagrees with its conclusion. Reopening the proof
  remains blocked. Reopening the proposition returns a display even
  though the remaining `u` fails against the required `P y`. Reopening
  both loses the target again. A successful probe asserts no extension
  property.
* Use the right proposition but transport `u` instead of `v`. Inspection
  with the last proof open succeeds. Filling that proof correctly even
  passes a complete ordinary type check. A pin on the intended proof
  rejects the changed witness. A pin containing holes leaves those
  subtrees unprotected.

The [driver](../../../experiments/expressions/conditional/conditional.py)
rechecks all remaining goals from scratch. It preserves labels, reports
the assumptions and rejects incomplete diagnostic sets. One unrelated
error can still block the whole report. A complete request starts over
from the original exercise. Only a checked completion can publish
ordinary source, subject to the [batch file assumptions](batch.md).

## Four launches for expansion

1. Compile the proposed proof as `Project`.
2. Read its inferred arguments using the existing suggestion tool.
3. Translate the expanded source with the ordinary frontend and build
   `Expanded` independently.
4. Run [one reader](../../../experiments/expressions/conditional/PairCheck.lean)
   on the same draft and expansion and two separately imported environments.

The last step uses the two checks in
[`same_proof`](../../../experiments/expressions/reuse/Inspect.lean).
The theorem does not identify which artifacts were loaded. The driver
uses fresh directories. The reader checks each module path and the owner
of each authored declaration and restores the search path between imports.
The modules declare the same author names. Loading both into one
environment would collide. [Negative controls](../../../experiments/expressions/conditional/test_reader.py)
swap a witness only in the proposal or only in the ordinary build,
exchange directories and change the reference expansion. Each fails.
The five-launch batch route and this one produce identical bytes on
the accepted relay. Saving another launch by keeping a reader alive would
require coordination with the intervening expansion and ordinary build.

## Nine first submissions

We froze the tools and instructions before another session supplied
the [request](../../../experiments/expressions/conditional/request).
We requested GPT-6.3 Astra with high reasoning effort in nine fresh
assignments. Each author had one of three routes and one of three
histories. We stopped at first success or three submissions, allowing
up to fourteen commands. All nine produced the same 325 bytes on
the first submission. A separate grader checked ordinary acceptance
and parsed entries against the setter's explicit answer.

| Route | Supplied bytes before history | Commands | Lean launches | Feedback bytes |
| --- | ---: | ---: | ---: | ---: |
| Direct ordinary edit | 2,631 | 1 | 1 | 1,608 |
| Inspect once, edit by hand | 3,250 | 3 | 2 | 2,112 |
| Inspect once, expand and check | 3,379 | 4 | 6 | 2,312 |

Each row held for all three histories. The groups received no extra
material, the eight lines of the ordinary application error (228 bytes),
or the [rejected source](../../../experiments/expressions/conditional/failed.forms)
and that same error (554 bytes together). The diagnostic reports
`v : P x` in a position needing `P y`. It exposes the last transport
but leaves the choice between `p` and `q` unresolved. The source also
shows both propositions, a correct use of `p`, and the misleading
well-typed use of `u`. Authors with history reported cross-checking
the types. The verbal request already specified both witnesses.

Inputs include the provider excerpt, exercise, request, example and
route instructions. Feedback counts captured command logs, including
the common submit check and acknowledgment. The launch counts include
that one ordinary grader launch. Assisted authors created an empty
assignment without launching Lean, then spent one launch on the
conditional query. They were told the empty query blocks. We observed
that failure separately. Repeating it costs one more launch.

All started from the same 298-byte exercise. Ordinary editing replaces
four sites. Inspecting first adds the partial assignment (78 bytes with
digest), repeating the proposition when editing by hand. Checked
expansion grows that assignment to 133 bytes and fills the fourth site
automatically. File sizes do not measure keystrokes. Counts exclude the
existing contextual setup (six support builds), shell startup, task
guidance, reporting and test harness preparation. Lean checks the reader
source on the final launch. The replay also builds its object for audit.

The authors had prior exposure to related transport tasks. This is
one task per cell with no serving configuration verification, token
counts or isolated timings. It cannot show a causal effect of history,
model upgrades or Lean familiarity. Prefer ordinary editing here. Keep
the probe available for local inspection and use explicit witness review
where a silently changed term would matter.

## Replay

First run the [contextual suite](contextual.md#replay) in the repository
environment and assign its absolute evidence directory to `base`. Run
`bash experiments/expressions/conditional/replay.sh "$base"` from the
root. This replays the controls and checks agreement with batch.
It does not recruit authors again. In a project `lake env` shell, change
to the new output directory, put it first in `LEAN_PATH` and run

```bash
python3 -B conditional.py exercise.forms --start fills
echo '(prop (P y))' >> fills
python3 -B conditional.py exercise.forms fills
```

Both commands using the driver return 2 for open work. Continue with

```bash
echo '(proof (along A P x y e v))' >> fills
echo '(last (along A P y z f q))' >> fills
python3 -B conditional.py exercise.forms fills answer.forms --pin expected.forms
```

Expect 0 for a checked delivery or 1 for refusal.
