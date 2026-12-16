# Adding a scoped operation to Draw

A caller can add a symbol to [Draw](draw.md), prove its compiler law
locally and install a mixed program without changing any old definition.
The [extension kit](extension.md) supplies preservation for old programs.
[Trial.forms](../../../../experiments/expressions/author/Trial.forms)
supplies the new operation itself. It combines both actions and the
proof in `extra`, applies `extend`, and specializes `correct` at the entry.
The old kit comes from the actual TapeExample definitions.

The [change](../../../../experiments/expressions/author/request) moves
the binder to the other child. Run the first child on the tape. Save
its word and run the second on the remainder with the saved word in
scope. Return only the second result. With outer words X and Y and
a tape starting with bits b and c, the first child yields b Y.
The second yields X b Y c and leaves the rest of the tape.
A shorter tape fails. For example, X = 10, Y = 01 and tape 0110
give 100011 with tape 10 and the saved stack word 11.

There is a simpler way to get this behavior.
[Ordinary Lean](../../../../experiments/expressions/author/Reference.lean)
uses the existing `Ordinary.save`. It needs no extension. Use it for this
particular program. The independently chosen change tests the cost of
maintaining an explicit symbol when that identity matters to a client.
It supplies no evidence of an expressive gap.

## Which checks catch which mistakes

* [Intent](../../../../experiments/expressions/author/Intent.lean)
  covers the starter, which evaluates the second child first and keeps
  its word. [Change](../../../../experiments/expressions/author/Change.lean)
  checks the new action on arbitrary child handlers. It also proves the
  answer on all tapes, agreement with execution on arbitrary typed saved
  stacks and the precise installed reply.
  [Compare](../../../../experiments/expressions/author/Compare.lean)
  compares that execution with the ordinary program independently of
  the display.
* The unchanged proof `stable` uses `preserve` to show identical assemblies
  for every old two-input tree under inclusion. This compares the common
  base with each extension. It says nothing about preserving a changed
  stamp. The mixed program uses an old symbol with new child types.
  Inclusion alone only embeds entire old trees.
* In the [wrong version](../../../../experiments/expressions/author/wrong/Trial.forms),
  both handlers and the local proof keep the first word. The client
  drops the use of the fresh variable. Its own proof still checks.
  [Mistake](../../../../experiments/expressions/author/Mistake.lean)
  proves that it produces b Y X c. The two answers coincide for inputs
  0, 0 and tape 001, but the example above now gives 001101. With a
  right child ignoring the slot, the action itself still returns an
  unwanted bit. These tests distinguish local compilation correctness,
  author intent and agreement on one example.

The execution laws assume the Draw comparison and its two constant
word inputs. They do not establish work bounds or counts of physical
executions. The ordinary endpoint fixes one saved stack. An imported
library name and the five entry references alone cannot validate a body.

## What the authors needed

The brief used a local copy of the
[authoring strategy](https://github.com/VladimirMarko/conaled/issues/900#issuecomment-7770808039).

The [brief](../../../../experiments/expressions/author/design/brief),
[author](../../../../experiments/expressions/author/design/author.md),
[laws](../../../../experiments/expressions/author/design/laws.md),
[alternatives](../../../../experiments/expressions/author/design/alternatives.md)
and [decision](../../../../experiments/expressions/author/design/synthesis)
explain the choice of task. Three assessments shared earlier exposure
and a pointer to the kit. All were source assessments. The previous
DirectLayer example imports a finished operation. This pilot provides
a worked operation in the author language and tests an edit to it.
It does not measure discovery from scratch.

I froze the example, [guide](../../../../experiments/expressions/author/guide),
query and [protocol](../../../../experiments/expressions/author/protocol)
before another session chose the request and
[oracle](../../../../experiments/expressions/author/oracle).
Two fresh contexts were requested as GPT-6.3 Astra high with Lean
4.35.0. Both authors reported related exposure and familiarity with
binding. Both could edit the trial file and run the ordinary checker
up to three times. One could additionally ask twice about one proof goal.
The guide and option describe private trial commands. Use the public
commands below to replay the results.
The authors were instructed to stay within their assigned files and
commands. They shared a checkout.
Actual routing, token counts and timing are unknown.

| Author | Shared bytes | Extra instructions | Query JSON | Submissions | Repairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Guide](../../../../experiments/expressions/author/plain/report.md) | 7858 | 0 | 0 | 1 | 0 |
| [Guide and query](../../../../experiments/expressions/author/assisted/report.md) | 7858 | 252 | 1073 | 1 | 0 |

UTF-8 counts cover one reported read of the 4,641-byte example,
2,459-byte guide and 758-byte request. They exclude authority,
coordination, shell messages, checker output and edits. The assisted
author used the query once to confirm a planned term. Neither reported
missing a declaration. The [plain](../../../../experiments/expressions/author/plain/Trial.forms)
and [assisted](../../../../experiments/expressions/author/assisted/Trial.forms)
answers were byte-identical at 4,689 bytes. Each touched six declarations,
adding ten lines and removing eight. The layout affects both the depth
and constructor. Execution order and retention recur in both handlers
and the application of the local law. Finally the client changes.
All 37 library bindings and 11 project imports were supplied. Writing
the example itself took a correction from `Small` to `Large` for the
tree type. The agents inherited that correction and the proof pattern.

Keep the library and example. Keep the query optional. It answered a
specific question about an applied type, with no observed reduction in
repairs. A better next test would withhold the matching proof pattern
and vary the required composition of laws. Reassess before adopting
a larger search interface or making a frontend choice.

## Replay

From the project shell run

```sh
bash experiments/expressions/author/replay.sh
```

The first line gives the evidence directory. Set `out` to it.
The standalone reference works without any author modules.
The project reader checks the five entry references and ordinary
replay separately from the query.

```sh
export LEAN_PATH="$out/base${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --run "$out/base/Reference.lean" 10 01 0110
python3 scripts/forms-project.py run "$out/plain/Trial.forms" test 10 01 0110
lake env python3 experiments/expressions/author/project_goal.py "$out/open/Trial.forms" then_ok
```

The [query](../../../../experiments/expressions/author/project_goal.py)
expects trusted local libraries and a project using the expression
library. Replace the entire proof body with one label such as `?step`.
Select a library or project alias. The command checks providers and
rebuilds the imported Forms modules in a temporary directory. A draft
must fail only at the designated goal. The signature comes from a
separate check of the selected declaration within the draft module.
The project digest covers the translated draft with a temporary marker
in place of the label, plus its imported Forms units, including their
source hex. Changing the label alone need not change this digest. An
unused addition in a reachable Forms dependency does change it. It
excludes external Lean library contents, tooling and environment.
Recompute on each request. The diagnostic provides no admission
or proof of solvability.
