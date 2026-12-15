# Choosing what to leave out

An author replaced one of two interchangeable witnesses in a pointwise
proof. Both Lean builds succeeded. Checking against the original proof
identified line 18, column 14 of the shorthand, the second witness of
the first crossing. Restoring one name repaired the disagreement. Both
proofs had the same type, so type checking alone could not decide
which one the author meant.

Keep individual omissions and ordinary applications available. The
[trial](../../../../experiments/expressions/omit/) gives authors a
way to name a recurring pattern of omissions as well. Retain this as
a prototype. We found a modest saving when several proofs shared just
two patterns, a loss for every first use and no compelling reason to
change the language core.

## A library entry

The ordinary equality chain takes a type, three points, then the two
equality proofs. An author can ask for inference of the first four.

```text
(omit join chain guess guess guess guess first next)
```

For proofs h and k, both `(via join (first h) (next k))` and
`(pos join h k)` give `(chain guess guess guess guess h k)`.
Callers can instead write any individual argument. In the changed
proof below, one occurrence needs both endpoints.

The [producer](../../../../experiments/expressions/omit/omit.py) emits
an ordinary assistance draft. The separate
[checker](../../../../experiments/expressions/omit/verify.py) walks
the original forms and draft together. It compares the declaration
order and all untouched terms, checks the declared target and slot
count at each use, and recursively compares the explicit children
in order. Reordered labels fail before inference. Role names are local
to the pattern and introduce no term binders. Patterns apply in proof
terms only. The ordinary frontend checks name ownership, including
collisions with globals. This optional interface reserves via and pos
alongside the assistance marker guess.

A pattern describes an application prefix. Its target must already
be visible. The trial checks its typing at use. It makes no claim
about unused patterns or saturation. Both Python paths share the forms
parser. There is no kernel proof of this source comparison.

The [earlier contracts](../reuse/README.md) start at the draft.
Lean suggests arguments, the reader recovers ordinary syntax where
possible and the original compiler builds it separately. Both loaded
projects are inspected against the same expansion. An optional
independent reference also checks the exact ordered entries and names.
Only the latter can detect a legal choice that the author intended
to exclude. A reference supplied from scratch is a second proof to
author. The four earlier proofs already had one.

## Comparing four proofs

These are normalized ASCII bytes. Each cell includes the proof body,
a space between adjacent terms, all necessary new pattern or wrapper
declarations and one newline per new declaration. The unchanged
theorem header, closing parenthesis, final newline and earlier file
prefix are omitted in this table. The replay also counts whole files
and identifier occurrences. The two change proofs use different
principles and are alternatives.

| Proof | Explicit | Wrapper | Individual | Labelled | Positional |
|---|---:|---:|---:|---:|---:|
| Cancellation | 129 | 239 | 149 | 272 | 220 |
| Change by induction | 736 | 717 | 662 | 798 | 747 |
| Change by uniqueness | 324 | 583 | 307 | 467 | 407 |
| Recover | 600 | 827 | 252 | 384 | 302 |

The [ordinary wrappers](../../../../experiments/expressions/omit/wrappers.forms)
specialize reversal, a repeated fold, a preservation step and fusion
on words respectively. Each wrapper changes the proof tree. Its body
and use are checked against their own explicit file. Literal substitution
in these particular instances also recovers the original proof syntax.
This is a useful control for local definitions. We did not search
for optimal wrappers. For induction, the fold abbreviation saves
180 body bytes across six occurrences and costs 161 to declare.

All assistance variants use the same individual choices. With separate
setup for each proof, even the best subset of the six
[patterns](../../../../experiments/expressions/omit/roles.forms) uses
none. For recover, for instance, the positional body takes 130 bytes
against 252 individually, but its three entries cost 172. Each of the
two applications of the author's own fusion law keeps its assignment,
preservation proof and tree explicit.

After freezing the transfer trial, we added a sensitivity check to
the case generator. It reproduced the original 29 files byte for byte
and added four proofs. Count all four theorem declarations, sharing
each identical setup declaration once. This is an accounting exercise
across projects, including two versions of change. We have not merged
their namespaces.

| Strategy | Setup | Total bytes |
|---|---:|---:|
| Explicit | 0 | 2618 |
| Wrapper | 889 | 3195 |
| Individual | 0 | 2199 |
| Labelled | 376 | 2536 |
| Positional | 376 | 2291 |
| Selected positional and individual | 111 | 2151 |

Enumerating 64 subsets and replacing every matching application with
the selected positional call gives the last row. Only join and mapEq
remain. A difference of 48 bytes is sensitive to the spelling of
names, the cost of imports and the mix of clients. No inference effort
was saved relative to the individual draft.

On the uniqueness route, omitting every chain endpoint first gave
a legal composition through afterMap. The original reference used
nested applications. The diagnostic locates arguments 2 and 4 of
join and also displays the enclosing fork proof. Restoring the
endpoints locally keeps all other choices. The comparison for
diagnostics treats curried application grouping uniformly. It relies
on corresponding slot positions and is intended for local repairs.
A changed declaration layout can defeat that alignment.

## Independent assessments and transfer

Three independent assessments of the [proposal](brief.md) preceded
implementation. The [semantic assessment](semantics.md) called for
separate draft checking and distinguishing conversion from reference
identity. The [author assessment](author.md) questioned whether labels
could earn back setup. The [alternatives assessment](alternatives.md)
proposed a positional control and ordinary specialization. All three
completed. We kept the separate check, tested both call forms and
charged full setup. The selective result above is the narrow case for
retaining positional calls. Labelling every use was more expensive.
Nothing here rules out an ordinary library with different abstractions.

After freezing the interface, examples, scoring and
[protocol](transfer/protocol.md), the author assessor took a
[new problem](transfer/problem.md). The
[assessment](transfer/assessment.md) records prior exposure and
[reading predictions](transfer/reader.md). This was a new client
for a participant already familiar with the design. It measures one
agent's work. No blind population comparison was made.

The author defined cross, used it twice under a binder and reused
join. Whole files took 674 bytes explicitly, 686 with guesses, 734
positionally and 789 with labels. With join available the positional
version still cost 681. The new entry costs 58 bytes and saves 51 per
similar body relative to explicit source. A second such body could
pay for it. The exact reference, if newly authored, costs another 674.

After review I added a separate ordinary control. The pointCross
wrapper applies two function witnesses at the same argument. Its
declaration costs 253 bytes and two calls reduce the body from 124 to
102 bytes. The file takes 905 bytes. Inlining both calls recovers the
original body exactly. Replay checks the wrapper as its own ordinary
reference. This control was mine and leaves the five recorded author
offers unchanged.

Review also uncovered a diagnostic error when the reference grouped
the same application differently. The revised comparison maps source
slots onto the flattened arguments before comparing. It tracks
individual guesses by the start of their enclosing application and
their argument number, including when mixed with positional calls.
The added replays check the witness under a regrouped chain and both
converted endpoints. These changes followed the author trial.

The [inputs and original counter](../../../../experiments/expressions/omit/transfer/)
correspond to the [measurements](transfer/measurements).
Across [five offers](transfer/attempts), the only failure was the
planned witness change. The [repair](transfer/repair.diff) restores
the labelled source. The diagnostic suggests an explicit application,
which is more work than needed for an already explicit witness.
This points to an opportunity for local choice checks. The role name
reverse helped identify the slot, but the author still consulted the
definition to determine which direction it meant.

## Replay

Run `bash experiments/expressions/omit/replay.sh` in the project
shell. The printed temporary directory holds the support modules,
forms and separate build and inspection logs. To try an input, append
its path and the flags from the protocol. The [original route](../reuse/README.md)
remains available independently.

The public CLI suite covers malformed roles, order, shadowing, binder
types, tampered drafts, wrong witnesses, grouping, unresolved holes,
type errors and inferred functions that lack an ordinary rendering.
The comparison checks labelled, positional and selective outputs against
the same individual draft before running one offer per distinct draft.
The unmodified compiler processes expanded forms. Wrapper controls go
through the same pipeline with no guesses, so they pay inspection costs
an ordinary build could avoid.

On one serial run, draft expansion and checking alone took about
24–45 ms per command including process startup. The four successful
labelled offers took 15.2–15.4 s each. For the repaired transfer, 1.16 s
went to the proposal, 2.24 s to argument recovery, 1.17 s to the
ordinary build and 5.25 and 5.13 s to the two inspections. These
single runs include process costs and say little about small differences
between notations. Inspecting actual declarations is the large cost
in this setup.
