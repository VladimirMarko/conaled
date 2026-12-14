# What survives a move?

The [style trial](language-programme/styles.md) locally paints blue, stamps and
then stamps again in the incoming style. Here each record is a scoped stamp.
The first character selects its operation. Everything else, including spaces,
is its comment. Use the following two records as the starting program.

```text
S # title
s # body
```

Both stamp the incoming style. Move the second record to the front and change
the title to a local blue stamp. The requested abstract operations are now
stamp and blue. Which comment will a later edit to the first record encounter?

| Update | First record | Second record |
|---|---|---|
| Print the abstract operations from scratch | `s` | `b` |
| Take the old spelling and comment at each position where possible | `S # title` | `b # body` |
| Follow the requested occurrences | `s # body` | `b # title` |

The middle printer recovers every untouched input and realizes every requested
view. It still puts both comments in the wrong places. Even a move alone can
leave the abstract view unchanged. Identity and swapping are then two different
legal requests with identical abstract inputs and outputs.

## Replay

In the [development shell](../../README.md#development-environment), run
`lake build Examples.StyleRepairs` and then the following in the same shell.

```sh
lake env lean --stdin <<'LEAN'
import Examples.StyleRepairs
open StyleRepair
#eval moved.map Line.text
#eval profile false expanded shifted
#eval profile true expanded shifted
#eval profile false expanded imported
#eval report unbound (result false expanded [unbound])
#eval execute false false (result false expanded [unbound, shadow])
LEAN
```

The output includes the last row of the table, work counts below, a warning
at byte 2 followed by an error at byte 4, then five plain marks after repair.
The [checked examples](../../Examples/StyleRepairs.lean) also reorder the
edited lines to reproduce the [original trial](../../experiments/expressions/documents/style/style.forms)
on plain input. This is a small surface language for that fragment with named,
conditional and external stamps. It does not parse arbitrary forms.

## Text and structured edits

The [editor](../../Examples/StyleEditor.lean) accepts a list of UTF-8 string
records. Framing is external. For offsets we serialize each with one trailing
LF. Empty records and unknown first characters fail parsing. Each successful
parse retains the concrete token and comment. The second transformation takes
the operation, merging `S` with `s`. The inverse needs the token as well as the
comment to recover exact spelling. `parse_text`, `text_parse` and `reparse`
check string recovery and reparsing. String equality preserves the bytes of
valid UTF-8 in this model. No newline conversion or Unicode normalization is
performed.

A human can edit either record and parse the two strings again. An agent
sends a snapshot and an ordered list of pairs of old index and new operation.
A missing index field means insertion, and omitting an old index deletes it.
The agent supplies correspondence. The editor infers exact reuse for an
unchanged linked operation and preserves the suffix when changing it.
`linked_view` checks the requested view on success and `retain` checks exact
text at an unchanged link. Duplicate and out-of-range links fail. In the
insertion and deletion example, inserting `t` before the retained title drops
the body. Positional printing instead donates the title comment to the
insertion and the body comment to the title.

If the human changed the title to `S # revised`, the old request fails as
stale. Applying the snapshot result blindly would restore `# title`. Here
the human confirms that the first record is still the title and wants the
new comment kept. Reissuing the links against the inspected snapshot gives
`s # body` and `b # revised`. Exact snapshot equality is the automatic safe
case. Even comment-only changes may encode a swap, so this policy requests
resolution on every mismatch. No identity beyond observable snapshot text
is promised.

[Retentive Lenses, §3](https://arxiv.org/pdf/2001.02031) separates correctness
and unchanged putback from preservation of supplied links, allowing source
locations to move. Our occurrence indices cover disjoint whole records with
a separate suffix policy for changed commands. We do not implement general
tree links. [Biparsers, §§2–3](https://lirias.kuleuven.be/retrieve/74b39fb5-94dc-4165-92b9-0f218dcbf810)
uses complements for non-injective parsing and separates round trips from
alignment. Its positional and edit-directed strategies motivate the last two
rows. A key based on the operation cannot distinguish our two stamps.
The [authors' slides](https://ruifengx.github.io/attachments/POPL-2025-Slides.pdf)
also discuss this distinction for modified data. Develop snapshot-relative
edits with explicit correspondence next. A choice of alignment needs its own
retention contract.

## What the next request can tell

The [finite experiment construction](../../Applications/Incremental/Future.lean)
uses deterministic transitions and an observation after every finite suffix,
including the empty one. Every intermediate reply can be sampled by stopping
at that prefix. Partial operations must expose failure in the state when it
matters. For example, `focus` moves record i to the front and displays it,
or clears the display on an invalid index and keeps the records for a retry.
A shorter document can therefore disagree on admissibility alone. There is
no external source or store in this experiment.

A summary refines another when equality of the former implies equality of
the latter. A stable summary determines today's observation and equality of
successor summaries for every request. `stable_answers` and `Stable.least`
show that the function from suffixes to replies is least in this preorder.
On its image, read at the empty list and advance by prepending the request
to a future list. This is an extensional quotient. Equality of such functions
need not be decidable. Neither small storage nor cheap transitions follow.
`shared_state` establishes necessity even for history-dependent realizations
of the [stateful laws](stateful-incremental.md).

The concrete display distinguishes the swapped documents after focusing
index 1. The abstract display cannot distinguish them after **any** focus
sequence. Forgetting spelling and comments commutes with moving, including
failure, so `Stable.pullback` gives a computable sufficient summary consisting
of the abstract records and optional display. `local_minima` proves that
keeping both locally least behaviors in the pipeline is sufficient but more
informative than the final consumer needs. This concerns the pair of retained
states. It does not say that projecting the intermediate observation and then
minimizing must fail.

By contrast, dropping the incoming style from a rendered document fails
as soon as stamping is allowed. As in [splice](language-programme/splice.md),
agreement on final answers can also hide an author choice. A named blue
stamp and literal blue produce the very same code. A later shadowing binding
changes only the named stamp. `cannot_share` rules out a common valid state
for a compiler receiving just those rebinding edits. Ask for the source
choice when editing elaborated code. The compiler below instead receives
replacement programs from an editor that retains that choice.

## Composed compiler

The [compiler](../../Examples/StyleCompiler.lean) uses `s` or deprecated `S`
for the current style, `b` for blue, `x` for the first binding of x in the
supplied scope, `t` for a two-way imported theme and `c` for a late-bound
service. Each mark leaves the style unchanged. `direct` interprets these
operations without code. Resolution looks up names and forms a branch for
the theme. Lowering emits read, literal, conditional and invoke blocks,
folding a uniform conditional. An unbound name yields an absent block.
The whole execution rejects if any block is absent. Diagnostics still
include every warning and error in record order.

Both stages use [independent row repairs](../../Applications/Incremental/Pass.lean).
Their keys are respectively a query with relevant dependencies and an optional
resolved operation. A hit at the same position returns the stored result.
A mismatch or absent row computes from scratch. The invariant requires sound
entries and exact observed output. Each stage emits the replacement result
list, so applying it to any previous observation gives the new one.
`Stateful.Laws.comp` connects the stages. `Laws.replay` gives agreement after
any finite list of replacements, including empty histories and rejected
programs. `result_eq`, `report_eq` and `repaired_execution` cover exact code,
ordered diagnostics and execution on either incoming style. Diagnostics are
rebuilt from current text and blocks. They are outside the code cache.

| Replacement of the five-record program | Resolver calls | Lowering calls | Observation |
|---|---:|---:|---|
| Extend a comment | 0 | 0 | Warning shifts from byte 2 to 7 |
| Shadow x with plain | 1 | 1 | Third block changes |
| Add an unrelated binding | 1 | 0 | Resolution key changes, result agrees |
| Replace the service implementation | 0 | 0 | Same invocation, different execution |
| Change only the blue branch of the theme | 1 | 1 | Previous plain run agrees, blue run differs |
| Delete the final two rows | 0 | 0 | Three blocks remain |
| Restore those two rows after deletion | 2 | 2 | Both are cold |

For five old and five new rows the fine policy makes five comparisons per
stage. Whole-stage eviction makes none and runs each function five times.
Deletion and restoration compare three keys per stage. A cold or mismatched
row pays one full stage call. `profile` counts branch tags returned by the
executed repairs. Keys are compared as whole values. Scope equality can
inspect the entire environment, potentially costing more than lookup.

For n new rows both policies retain n key, result and action triples per
stage after repair. The resolver key for each x includes the whole scope.
Discovery visits n records to extract operations and n to attach dependencies.
It performs no lookup or lowering. Both scans construct n new row cells
each, even on hits. The two emitted lists and final observation each map n
results in the source definitions. Reporting visits n records, computes
serialized widths and constructs one entry per diagnostic. The caller retains
current text and environments for reporting and execution. Replay also
builds the list of replacement inputs. These counts exclude initialization,
profiling, allocator behavior, sharing, evaluation of the generated program
and host optimization of unused results. The experiment demonstrates skipped
calls, with no claim of faster wall time or sublinear discovery.

Use operation-specific keys for this compiler. For a larger frontend test
which scope, imports and elaboration settings affect resolution. Kernel
reuse separately needs evidence for the checked declaration and its dependency
environment. Code generation may inspect bodies even when statement types
agree. A location-sensitive diagnostic consumer needs current source mapping.
This experiment certifies none of Lean's own build artifacts. For recovery
retain source and environment independently of volatile rows. Next compare
rebuilding with restoring those rows after interruption under
[#1016](https://github.com/VladimirMarko/conaled/issues/1016) and rehearse
the conventional source-only route under
[#1017](https://github.com/VladimirMarko/conaled/issues/1017).
