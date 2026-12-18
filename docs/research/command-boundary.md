# What did the command promise?

For #1347 keep [typed entries](../../Examples/ProjectEntry.lean) available
unchanged. Add a textual obligation only when a caller relies on a command.
A theorem for typed arguments survives a swapped parser or a stale display.
Even a theorem for **all command replies** can miss the wrong provider.

## The contract

[Boundary](../../experiments/expressions/command/Boundary.lean) relates a
specific entry to a separately supplied argument decoder and answer function.
The parser must agree including diagnostics. Every result allowed by the
typed specification must display the requested answer. This second premise
is deliberately strong. An underspecified entry may need a stronger result
law even when its current implementation prints the right thing.
No inverse or common parser is required.

`Boundary.correct` uses the existing `Entry.correct` between those two
obligations. In the pure observation model, `accepts` gives status 0, the
answer and a final LF on stdout, empty stderr. `rejects` gives status 1,
empty stdout and the diagnostic followed by LF on stderr. Both apply to
every argument list satisfying the corresponding decoder equation.

[WordCommand](../../experiments/expressions/command/WordCommand.lean)
specifies exactly two arguments. Each is either a nonempty string of ASCII
bits or a single dash denoting the empty word. Wrong arity gives
`expected two bit words`. At arity two a bad token gives `expected bit words`.
An induction equates the installed monadic parser with recursive decoding.
Given decoded x and y, ordinary Lean concatenates them and prints only the
first bit, or a dash if empty. For example both 1 and 10 display as 1.

[InstalledCommand](../../experiments/expressions/command/InstalledCommand.lean)
checks two existing [Forms projects](language-programme/projects/entries.md).

* The compiled [Pair](../../experiments/expressions/scope/Pair.forms)
  accepts the same grammar. Print `result ` and the word xyxxy, using the
  dash convention, then LF and `saved 11`. This includes the saved stack,
  which a result-only comparison would skip.
* The [Alarm](../../experiments/expressions/scope/Alarm.forms) interpreter
  accepts one of the tokens 0, 1, 2 and 3. Only 3 produces 1. Otherwise a
  valid token produces 0. Reject everything else with
  `expected one reading from 0 to 3`.

## Replacement tests

[Changes](../../experiments/expressions/command/Changes.lean) constructs
well-typed entries and proves six failures of the original textual contracts.
The [process observer](../../experiments/expressions/command/observe.py)
uses an independent string calculation. With arguments 0 and 1, ordinary
output should be 0 and the compiled result should be 01001. All the following
word mutations return status 0, with unchanged LF framing, empty stderr and
the same compiled saved line.

| Change | Typed proof available | Ordinary | Compiled result | First broken obligation |
|---|---|---|---|---|
| Reverse the argument list only in parsing | Original | 1 | 10110 | Decoder agreement |
| Always show the empty-input result | Original | - | - | Rendering |
| Select a different entry computing with swapped inputs | Its own swapped specification | 1 | 10110 | Selection, then rendering against the original answer |

The last entry keeps the parser and display. It can mimic a parser bug
exactly on the distinguishing request. For a stronger control, select
`alternate` for the ordinary command. It returns two copies of the concatenation.
At input 0 and dash this changes the typed word from 0 to 00.
`indistinguishable` proves equality of **all** replies including errors.
Only a check requiring the selected provider or the stronger typed behavior
can distinguish these alternatives. Use selection checks when identity is
part of the request. Leave room for equivalent implementations otherwise.

## Replay and trust

Run `bash experiments/expressions/command/replay.sh` from the repository root
in the development shell. The printed directory holds the audit and project
logs. The script checks nine modules, including the four generated project
modules, the earlier installed checks and four new modules.

1. [Project replay](../../experiments/expressions/scope/projects.sh) translates
   the sources and runs the project CLI, including its ordinary comparison.
   The kernel checks the generated declarations and the laws on imported
   entries. Translation from author text and the intent of the chosen
   specification still need review.
2. [InspectEntry](../../scripts/InspectEntry.lean) inspects the installed
   entry constructors against the five named providers. The observer
   builds small launchers over those installations. `links` checks that
   elaborated `main` applies `AuthorProject.run` directly to the pinned
   entry name. All seven replacements fail that selection check. An
   extensionally equivalent wrapper can fail it too. This is an exact
   syntax check in the loaded environment, with no transitive implementation
   or artifact identity guarantee.
3. The observer invokes `lean --run Run.lean` on the same launcher source.
   It compares raw stdout and stderr bytes and process status on 13 word
   cases per original entry, nine sensor cases, six distinguishing calls
   and all 13 ordinary cases on the duplicate provider. Cases include no
   arguments, an empty string, trailing input, a non-ASCII
   character and empty words. The observer exercises the entry invocation
   directly, bypassing repeated Forms translation for these cases.
4. These process checks are empirical. The pure model assumes successful
   writes. Inspection relies on the installed environment and metaprogram.
   Re-elaboration must see the same imports and source. Argument decoding,
   Lean code generation, evaluation, libraries, OS status, pipes, UTF-8
   and Python capture remain trusted. A launcher failure or extra diagnostic
   can break byte agreement despite a valid theorem. Shell quoting, embedded
   NULs, native linking and recovery from I/O failure are outside this test.

This supports a reusable optional contract and a separate selection check.
It supplies neither a verified process runtime nor evidence for a mandatory
new source construct.
