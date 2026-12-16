# Which signature helps repair this call?

Keep a short diagnostic with an easy way to retrieve the exact signature.
Offer automatic expansion as an option. The [earlier recursor trial](focused.md)
motivated the option. In this second exercise all three authors finished
without voluntary lookups. One easy task cannot decide the default.

## What the saved failure supports

[The reader](../../../experiments/expressions/signature/near.py) starts
from the same source and generated-body spans as the focused diagnostic.
It needs an exact error span first. It then takes the smallest enclosing
named application in that map, including an exact application match.
It reports the source location and asks for the signature of the selected
alias once per name. The full log stays available. No new Lean invocation
is required to display it.

The [exercise](../../../experiments/expressions/signature/Exercise.forms)
imports both list folds. At line 7 column 14, the caller passes a Boolean
annotation where a word is expected. The enclosing call at column 4
selects `left`. Its saved check shows `@List.foldl`, with two implicit
type parameters and an accumulator before the list. Asking for `right`
instead shows `@List.foldr`. The binder `mark` has no library record.
The displayed signature belongs to the declaration. The diagnostic
reports the argument types in this attempt. Neither certifies the
instantiation of every implicit argument in a failed application.
Indeed Lean prints an error recovery placeholder in the transcript.

After the trial, review exposed a scope error. A local parameter
called `same` can precede a later `(use same)`. Looking up the spelling
alone displayed the library theorem beside the local call. The reader
now requires the head at that exact source position to map to a
root-qualified reference in the generated body. The replay checks
that the earlier call keeps its error without a signature and the
later global call still gets its own signature. This correction leaves
all three trial displays byte-for-byte unchanged.

The mapping has the earlier flat-body limits. A local function may
have no library alias and the nearest call may be incidental. An
unmatched span receives no automatic signature. The reader checks
recorded file contents on read, including the saved source, generated
unit and messages. These checks concern an intact saved run. They
cannot detect a changed external library or a rewritten manifest.
Start a fresh check after edits.

## Author comparison

The policy and [protocol](../../../experiments/expressions/signature/protocol)
were frozen before a separate session supplied the failed edit,
[request](../../../experiments/expressions/signature/requirement) and
reference solution. Three separate author contexts requested GPT-6.3
Astra high. The checks used Lean 4.35.0. Each author was instructed
to work only in the assigned directory and use the supplied commands.
They shared a checkout with no enforced isolation. All disclosed
familiarity with Lean list folds and unrelated
Forms examples in inherited context. None reported seeing this task or
answer before. No independent model attestation, timing comparison,
token counts or human observations are available.

Each author read the guide, request and failed source (1732 UTF-8
bytes together), then the assigned view from the same failed run.
Each had alias lookup and the full transcript available. The guide's
relative commands refer to the private trial harness. The public
replay below checks the files and reconstructs the displays.

| View | Display bytes | Extra queries | Submissions | Reported use |
|---|---:|---:|---:|---|
| Full | 972 | 0 | 1 | Signature and unused seed in the partial definition |
| Focused | 126 | 0 | 1 | Source location and the two types |
| Automatic | 246 | 0 | 1 | Signature identifies the initial accumulator |

For a concrete cost of clutter, the full log also prints the signature
of `@List.foldr`. That declaration is unused at this call and its step
takes the accumulator second. The block alone costs 140 UTF-8 bytes
including its location header and newlines, more than the entire
focused diagnostic. We did not measure any effect on attention.

Bytes count distinct initial materials, excluding instructions
common to repository agents, command output and any rereading.
All three changed only `mark` to `seed` at the call and submitted
the identical 284-byte file. No repeated proofs or caller edits.
The annotation remained in the public interface. No author requested
a second transcript. The extra 120 bytes automatically supplied were
relevant to one author's explanation but unnecessary for the author
given the shortest view. The task specified the starting word, and
familiarity with folds could have supplied the missing information.

[An independent traversal](../../../experiments/expressions/signature/Meaning.lean)
checks every generated author definition against first-to-last recursion
on arbitrary lists, seeds, annotations and step functions. Swapping
the two word arguments passes ordinary checking. Keeping the accumulator
unchanged on an empty trail with a singleton seed separates it from
the required result. Knowing the library type alone leaves both words
available.

## Replay

Run `bash experiments/expressions/signature/replay.sh` in the project
shell after building the prerequisites for the [focused replay](focused.md#replay).
The [script](../../../experiments/expressions/signature/replay.sh)
also checks the historical recursor site and rejects stale records.
From the printed evidence directory run `python3 -B focus.py signature failure left`
for one alias or `python3 -B feedback.py failure` for all messages.
The three initial views are files named `full`, `focus` and `auto`.
Keep future model comparisons on fresh tasks.
