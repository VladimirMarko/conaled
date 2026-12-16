# Finding the cause of a failed recursor application

The [early Elim attempt](../../../experiments/expressions/focused/Elim.forms)
from [the fresh project](fresh/project-initial.md) applies the recursor
to a term and then supplies both cases explicitly. Each case takes
a context type as its first argument. Lean expects that argument to
be implicit. While checking each argument it inserts a lambda over
a fresh type. The supplied function still expects a type, although
the next expected argument has already moved on to a variable or
a symbol. The first error alone misses that the same thing happens
to the other case.

The [repaired proof](../../../experiments/expressions/focused/Focus.forms)
binds the type and term before the cases. It places both cases in
the expected result type using universal quantification. The body
applies just the recursor to the term. Lean compares the resulting
function type with the entire expected type. This avoids elaborating
the two case arguments in isolation. The repair request here
allows a reordered telescope. An existing caller using positional
arguments would need to change with it.

## What the authors used

Two separate author contexts were requested as GPT-6.3 Astra high.
Both knew Lean and had seen related coordination and a mention of
recursor difficulty. Neither reported knowing this solution. The
original study and its repair were already public. This is a replay
of a real failure with a new, deliberately constrained
[request](../../../experiments/expressions/focused/requirement).
The request gives the new parameter order and permits quantifying
a suffix of cases. It therefore supplies a substantial hint.
Do not count this as unaided discovery or a fresh model comparison.

I froze the [trial](../../../experiments/expressions/focused/protocol)
before assigning the two authors. They had the same guide, request
and failed file (3,042 bytes together). Each had three submissions
and ten minutes, stopping on acceptance. The same
[statement comparison](../../../experiments/expressions/focused/contract.py)
first checks the parsed prefix, parameters, case types, conclusion
and direct use of the recursor. Then the same project reader,
provider checks and Lean elaboration check the file.

| Opening view | Initial bytes | Extra diagnostic bytes read | Submissions |
| --- | ---: | ---: | ---: |
| Full message data with positions | 6,285 | 0 | 1 |
| Focused errors | 742 | 6,285 | 1 |

Counts are UTF-8 bytes of the supplied displays, excluding the shared
files, shell output, inherited context and any rereading of an answer.
They rely on author reports of what they read. Actual context tokens
and routing are unknown. Both authors rewrote the suffix once,
keeping both long case types, and submitted byte-identical 1,430-byte
files. Neither needed a new lemma. The author starting with the short
view requested the entire transcript to check the recursor argument
order. Both authors used its signature. The shorter opening cost more
total reading in this trial.

After the trial I added a separate query for a library alias.
It recovers the complete type for `ind` in 710 bytes. Together with
the focused errors that would be 1,452 bytes. This is an available
route. No author used that command during the comparison.

## The boundary of the evidence

The [driver](../../../experiments/expressions/focused/focus.py) is
for trusted single-file projects with ordinary library imports.
It copies the source into a new directory, reuses the project builder
and checks each explicit library independently. It invokes Lean with
structured messages once on the generated file. Reading a capture,
looking up the signature and comparing two names launch no compiler.
The replay also runs the ordinary project checker independently on
each successful example. A historical plaintext log by itself is
insufficient for this exact range lookup.

For bodies of names and applications, the current renderer preserves
parentheses and emits one generated token per source name. The
driver checks this shape, pairs tokens by order and uses exact Lean
ranges for leaves and applications. For an application it reports
the position of its head. Positions in the original file are one-based.
Unmatched ranges stay in the generated file with Lean's zero-based
column. Binders and computation shortcuts can prevent mapping.
The frontend can reject an unknown name before any Lean run. A
unique spelling in the file gives an exact token in that case.
Repeated spellings retain the enclosing form error. The driver
assumes the reader's rendering order, source line markers and current
error formatting. It shortens type displays to 120 characters plus
an ellipsis. It keeps the raw output and standard error.

The signature query finds the check line for the requested library
path in the saved translation and requires a unique reported text.
It also supports names introduced by `use`. A declaration's type is
evidence about the provider. It does not identify every implicit
argument Lean chose at the use. File hashes guard against accidental
changes to a capture. The metadata and original run must be trusted.
Nothing here validates a new environment.

## The relay control

The [previous relay](conditional.md) has two independent problems.
The final transport needs a proof of `P y` and receives `v` of type
`P x`. The short diagnostic points to line 7 column 42. Omitting the
witness instead gives a function where a proof is expected, reported
at the application head on line 7 column 26. The remaining function
type suggests an omitted argument. The checker cannot know the
author's intention.

Changing that final witness to `q` suffices for type checking.
The first transport, however, still uses `u` where the author
asked for `v`. Compare two successfully checked files at path
`3.6`, argument three of the outer pair and argument six of that
transport. Here argument numbers start at one. The separate
comparison requires identical earlier parsed forms and statement
including binder order, plus the same named application heads and
arities along the path in the final body. It checks the final name.
A different witness off the path still passes. A renamed telescope
is refused. This compares source spellings at a fixed path and
assumes the same libraries. Moving copies needs
[additional evidence](history/README.md).

## Replay

The [fresh project](fresh/project-initial.md) uses the same starter. From the project shell run

```sh
lake build Examples.BindingLibrary Examples.ProjectEntry Examples.ExpressionLibrary
bash experiments/expressions/focused/replay.sh
```

The first line gives the evidence directory. From there these
commands read saved messages or compare source. The first returns
status 1 for the original failure. The third returns 1 for the
changed witness. Status 2 indicates a rejected query.

```sh
python3 -B focus.py read failure
python3 -B focus.py signature failure ind
python3 -B focus.py watch Fixed Other 3.6
python3 -B focus.py watch Fixed Right 3.6
```

To capture another check use `python3 -B focus.py Source.forms newdir`
in the same directory with Lean on the path and the required libraries
available to Lean. Inspect `newdir/messages` and `newdir/stderr` for
Lean output. A frontend rejection writes just the former and metadata
alongside the copied source.
