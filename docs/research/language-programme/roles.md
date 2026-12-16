# Reading an operation through its law

When two arguments have the same type, switching them can preserve
every type check and reverse the intended order. For a concrete case,
use the [finite factor model](../../../Examples/FactorLibrary.lean).
A summary at window `s` remembers each contiguous subword exactly.
It maps every other word to zero. Multiplication appends two remembered
words and projects the result. Zero absorbs either input. Factor closure
is what makes it safe to project the two pieces before multiplying.

[Summary](../../../experiments/expressions/roles/Summary.lean)
gives two operations of the same type. With the same window throughout,

* `carry` on the summaries of u and v represents u followed by v.
* `roll` on the same inputs represents v followed by u.

Both equations follow from `FactorModel.product`. The operations work
on actual summary cells. Their equations describe projected inputs.
For the [starter](../../../experiments/expressions/roles/Client.forms),
the question about `upper` leads to `Segment.roll_read`. That gives a
client the order without giving the solution to a larger rearrangement.

## What can one observation settle?

[Visibility](../../../experiments/expressions/roles/Visibility.lean)
shows exactly when the two orders agree in a given window. The words
may be equal, or neither occurs. In the latter case both project to
zero. This leaves every fixed window blind to some reversal. Prepend
different bits to two copies of the window. Either concatenation exceeds
the window length and the first bits differ.

For a particular test, use the desired output as the window.
[General](../../../experiments/expressions/roles/General.lean) proves
that equality there is equivalent to literal equality of the proposed
and expected words. Thus a single window chosen from the expected result
settles agreement across all windows for this input. The window can
depend on that input. A universal claim about a caller still requires
reasoning about every input.

Every cell is the projection of a word. For zero, prepend one bit
to the window to obtain a word too long to occur. For a client whose
outputs project one word operation independent of the window,
`correct_iff` therefore reduces the all-summary check to a word
equation. This premise matters. A caller can otherwise inspect the
window itself.

## Matched edit

The [protocol](../../../experiments/expressions/roles/protocol), library,
initial caller and query were fixed before a separate setter chose the
[request](../../../experiments/expressions/roles/request) and
[oracle](../../../experiments/expressions/roles/oracle). Arrange three
pieces in order c a b, using `upper` outside and `lower` inside. The law
reader can display equations about summary operations on projections.
The independently checked requirement [Correct](../../../experiments/expressions/roles/Intent.lean)
quantifies over **all** summaries. The author submits an executable
expression. An independent proof checks its meaning after submission.

| Information | Proposed body | Type check | Meaning |
| --- | --- | --- | --- |
| [Types](../../../experiments/expressions/roles/types/report.md) | `(upper s c (lower s a b))` | First try | a b c |
| [Types and laws](../../../experiments/expressions/roles/laws/report.md) | `(upper s (lower s a b) c)` | First try | c a b |

The first author explicitly reported guessing. Even knowing that the
operations use one of two conventions leaves their order open. The
second author consulted each equation once.
[Right](../../../experiments/expressions/roles/Right.lean) proves the
requested equation. [Guess](../../../experiments/expressions/roles/Guess.lean)
and [Wrong](../../../experiments/expressions/roles/Wrong.lean) refute
the other submission and the setter's separate example. For a = 01,
b = 1 and c = 0 the target is 0011. The guess produces 0110 and the
setter's mistake produces 1001. In the window 0101 all three outcomes
collapse to zero. In 0011 the requested outcome survives alone.

Two fresh contexts requested GPT-6.3 Astra high, using Lean 4.35.0.
Both reported related Forms exposure but no knowledge of these laws.
They shared a checkout with instructions to use only the assigned
materials and private commands, up to three attempts or ten minutes
and stopping on first type success. Both reported one read of the
[guide](../../../experiments/expressions/roles/guide), request, caller
and [type transcript](../../../experiments/expressions/roles/type),
2,712 UTF-8 bytes together. The law arm also read 204 bytes of
instructions and 280 bytes of replies. These figures exclude inherited
context, shell messages and submission output. Both changed one body
and kept the 307-byte file size. Neither repeated a proof, changed an
import or attempted a repair. The library adapter cost 1,219 bytes
and the query 2,506 bytes before independent tests. Actual model
routing, token counts and elapsed work are unmeasured.

This pair illustrates a missing piece of information. Access to two
laws was deliberately asymmetric and the trial ended at type success.
It cannot measure superiority over clear names, documentation, a
distinguishing example, source access or the chance to run semantic
tests. It gives no estimate of typical author performance. Keep the
equations available. Compare them with concise documentation before
adopting a larger lookup tool.

## Replay

Run from the repository shell with Lean 4.35.0.

```sh
bash experiments/expressions/roles/replay.sh
```

Use the first printed directory as `out` in the commands below.
The replay checks saved author files with the ordinary project reader
in separate module environments. The public commands replace the
private submission and lookup wrappers described in the guide.

```sh
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
d=experiments/expressions/roles
python3 scripts/forms-project.py check "$d/Client.forms"
lake env python3 "$d/role.py" "$d/Client.forms" upper
```

[Lookup](../../../experiments/expressions/roles/role.py) checks a
closed project and reads one explicit library alias at the root.
It rebuilds a small Lean theorem with the registered statement
for that provider and checks the imported law against it. Only two
operations have registrations. Assume trusted libraries, unchanged
files during the command and the prepared toolchain. Recompute after
each edit. The command does not inspect inferred arguments at uses
or establish the intended composition. The [controls](../../../experiments/expressions/roles/controls.sh)
change the provider selected by the same alias, request an unregistered
law and swap the library conventions behind the same names. In the
last case the caller still checks and the old statement is rejected.
