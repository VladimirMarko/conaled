# Which signed contributions can a future query expose?

At initial sum and threshold zero, [−1000, 999] and [0, −1]
both stop immediately. A higher threshold exhausts both and
reports −1. No sequence of threshold requests separates them.
Even one arbitrary assignment leaves both stopped. But set the
first entry to zero and then request 1000. Both exhaust. The
reported sums are 999 and −1. In particular the assignment
matters even though the old search read no entries.

## Threshold requests alone

Use the [same signed first hit](signed-hit.md), fixing the vector
length n, a legal start i and initial sum a. Every observation,
including the initial one, reports both absolute index and sum.
Let m = n−i. Write S(j) for the sum of the first j entries of
the suffix, including S(0) = 0. The threshold t asks for the first
j reaching residual t−a, with exhaustion at m.

[The exact key](../../Applications/Resources/SignedProfile.lean)
for this alphabet consists of today's output, the running maximum
of S through each j strictly below m, and S(m). The function
`profile` repeats S(m) at all indices from m on. A list of strict
records with their indices plus the endpoint sum encodes the
same profile. No new record is needed for a tie.

For j below m, the answer consumes at most j entries precisely
when the residual does not exceed that running maximum. This
is `within`, using both a bound on each prefix and an attained
maximum. All integer thresholds therefore recover every proper
maximum. A threshold above both peaks forces both inputs to
exhaust, exposing the final sums. Conversely these comparisons
determine the stopping index. At a proper stop its sum equals
the running maximum because every earlier prefix fell short.
At exhaustion the sum is S(m), whether the last step qualified
or fell short.

The current threshold need not be recoverable. Today's output
does matter because the empty continuation is allowed. After
any request the old threshold no longer matters. Thus one
request suffices whenever the initial outputs agree but a future
observation differs. A singleton containing zero and one
containing −1 with current threshold and initial sum zero
require one request. The empty suffix never separates.

## Signed point assignments as well

Now retain the whole suffix and the following information about
the current residual.

| Remaining entries | Residual information |
|---|---|
| None | Nothing |
| One | Whether the residual is positive |
| Two or more | Zero for any nonpositive value, otherwise the exact positive value |

A nonpositive residual always stops before a read, including
after any assignment. A positive one always consumes the only
entry when just one remains. With at least two entries and two
different positive residuals, set the first contribution to the
smaller residual. One run stops after one entry and the other
cannot. Positivity itself is visible from the current index
whenever the suffix is nonempty.

To recover a suffix entry, first reason about its original total
by forcing exhaustion. Compare with the total after setting that
entry to zero and forcing exhaustion again. Subtraction recovers
the entry even if it was below all previous records. These are
separate continuations from the same two inputs. If totals differ,
one high threshold separates. If totals agree and an entry
differs, one assignment and one high threshold separate. No
distinguishing run needs three commands. The opening example
requires two. On a singleton, one request exposes its entry and
the current index exposes positivity.

For sufficiency, identical suffixes and equal residual modes
give the same output. Assignments before the start have no effect
on the suffix, and all later assignments change it identically.
A new threshold gives the same residual on both sides.
`key_stable` and the [future law](../../Applications/Incremental/Future.lean)
lift this argument to every finite continuation. Every intermediate
observation is the final observation of a prefix.

## What a device must remember

For each alphabet, a single valid device state shared by two
inputs forces agreement of their respective keys. This also
applies when a given input admits many valid states. It does not
require a literal copy of the key or a unique encoding. The
result supplies neither a space bound in words nor a repair
time. The [segment device](signed-hit.md) can keep more to
answer efficiently.

Build the [checked examples](../../Examples/SignedProfile.lean)
with `direnv exec . lake build Examples.SignedProfile`. They
include the sharp histories, ties before a fall, a nonzero
start with one remaining entry, and two different positive
thresholds hidden by today's answer until the first assignment.
