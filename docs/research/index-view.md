# What the stopping index reveals

Fix a legal start i and initial sum a. Ask for the first absolute
position at which the running sum reaches the integer threshold.
The initial position counts. Exhaustion and a first crossing at the
end both return the end index. This convention makes the final
contribution invisible, even if every other contribution changes.

Compare two states on every common continuation, including no edits.
Let m be the suffix length. The [index laws](../../Applications/Resources/IndexView.lean)
give two exact tests.

| Allowed edits | Equal future answers exactly when these agree | Maximum edits needed to distinguish unequal futures |
| --- | --- | --- |
| Threshold requests | Current stop and running maxima after j entries for every 0 ≤ j < m | 1 |
| Threshold requests and signed point assignments | Threshold mode, first max(m−2,0) entries and positive part of the penultimate entry when present | 2 |

The maxima include the empty prefix and use sums relative to a.
By the [proper prefix test](../../Applications/Resources/SignedProfile.lean),
the stop is at most i+j precisely when that maximum reaches the
requested threshold minus a. This yields both directions by testing
each of the two candidate maxima. Only the current stop can depend
on the old threshold when only threshold requests are allowed.

Assignments leave that threshold in place. With no entries, all
thresholds agree. With one, only the distinction between already
reached and still positive matters. With two or more, every positive
residual threshold is separate. Set the first entry to the smaller
positive residual. Exactly one state has stopped by i+1. All
nonpositive residuals still agree. This is the same mode as for
[index and sum](signed-profile.md), recovered using just steps.

## Recovering the entries

Number suffix positions from zero. For j+1 < m, set entry j to a common
integer high enough that the new sum reaches the old maximum in
both states. Equal futures force equal maxima at j+1 for that
modified pair. Subtracting the assigned value gives equal original
sums through j entries. Consecutive differences recover every entry
before the final two. For the penultimate entry, make the preceding
position reach a record the same way. The increase in the maximum
on including the penultimate entry is now exactly its positive part.
If it is the first entry, compare with the initial maximum of zero.

Each comparison uses at most one assignment and one threshold
request. These are separate experiments from the same two starting
states. No history needs to collect all the sums in sequence.
Conversely the recovered prefix and clipped value determine every
proper maximum, and common assignments preserve their equality.
The mode determines the same current answer and resets identically
on a new threshold. This proves sufficiency for arbitrary histories.

## Tight examples

Start at zero with sum zero. For [−1000, −8, 2] and [0, 0, 2]
all proper maxima are zero. A threshold request alone cannot
distinguish them. With current threshold zero, a single assignment
also leaves the stop at zero. Assign 1000 to the second entry,
then ask for 1. The stops are 3 and 2 respectively. For the
threshold-only bound take [3, 1] and [2, 1] at threshold zero.
Asking for 3 separates them.

The [checked cases](../../Examples/IndexView.lean) also cover an
empty suffix, a singleton, ties, and different thresholds separated
only after an assignment. These laws characterize observations.
They do not bound storage in bits or give a cost for updating a
particular representation.
